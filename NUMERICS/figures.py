"""Draw and save figures from precomputed numerical data."""

import base64
import hashlib
import json
from math import ceil, floor, isfinite
from pathlib import Path
import zlib

import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib import patheffects
from matplotlib.collections import LineCollection
from matplotlib.colors import ListedColormap, to_hex, to_rgb
from matplotlib.lines import Line2D
from matplotlib.ticker import MaxNLocator
from tqdm.auto import tqdm

from state_cache import staged_web_export
from settings import (
    ALPHA_MAX, HORIZONTAL_XMAX, critical_hopping,
    MUMIN, MUMAX, SAMPLE_MU, SAMPLE_X, XMAX,
)


def darkening_rainbow():
    """Build the phase-diagram colormap in equal steps of decreasing CIE L*."""
    # Black to white, in increasing relative luminance for interpolation.
    anchors = (
        "#000000", "#360151", "#45037b", "#1a04c6", "#0732cb",
        "#095b8e", "#0c7059", "#0f8218", "#498911", "#9a8614",
        "#ee6d17", "#fd7271", "#fd8a8a", "#ffffff",
    )
    rgb = np.array([to_rgb(color) for color in anchors])
    linear = np.where(rgb <= 0.04045, rgb / 12.92, ((rgb + 0.055) / 1.055)**2.4)
    luminance = linear @ [0.2126, 0.7152, 0.0722]

    # Interpolating in linear RGB preserves the target luminance at each step.
    lightness = np.linspace(100.0, 0.0, 256)
    target = np.where(lightness > 8, ((lightness + 16) / 116)**3, lightness * 27 / 24389)
    linear = np.column_stack([np.interp(target, luminance, c) for c in linear.T])
    rgb = np.where(linear <= 0.0031308, 12.92 * linear, 1.055 * linear**(1 / 2.4) - 0.055)
    rgb[0], rgb[-1] = 1.0, 0.0
    return ListedColormap(rgb, name="darkening_rainbow")


DENSITY_SHARPNESS = 0.8  # 0 gives linear shading, 1 switches at half darkness.
# myRed, myYellow, myGreen, myBlue, myPurple, myPink in sample order.
COLOURS = ["#690002", "#787600", "#056900", "#005F73", "#721AD1", "#A10462"]
DARK_COLOURS = ["#FFB4B5", "#FFFCB7", "#C4FFC2", "#8EF9FF", "#BFC9FF", "#FBCDFF"]
DARK_FONT = "#E1F0F5"
CMAP = darkening_rainbow()
FONT = "Times New Roman" if any(
    font.name == "Times New Roman" for font in font_manager.fontManager.ttflist
) else "STIXGeneral"
plt.rcParams.update({
    # STIX supplies scalable accents and radicals for the custom text font.
    "font.family": FONT, "mathtext.fontset": "custom", "mathtext.fallback": "stix",
    "mathtext.rm": FONT, "mathtext.it": f"{FONT}:italic", "mathtext.bf": f"{FONT}:bold",
    "font.size": 11, "axes.linewidth": 0.65, "pdf.fonttype": 42,
    "lines.scale_dashes": False, "axes.prop_cycle": plt.cycler(color=COLOURS),
    "grid.color": "0.88",
})


def figure_text(fig, x, y, value, **kwargs):
    """Place a label using PDF-point coordinates."""
    width, height = fig.get_size_inches() * 72
    return fig.text(x / width, y / height, value, **kwargs)


def key(fig, x, y, colour, label):
    width, height = fig.get_size_inches() * 72
    fig.add_artist(Line2D(
        [x / width, (x + 24) / width], [y / height] * 2,
        transform=fig.transFigure, color=colour, linewidth=0.9,
    ))
    figure_text(fig, x + 29, y - 3, label, fontsize=10)


def save(fig, path):
    """Save a tightly cropped figure and release its plotting resources."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        fig.savefig(path, transparent=True, bbox_inches="tight", pad_inches=0.01)
    finally:
        plt.close(fig)


def theme_style(dark=False):
    """Shared page, text, grid, and curve colours for figures and the explorer."""
    ink, page, colours, grid = ((DARK_FONT, "#241F1F", DARK_COLOURS, "0.32") if dark
                                 else ("#000000", "#FFFFFF", COLOURS, "0.88"))
    style = dict.fromkeys(("text.color", "axes.labelcolor", "axes.edgecolor",
                           "xtick.color", "ytick.color"), ink)
    style.update({"axes.prop_cycle": plt.cycler(color=colours), "grid.color": grid,
                  "axes.facecolor": page, "figure.facecolor": page})
    return style


def save_themes(path, draw, *args, **kwargs):
    """Render the same numerical data twice. Unsuffixed PDFs use the light theme."""
    path = Path(path)
    for suffix in ("", "_dark"):
        with plt.rc_context(theme_style(dark=bool(suffix))):
            save(draw(*args, **kwargs), path.with_stem(path.stem + suffix))


def _density_grey(darkness, sharpness):
    """Map local background darkness to neutral sRGB through a centred sigmoid."""
    if not 0 <= sharpness <= 1:
        raise ValueError("Density sharpness must be between 0 and 1.")
    z = 2 * np.asarray(darkness) - 1
    if sharpness == 1:
        contrast = np.sign(z)
    else:
        width = 1 - sharpness
        contrast = z / np.sqrt(width**2 + (1 - width**2) * z**2)
    lightness = 50 + 30 * contrast  # CIE L* from 20 on white to 80 on black.
    luminance = ((lightness + 16) / 116)**3
    grey = 1.055 * luminance**(1 / 2.4) - 0.055
    return np.stack((grey, grey, grey), axis=-1)


def _density_contour(image, x, mu, greys):
    """Shade a contour using the same bilinear field as the background image."""
    x_plot = np.union1d(x, np.linspace(x[0], x[-1], 1200))
    points = np.column_stack((x_plot, np.interp(x_plot, x, mu)))
    x_mid, mu_mid = ((points[:-1] + points[1:]) / 2).T
    field = image.get_array()
    rows, cols = field.shape
    left, right, bottom, top = image.get_extent()
    col = np.clip((x_mid - left) * cols / (right - left) - 0.5, 0, cols - 1)
    row = np.clip((mu_mid - bottom) * rows / (top - bottom) - 0.5, 0, rows - 1)
    i, j = row.astype(int), col.astype(int)
    i1, j1 = np.minimum(i + 1, rows - 1), np.minimum(j + 1, cols - 1)
    s, t = col - j, row - i
    alpha = ((1 - t) * ((1 - s) * field[i, j] + s * field[i, j1])
             + t * ((1 - s) * field[i1, j] + s * field[i1, j1]))
    index = np.clip((image.norm(alpha) * len(greys)).astype(int), 0, len(greys) - 1)

    # Join adjacent pieces of equal shade into one vector path for PDF output.
    ends = np.r_[0, np.flatnonzero(np.diff(index)) + 1, len(index)]
    paths = [points[a:b + 1] for a, b in zip(ends[:-1], ends[1:])]
    return LineCollection(paths, colors=greys[index[ends[:-1]]], linewidths=0.7,
                          capstyle="round", zorder=1.9)


def lobe_occupations(mu_min=None, mu_max=None):
    """Occupations whose atomic intervals (n-1,n) overlap the plotted mu range."""
    lower = MUMIN if mu_min is None else float(mu_min)
    upper = MUMAX if mu_max is None else float(mu_max)
    if not (isfinite(lower) and isfinite(upper) and lower < upper):
        raise ValueError("The mu range must be finite and increasing.")
    return range(max(1, floor(lower)+1), max(1, ceil(upper)+1))


def phase_figure(field=None, contours=(), condensate=False, samples=False, *, boundaries,
                 density_sharpness=DENSITY_SHARPNESS, density=False):
    """Phase map; density=True draws rho0 without density-level overlays."""
    if density and (condensate or samples or len(contours)):
        raise ValueError("A density map cannot also draw condensate, samples, or contours.")
    contours = [(level, x, mu) for level, x, mu in contours
                if level > 0 and float(4*level).is_integer()]
    ink = plt.rcParams["text.color"]
    dark = ink == DARK_FONT
    vacuum_colour = "#525252" if dark else "#DADADA"
    height = 520 if samples else 550
    fig = plt.figure(figsize=(700 / 72, height / 72))
    ax = fig.add_axes([65 / 700, 50 / height, 445 / 700, 445 / height])
    maximum = (max(1., float(np.nanmax(field))) if density
               else 1 if condensate else 1.75)
    if not samples:
        image = ax.imshow(
            np.ma.masked_invalid(field), origin="lower", extent=(0, XMAX, MUMIN, MUMAX),
            aspect="auto", interpolation="bilinear", cmap=CMAP.with_extremes(bad=vacuum_colour),
            vmin=0, vmax=maximum,
        )
    ax.set(xlim=(0, XMAX), ylim=(MUMIN, MUMAX))
    ticks = np.arange(floor(20*XMAX)+1) / 20
    ax.set_xticks(ticks, [f"{x:g}" for x in ticks])
    ax.set_yticks(np.arange(ceil(2*MUMIN), floor(2*MUMAX)+1) / 2)
    ax.tick_params(length=4, width=0.65)
    ax.text(-37 / 445, 0.52, r"$\mu$", transform=ax.transAxes,
            fontsize=14, ha="center", va="center")
    ax.text(1 + 18 / 445, 0, r"$J$", transform=ax.transAxes,
            fontsize=14, ha="center", va="center")

    if not condensate and not samples and not density:
        image.set_interpolation_stage("data")
        greys = _density_grey(np.linspace(0, 1, image.cmap.N), density_sharpness)
        for level, x, y in contours:
            ax.add_collection(_density_contour(image, x, y, greys))
            if (np.isclose(x[-1], XMAX) and np.isclose(2 * level, round(2 * level))
                    and MUMIN <= y[-1] <= MUMAX):
                ax.plot([XMAX, XMAX * (1 + 4 / 445)], [y[-1]] * 2,
                        color=ink, linewidth=0.7, clip_on=False)
                ax.text(XMAX * (1 + 8 / 445), y[-1], f"{level:g}",
                        fontsize=10, va="center", clip_on=False)
    for x, mu in boundaries:
        occupation = int(round(float(np.max(mu))))
        if samples:
            ax.fill(x, mu, facecolor="white", edgecolor="none", zorder=0)
        boundary_ink = "white" if density and image.norm(occupation) > .5 else "black"
        ax.plot(x, mu, color=boundary_ink, linewidth=0.9)
        lower, upper = max(MUMIN, occupation-1), min(MUMAX, occupation)
        if lower >= upper:
            continue
        label_mu = (lower+upper)/2
        lobe_width = critical_hopping(label_mu, occupation)
        label_x = .35*min(XMAX, lobe_width)
        mi_ink = "white" if density and image.norm(occupation) > .5 else "black"
        ax.annotate("MI", (label_x, label_mu), (0, 7), textcoords="offset points",
                    ha="center", fontsize=12, fontweight="bold", color=mi_ink, clip_on=True)
        ax.annotate(rf"$n={occupation}$", (label_x, label_mu), (0, -9),
                    textcoords="offset points", ha="center", fontsize=11,
                    color=mi_ink, clip_on=True)
    vacuum_x = np.array([0, XMAX])
    ax.plot(vacuum_x, [0, 0], color="black", linewidth=0.9)
    if MUMIN < 0:
        ax.fill_between(vacuum_x, MUMIN, 0, facecolor=vacuum_colour, edgecolor="none")
    vacuum_top = min(MUMAX, 0)
    if MUMIN < vacuum_top:
        ax.text(XMAX / 2, (MUMIN + vacuum_top) / 2, "Vacuum",
                ha="center", va="center", clip_on=True)

    sf_x = .74*XMAX
    span = MUMAX-MUMIN
    sf_mu = float(np.clip(1.2, MUMIN+.2*span, MUMAX-.2*span))
    if not (samples or condensate or density):
        levels = [np.interp(sf_x, x, y) for level, x, y in contours
                  if (np.isclose(level, 1.5) or np.isclose(level, 1.75))
                  and x[0] <= sf_x <= x[-1]]
        if len(levels) >= 2 and MUMIN < np.mean(levels) < MUMAX:
            sf_mu = float(np.mean(levels))
    n = ceil(sf_mu)
    if sf_mu > 0 and sf_x > critical_hopping(sf_mu, n):
        ax.text(sf_x, sf_mu, "SF", fontsize=17 if samples or condensate or density else 11,
                fontweight="bold", ha="center", clip_on=True,
                color=ink if samples or density else "white")

    if samples:
        colours = plt.rcParams["axes.prop_cycle"].by_key()["color"]
        for i, (x, colour) in enumerate(zip(SAMPLE_X, colours), 1):
            if not (0 <= x <= XMAX and MUMIN <= SAMPLE_MU <= MUMAX):
                continue
            cross, = ax.plot(x, SAMPLE_MU, marker="x", color=colour, markersize=7,
                             markeredgewidth=2.4, linestyle="none", clip_on=False, zorder=3)
            offset = (-8, 7) if i == 3 else (7, 5)
            label = ax.annotate(str(i), (x, SAMPLE_MU), offset, textcoords="offset points",
                                color=colour, fontsize=11, fontweight="bold", annotation_clip=False,
                                ha="right" if i == 3 else "left")
            if dark and i <= 3:  # Outline the pastel marks on the white n=1 lobe.
                page = plt.rcParams["figure.facecolor"]
                cross.set_path_effects([patheffects.withStroke(linewidth=4, foreground=page)])
                label.set_path_effects([patheffects.withStroke(linewidth=1.5, foreground=page)])
        return fig

    bar_x = 255 if condensate or density else 295
    cax = fig.add_axes([bar_x / 700, 519 / height, (510 - bar_x) / 700, 12 / height])
    colourbar = fig.colorbar(image, cax=cax, orientation="horizontal",
                            ticks=np.linspace(0, maximum, 5),
                            format="%.2f")
    label = (r"$\rho_0$" if density else
             r"$\dfrac{\alpha_0^2}{\rho_0}$" if condensate else r"$\alpha_0$")
    figure_text(fig, bar_x - 30, 525, label, fontsize=14, ha="center", va="center")
    key(fig, 65, 528, ink, "Lobe boundary")
    if not condensate and not density and contours:
        key(fig, 65, 509, greys[-1] if dark else greys[0], "Density level curves")
    colourbar.ax.tick_params(labelsize=10, length=3, width=0.6)
    colourbar.outline.set_linewidth(0.6)
    return fig


def endpoint_labels(ax, response_ends, energy_ends):
    colours = plt.rcParams["axes.prop_cycle"].by_key()["color"]
    positions = np.r_[response_ends, energy_ends]
    order = np.argsort(positions)
    adjusted = positions[order].copy()
    for _ in range(80):
        changed = False
        for j in range(len(adjusted) - 1):
            gap = 15 / 445 - (adjusted[j + 1] - adjusted[j])
            if gap > 1e-9:
                adjusted[j] -= gap / 2
                adjusted[j + 1] += gap / 2
                changed = True
        if not changed:
            break
    labels = np.empty_like(adjusted)
    labels[order] = adjusted
    for i, (actual, label_y) in enumerate(zip(positions, labels)):
        colour = colours[i % len(SAMPLE_X)]
        ax.plot([ALPHA_MAX, ALPHA_MAX * (1 + 5 / 445), ALPHA_MAX * (1 + 13 / 445)],
                [actual, actual, label_y], color=colour, linewidth=0.7, clip_on=False)
        ax.text(ALPHA_MAX * (1 + 18 / 445), label_y, str(i % len(SAMPLE_X) + 1), color=colour,
                fontsize=13, fontweight="bold", va="center", clip_on=False)


def response_figure(data):
    ink = plt.rcParams["text.color"]
    grid = plt.rcParams["grid.color"]
    colours = plt.rcParams["axes.prop_cycle"].by_key()["color"]
    alpha, m, alpha0 = data["alpha"], data["m"], data["alpha0"]
    shifted, minimum = data["shifted_energy"], data["shifted_minimum"]
    fig = plt.figure(figsize=(625 / 72, 540 / 72))
    ax = fig.add_axes([65 / 625, 55 / 540, 445 / 625, 445 / 540])
    ax.set(xlim=(0, ALPHA_MAX), ylim=(0, 1))

    # Independent affine scales keep the two curve groups apart in a square frame.
    def response_y(value):
        return 0.4 + 0.4 * np.asarray(value)

    low, high = min(shifted.min(), minimum.min()), shifted.max()
    energy_scale = .30 / (high - low)

    def energy_y(value):
        return .035 + energy_scale * (np.asarray(value) - low)

    label_x = 0.19
    ax.text(label_x, response_y(0.60), r"$m_0(\alpha)$", ha="center", fontsize=16)
    energy_label = ax.text(label_x, energy_y(0) + .045,
                           r"$\widetilde{E}_0(\alpha)-\widetilde{E}_0(0)$",
                           ha="center", fontsize=15)
    fig.canvas.draw()
    label_box = energy_label.get_window_extent().expanded(1.06, 1.35)
    label_box = label_box.transformed(ax.transData.inverted())

    ticks = np.array([0, 0.5, 1, 1.5])
    energy_ticks = MaxNLocator(nbins=4).tick_values(low, high)
    energy_ticks = energy_ticks[(energy_ticks >= low) & (energy_ticks <= high)]
    positions = np.r_[energy_y(energy_ticks), response_y(ticks)]
    order = np.argsort(positions)
    labels = np.array([f"{value:g}" for value in np.r_[energy_ticks, ticks]])
    ax.set_yticks(positions[order], labels[order])
    xticks = np.linspace(0, ALPHA_MAX, 7)
    ax.set_xticks(xticks, [f"{value:g}" for value in xticks])
    ax.tick_params(length=4, width=0.65, labelsize=12)
    for y in positions:
        if label_box.y0 <= y <= label_box.y1:
            ax.hlines([y, y], [0, label_box.x1], [label_box.x0, ALPHA_MAX],
                      color=grid, linewidth=0.45, zorder=0)
        else:
            ax.axhline(y, color=grid, linewidth=0.45, zorder=0)
    for i in np.flatnonzero(alpha0 > 1e-8):
        colour = colours[i]
        segments = [(0, label_box.y0), (label_box.y1, 1)] if (
            label_box.x0 <= alpha0[i] <= label_box.x1) else [(0, 1)]
        for lower, upper in segments:
            ax.plot([alpha0[i]] * 2, [lower, upper], color=colour, alpha=0.5,
                    linewidth=2.1, linestyle=(0, (2, 3)), zorder=1)
    ax.plot(alpha, response_y(alpha), color=ink, linewidth=1.1,
            linestyle=(0, (5, 4)))
    for i, colour in enumerate(colours):
        ax.plot(alpha, response_y(m[i]), color=colour, linewidth=1.65)
        ax.plot(alpha, energy_y(shifted[i]), color=colour, linewidth=1.65)
        if alpha0[i] > 1e-8:
            ax.plot([alpha0[i]] * 2, [response_y(alpha0[i]), energy_y(minimum[i])],
                    linestyle="none", marker="o", color=colour, markersize=8,
                    markeredgecolor=ink, markeredgewidth=0.5, zorder=4)
    ax.plot([0, 0], [response_y(0), energy_y(0)], linestyle="none", marker="o",
            color=ink, markersize=6.2, clip_on=False, zorder=4)
    endpoint_labels(ax, response_y(m[:, -1]), energy_y(shifted[:, -1]))
    ax.text(1.10, response_y(1.16), r"$\alpha$", fontsize=13, ha="center")
    ax.text(1 + 18 / 445, -5 / 445, r"$\alpha$", transform=ax.transAxes, fontsize=16)
    return fig


def horizontal_figure(data):
    """Order parameter, condensate fraction, density, and ground energy."""
    x, critical = data["x"], data["critical"]
    fig = plt.figure(figsize=(625 / 72, 550 / 72))
    ax = fig.add_axes([65 / 625, 215 / 550, 445 / 625, 300 / 550])
    energy_ax = fig.add_axes([65 / 625, 55 / 550, 445 / 625, 125 / 550], sharex=ax)
    colours = plt.rcParams["axes.prop_cycle"].by_key()["color"]
    label_x = .8 * HORIZONTAL_XMAX
    curves = [
        ("rho0", colours[0], r"$\rho_0$", 14),
        ("alpha0", colours[1], r"$\alpha_0$", 6),
        ("condensate_fraction", colours[2], r"$\alpha_0^2/\rho_0$", -20),
    ]
    for name, colour, label, offset in curves:
        ax.plot(x, data[name], color=colour, linewidth=1.7)
        ax.annotate(label, (label_x, np.interp(label_x, x, data[name])),
                    (0, offset), textcoords="offset points", color=colour,
                    fontsize=14, ha="center")
    energy_ax.plot(x, data["energy"], color=colours[3], linewidth=1.7)
    energy_ax.set_yscale("linear")
    energy_ax.set_ylim(1.2 * np.min(data["energy"]), 0)
    energy_ax.annotate(r"$\widetilde{E}_0(\alpha_0)$",
                       (label_x, np.interp(label_x, x, data["energy"])),
                       (0, 12), textcoords="offset points", color=colours[3],
                       fontsize=14, ha="center")
    ax.set(xlim=(0, HORIZONTAL_XMAX), ylim=(0, 1.10*max(
        float(np.nanmax(data[name])) for name, *_ in curves)))
    ax.tick_params(labelbottom=False)
    for current in (ax, energy_ax):
        current.axvline(critical, color=plt.rcParams["text.color"], alpha=0.55,
                        linewidth=.8, linestyle=(0,(3,3)), zorder=0)
        current.grid(axis="y", linewidth=.45)
        current.tick_params(length=4, width=.65, labelsize=12)
    ax.text(critical/2, .95, "MI", transform=ax.get_xaxis_transform(),
            fontsize=10, fontweight="bold", ha="center", va="top")
    ax.text((critical+HORIZONTAL_XMAX)/2, .95, "SF",
            transform=ax.get_xaxis_transform(), fontsize=12,
            fontweight="bold", ha="center", va="top")
    energy_ax.set_xticks(np.arange(0, HORIZONTAL_XMAX+.01, .5))
    energy_ax.set_xlabel(r"$J$", fontsize=15)
    return fig


_TILE_SIZE = 24
_DIFFERENCES = 7


def _deflate(raw):
    return base64.b64encode(zlib.compress(raw, 6)).decode("ascii")


def _encode_series(values):
    """Difference the bits, restarting at each cell and each series."""
    words = np.asarray(values, dtype="<f8").view("<i8").copy()
    for _ in range(_DIFFERENCES):
        words[..., 1:] = words[..., 1:] - words[..., :-1]
    return ((words << 1) ^ (words >> 63)).astype("<u8", copy=False)


def _tile_bytes(data, rows, columns):
    index = rows, columns
    energy = data["source_energy"][index]
    values = [data[name][index] for name in ("rho0", "alpha0", "condensate_fraction", "energy", "m0")]
    values.append(data["energy"][index] - energy[..., 0])
    readouts = np.stack(values, axis=-1).astype("<f8", copy=False)

    # Concatenate within each cell before shuffling all eight byte planes together.
    series = (data["psi"][index], data["source_m"][index], energy)
    words = np.concatenate([_encode_series(s) for s in series], axis=-1, dtype="<u8")
    planes = words.view(np.uint8).reshape(-1, 8).T
    return readouts.tobytes() + planes.tobytes()


def explorer_limits(data):
    """Shared desktop and web scales, with only one row of shifted energies in memory."""
    observable = max(float(np.max(data[name], where=np.isfinite(data[name]), initial=-np.inf))
                     for name in ("rho0", "alpha0", "condensate_fraction"))
    response = 1.06 * max(float(data["source_alpha"][-1]), float(data["source_m"].max()))
    low, high = 0., 0.
    for row in data["source_energy"]:
        shifted = row - row[:, :1]
        low, high = min(low, float(shifted.min())), max(high, float(shifted.max()))
    pad = .06 * max(high - low, .1)
    return observable, response, (low - pad, high + pad)


def _web_grid(data, run):
    grid, parameters = run.metadata["grid"], run.metadata["parameters"]
    identity = (f"float64-v1:{_TILE_SIZE}:{_DIFFERENCES}:"
                f"{run.checksums['states']}:{run.checksums['responses']}")
    fraction = data["condensate_fraction"]
    indices = np.full(fraction.shape, 256, dtype="<u2")
    finite = np.isfinite(fraction)
    indices[finite] = np.clip(np.floor(256 * fraction[finite]), 0, 255)
    observable, response, (low, high) = explorer_limits(data)
    return {
        "x": data["x"][0].tolist(), "mu": data["mu"][:, 0].tolist(),
        "xMin": grid["x_edges"][0], "xMax": grid["x_edges"][-1],
        "muMin": grid["mu_edges"][0], "muMax": grid["mu_edges"][-1],
        "source": data["source_alpha"].tolist(), "precision": parameters["precision"],
        "boundaryPoints": parameters["boundary_points"], "cutoff": data["psi"].shape[-1] - 1,
        "observableMax": observable, "responseMax": response, "energyMin": low, "energyMax": high,
        "tileSize": _TILE_SIZE, "differenceOrder": _DIFFERENCES,
        "version": hashlib.sha256(identity.encode("utf-8")).hexdigest()[:16],
        "colors": [to_hex(rgb) for rgb in CMAP.colors], "map": _deflate(indices.tobytes()),
    }


def save_web_explorer(parent, data, run, *, progress=False):
    """Write the browser grid and lossless tiles only after a fresh phase computation."""
    if not run.updated:
        return
    grid = _web_grid(data, run)
    height, width = data["x"].shape
    size = _TILE_SIZE
    origins = ((r, c) for r in range(0, height, size) for c in range(0, width, size))
    count = ceil(height / size) * ceil(width / size)
    with staged_web_export(parent) as folder:
        payload = json.dumps(grid, separators=(",", ":"), allow_nan=False)
        (folder / "grid.js").write_text(f"const phaseGrid = {payload};\n", encoding="utf-8")
        tiles = folder / "tiles"
        tiles.mkdir()
        for number, (r, c) in enumerate(tqdm(origins, total=count, desc="Web explorer",
                                             unit="tile", disable=not progress)):
            raw = _tile_bytes(data, slice(r, r + size), slice(c, c + size))
            script = f'registerPhaseTile({number}, "{grid["version"]}", "{_deflate(raw)}");\n'
            (tiles / f"{number}.js").write_text(script, encoding="utf-8")
