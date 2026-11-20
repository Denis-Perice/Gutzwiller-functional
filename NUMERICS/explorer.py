"""Mouse-driven views of saved phase-grid states; no solver is used here."""

from math import lgamma

import matplotlib.pyplot as plt
import numpy as np
from matplotlib import patheffects
from matplotlib.ticker import MaxNLocator

from figures import CMAP, DARK_COLOURS, DARK_FONT, theme_style
from settings import MUMIN, MUMAX, XMAX


def reference_amplitudes(mu, rho, cutoff):
    """Atomic delta and coherent amplitudes, restricted to the displayed basis."""
    n = np.arange(cutoff + 1)
    # At integer mu choose the lower of the two atomic minimizing occupations.
    mi = (n == max(0, int(np.ceil(mu)))).astype(float)
    if rho == 0:
        return mi, (n == 0).astype(float)
    log_factorial = np.array([lgamma(int(k) + 1) for k in n])
    coherent = np.exp((n*np.log(rho) - rho - log_factorial) / 2)
    return mi, coherent


class PhaseExplorer:
    """Update existing artists from the nearest cached cell, with blitting."""

    def __init__(self, data, boundaries):
        self.data = data
        self.x = data["x"][0]
        self.mu = data["mu"][:, 0]
        self.selected_index = None
        self._background = None
        self.figure = plt.figure(figsize=(15, 8), layout="constrained")
        self.figure.canvas.manager.set_window_title("Mean-field ground-state explorer")
        grid = self.figure.add_gridspec(2, 3, width_ratios=(1.15, 1, 1))
        self.map_ax = self.figure.add_subplot(grid[:, 0])
        self.state_ax = self.figure.add_subplot(grid[0, 1])
        self.observables_ax = self.figure.add_subplot(grid[1, 1])
        self.response_ax = self.figure.add_subplot(grid[0, 2])
        self.energy_ax = self.figure.add_subplot(grid[1, 2], sharex=self.response_ax)
        self.header = self.figure.suptitle("", fontsize=13)

        image = self.map_ax.imshow(
            np.ma.masked_invalid(data["condensate_fraction"]), origin="lower",
            extent=(0, XMAX, MUMIN, MUMAX), aspect="auto", interpolation="nearest",
            cmap=CMAP.with_extremes(bad="#525252"), vmin=0, vmax=1,
        )
        self.map_ax.set(xlim=(0, XMAX), ylim=(MUMIN, MUMAX),
                        xlabel=r"$1/U$", ylabel=r"$\mu$",
                        title="Hover to select a saved grid point")
        self.map_ax.set_box_aspect(1)
        self.figure.colorbar(image, ax=self.map_ax, orientation="horizontal",
                             location="top", label=r"$\alpha_0^2/\rho_0$", shrink=.9)
        for x, mu in boundaries:
            self.map_ax.plot(x, mu, color="black", linewidth=.8)
        self.map_ax.plot([0, XMAX], [0, -XMAX], color="black", linewidth=.8)
        self.cross, = self.map_ax.plot([], [], marker="+", color="black",
                                       markersize=12, markeredgewidth=1.6, linestyle="none")
        self.cross.set_path_effects([patheffects.withStroke(linewidth=3.5, foreground="white")])

        n = np.arange(data["psi"].shape[-1])
        self.state_bars = self.state_ax.bar(n, np.zeros_like(n), width=.78,
                                             color=DARK_COLOURS[0], label="Ground state")
        self.mi_points = self.state_ax.scatter(n, np.zeros_like(n), s=30, marker="o",
                                                color=DARK_COLOURS[1], label="MI reference",
                                                zorder=3)
        self.sf_points = self.state_ax.scatter(n, np.zeros_like(n), s=42, marker="x",
                                                color=DARK_COLOURS[2], linewidths=1.4,
                                                label=r"SF: coherent ($\rho_0$)", zorder=3)
        self.state_ax.set(xlim=(-.5, n[-1]+.5), ylim=(0, 1.12),
                          xlabel=r"Occupation $n$", ylabel=r"$\langle n|\varphi\rangle$",
                          title="Nonnegative amplitudes and references")
        self.state_ax.legend(loc="upper right", frameon=False, fontsize=9)
        self.state_ax.xaxis.set_major_locator(MaxNLocator(integer=True))

        values = ["rho0", "alpha0", "condensate_fraction"]
        self.observable_names = values
        self.observable_max = max(float(np.nanmax(data[name])) for name in values)
        labels = [r"$\rho_0$", r"$\alpha_0$", r"$\alpha_0^2/\rho_0$"]
        self.bars = self.observables_ax.bar(np.arange(len(values)), np.zeros(len(values)),
                                             color=DARK_COLOURS[:len(values)])
        self.observables_ax.set(xticks=np.arange(len(values)), xticklabels=labels,
                                ylim=(0, max(1., 1.45*self.observable_max)),
                                title="Local observables")
        self.value_labels = [self.observables_ax.text(i, 0, "", ha="center", fontsize=10)
                             for i in range(len(values))]
        self.energy_text = self.observables_ax.text(.03, .98, "", va="top",
                                                    transform=self.observables_ax.transAxes)

        source = data["source_alpha"]
        self.response_line, = self.response_ax.plot(source, np.zeros_like(source),
                                                    color=DARK_COLOURS[2], label=r"$m_0(\alpha)$")
        self.response_ax.plot(source, source, "--", color=DARK_FONT, alpha=.6, label=r"$m_0=\alpha$")
        self.response_ax.set(xlim=(0, source[-1]),
                             ylim=(0, 1.06*max(source[-1], float(data["source_m"].max()))),
                             xlabel=r"$\alpha$", title="Source response and fixed point")
        self.response_ax.legend(loc="upper left", frameon=False)
        self.response_point, = self.response_ax.plot([], [], "o", color=DARK_COLOURS[4])
        self.response_vertical = self.response_ax.axvline(0, color=DARK_COLOURS[4], linewidth=2,
                                                         alpha=.55)

        self.energy_line, = self.energy_ax.plot(source, np.zeros_like(source), color=DARK_COLOURS[3])
        # Compute bounds one row at a time, without duplicating the whole cache.
        low, high = 0., 0.
        for row in data["source_energy"]:
            shifted = row - row[:, :1]
            low, high = min(low, float(shifted.min())), max(high, float(shifted.max()))
        padding = .06*max(high-low, .1)
        self.energy_ax.set(ylim=(low-padding, high+padding), xlabel=r"$\alpha$",
                           ylabel=r"$\widetilde{E}_0(\alpha)-\widetilde{E}_0(0)$", title="Reduced energy and minimum")
        self.energy_point, = self.energy_ax.plot([], [], "o", color=DARK_COLOURS[4])
        self.energy_vertical = self.energy_ax.axvline(0, color=DARK_COLOURS[4], linewidth=2, alpha=.55)
        for ax in (self.state_ax, self.observables_ax, self.response_ax, self.energy_ax):
            ax.grid(axis="y", linewidth=.4, alpha=.5)

        self._artists = [self.cross, *self.state_bars, self.mi_points, self.sf_points,
                         *self.bars, *self.value_labels,
                         self.energy_text, self.response_line, self.energy_line,
                         self.response_point, self.response_vertical,
                         self.energy_point, self.energy_vertical, self.header]
        self._blit = self.figure.canvas.supports_blit
        for artist in self._artists:
            artist.set_animated(self._blit)
        self.figure.canvas.mpl_connect("draw_event", self._on_draw)
        self.figure.canvas.mpl_connect("resize_event", self._on_resize)
        self.figure.canvas.mpl_connect("motion_notify_event", self._on_motion)
        self.update(self.x[len(self.x)//2], self.mu[len(self.mu)//2])

    def _on_draw(self, event):
        if event.canvas.is_saving():
            self._background = None
            # Axes include animated artists when saving; the figure title does not.
            if self.header.get_animated():
                self.header.draw(event.renderer)
            return
        if self._blit:
            self._background = self.figure.canvas.copy_from_bbox(self.figure.bbox)
            for artist in self._artists:
                self.figure.draw_artist(artist)

    def _on_resize(self, event):
        self._background = None

    def _on_motion(self, event):
        if event.inaxes is not self.map_ax or event.xdata is None or event.ydata is None:
            return
        toolbar = self.figure.canvas.toolbar
        if toolbar is not None and toolbar.mode:
            return
        self.update(event.xdata, event.ydata)

    def update(self, x, mu):
        """Select the nearest saved point; return False if it has not changed."""
        if not np.isfinite(x) or not np.isfinite(mu):
            return False
        column = int(np.argmin(np.abs(self.x-x)))
        row = int(np.argmin(np.abs(self.mu-mu)))
        if self.selected_index == (row, column):
            return False
        self.selected_index = row, column
        index = self.selected_index
        x, mu = float(self.x[column]), float(self.mu[row])
        alpha0 = float(self.data["alpha0"][index])
        energy = float(self.data["energy"][index])
        baseline = float(self.data["source_energy"][index][0])
        fraction = float(self.data["condensate_fraction"][index])
        phase = "vacuum" if self.data["rho0"][index] == 0 else "MI" if alpha0 == 0 else "SF"
        self.header.set_text(f"Saved grid point: U = {1/x:.6g}, mu = {mu:.6g}, "
                             f"1/U = {x:.6g}  |  {phase}")
        self.cross.set_data([x], [mu])
        mi, coherent = reference_amplitudes(mu, float(self.data["rho0"][index]),
                                             self.data["psi"].shape[-1]-1)
        for bar, amplitude in zip(self.state_bars, self.data["psi"][index]):
            bar.set_height(amplitude)
        n = np.arange(mi.size)
        self.mi_points.set_offsets(np.column_stack((n, mi)))
        self.sf_points.set_offsets(np.column_stack((n, coherent)))
        for name, bar, label in zip(self.observable_names, self.bars, self.value_labels):
            value = float(self.data[name][index])
            height = value if np.isfinite(value) else 0.
            bar.set_height(height)
            label.set_y(height+.025*max(1., self.observable_max))
            label.set_text(f"{value:.4g}" if np.isfinite(value) else "undefined")
        self.energy_text.set_text(f"e0/U = {x*energy:.6g};  e0 = {energy:.6g}"
                                  + ("\nVacuum: condensate fraction undefined" if np.isnan(fraction) else ""))
        self.response_line.set_ydata(self.data["source_m"][index])
        self.energy_line.set_ydata(self.data["source_energy"][index]-baseline)
        self.response_point.set_data([alpha0], [self.data["m0"][index]])
        self.energy_point.set_data([alpha0], [energy-baseline])
        for line in (self.response_vertical, self.energy_vertical):
            line.set_xdata([alpha0, alpha0])
        canvas = self.figure.canvas
        if self._blit and self._background is not None:
            canvas.restore_region(self._background)
            for artist in self._artists:
                self.figure.draw_artist(artist)
            canvas.blit(self.figure.bbox)
        else:
            canvas.draw_idle()
        return True


def explorer_figure(data, boundaries):
    """Return the interactive figure and retain its callback controller."""
    with plt.rc_context(theme_style(dark=True)):
        viewer = PhaseExplorer(data, boundaries)
    viewer.figure._ground_state_explorer = viewer
    return viewer.figure
