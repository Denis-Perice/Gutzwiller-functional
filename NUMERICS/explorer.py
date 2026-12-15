"""Mouse-driven views of saved phase-grid states; no solver is used here."""

from math import lgamma

import matplotlib.pyplot as plt
import numpy as np
from matplotlib import patheffects
from matplotlib.ticker import MaxNLocator

from figures import CMAP, DARK_COLOURS, DARK_FONT, theme_style
from settings import MUMIN, MUMAX, XMAX, atomic_detuning


def reference_amplitudes(J, mu, rho, cutoff):
    """Atomic delta and coherent amplitudes, restricted to the displayed basis."""
    n = np.arange(cutoff + 1)
    # At nonnegative integer mu-J choose the lower of the two atomic minimizing occupations.
    mi = (n == max(0, int(np.ceil(atomic_detuning(J, mu))))).astype(float)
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
        self._landscape = self.figure.add_gridspec(2, 3, width_ratios=(1.15, 1, 1))
        self._portrait = self.figure.add_gridspec(3, 2, height_ratios=(1.7, 1, 1))
        grid = self._landscape
        self.map_ax = self.figure.add_subplot(grid[:, 0])
        self.state_ax = self.figure.add_subplot(grid[0, 1])
        self.observables_ax = self.figure.add_subplot(grid[1, 1])
        self.response_ax = self.figure.add_subplot(grid[0, 2])
        self.energy_ax = self.figure.add_subplot(grid[1, 2], sharex=self.response_ax)

        image = self.map_ax.imshow(
            np.ma.masked_invalid(data["condensate_fraction"]), origin="lower",
            extent=(0, XMAX, MUMIN, MUMAX), aspect="auto", interpolation="nearest",
            cmap=CMAP.with_extremes(bad="#525252"), vmin=0, vmax=1,
        )
        self.map_ax.set(xlim=(0, XMAX), ylim=(MUMIN, MUMAX), xlabel=r"$J$")
        self.map_ax.set_ylabel(r"$\mu$", rotation=0, va="center", labelpad=10)
        hint = self.map_ax.annotate("Hover to select a saved grid point", (.5, 0),
                                    xycoords=self.map_ax.xaxis.label, xytext=(0, -8),
                                    textcoords="offset points", ha="center", va="top")
        self.header = self.map_ax.annotate("", (.5, 0), xycoords=hint, xytext=(0, -5),
                                           textcoords="offset points", ha="center", va="top")
        self.map_ax.set_box_aspect(1)
        self.figure.colorbar(image, ax=self.map_ax, orientation="horizontal",
                             location="top", label=r"$\alpha_0^2/\rho_0$", shrink=.9)
        for x, mu in boundaries:
            self.map_ax.plot(x, mu, color="black", linewidth=.8)
        self.map_ax.plot([0, XMAX], [0, 0], color="black", linewidth=.8)
        self.cross, = self.map_ax.plot([], [], marker="+", color="black",
                                       markersize=12, markeredgewidth=1.6, linestyle="none")
        self.cross.set_path_effects([patheffects.withStroke(linewidth=3.5, foreground="white")])

        n = np.arange(data["psi"].shape[-1])
        self.state_bars = self.state_ax.bar(n, np.zeros_like(n), width=.78,
                                             color=DARK_COLOURS[0], label=r"Ground state $\varphi_0$")
        self.mi_points = self.state_ax.scatter(n, np.zeros_like(n), s=30, marker="o",
                                                color=DARK_COLOURS[1], zorder=3,
                                                label=r"MI reference $|n_0\rangle$")
        self.sf_points = self.state_ax.scatter(n, np.zeros_like(n), s=42, marker="x",
                                                color=DARK_COLOURS[2], linewidths=1.4,
                                                label=r"SF reference $\varphi_{coh}(\sqrt{\rho_0})$", zorder=3)
        self.state_ax.set(xlim=(-.5, n[-1]+.5), ylim=(0, 1.12),
                          xlabel=r"Occupation $n$", title="Nonnegative amplitudes and references")
        self.state_ax.set_ylabel(r"$\langle n \mid \varphi_0\rangle$", rotation=0, va="center", labelpad=24)
        self.state_ax.legend(handles=[self.mi_points, self.sf_points, self.state_bars],
                             loc="upper right", frameon=False, fontsize=9)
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
        self.response_ax.plot(source, source, "--", color=DARK_FONT, alpha=.6, label=r"$\alpha$")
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
                           title=r"Reduced energy and minimum: $\widetilde{E}_0(\alpha)-\widetilde{E}_0(0)$")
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
            return
        if self._blit:
            self._background = self.figure.canvas.copy_from_bbox(self.figure.bbox)
            for artist in self._artists:
                self.figure.draw_artist(artist)

    def _on_resize(self, event):
        self._background = None
        portrait = self.figure.get_figheight() > self.figure.get_figwidth()
        grid = self._portrait if portrait else self._landscape
        if self.map_ax.get_gridspec() is grid:
            return
        # The four detail panels occupy the bottom-right 2 by 2 block in either layout.
        self.map_ax.set_subplotspec(grid[0, :] if portrait else grid[:, 0])
        self.state_ax.set_subplotspec(grid[-2, -2])
        self.observables_ax.set_subplotspec(grid[-1, -2])
        self.response_ax.set_subplotspec(grid[-2, -1])
        self.energy_ax.set_subplotspec(grid[-1, -1])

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
        self.header.set_text(f"Saved grid point: J = {x:.6g}, μ = {mu:.6g}  |  {phase}")
        self.cross.set_data([x], [mu])
        mi, coherent = reference_amplitudes(x, mu, float(self.data["rho0"][index]),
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
        self.energy_text.set_text(r"$E_0(\varphi_0)$" + f" = {energy:.6g}"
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


def maximize_window(window, monitor=None):
    """Maximize the Tk viewer on the launch display with native window controls."""
    if monitor is not None:
        _place_on_monitor(window, monitor)

    def zoom(active):
        if window.tk.call("tk", "windowingsystem") == "x11":
            window.attributes("-zoomed", active)
        else:
            window.state("zoomed" if active else "normal")

    window.bind("<Escape>", lambda event: zoom(False), add="+")
    zoom(True)


def _place_on_monitor(window, monitor):
    """Set the Windows restore position before maximizing."""
    import ctypes
    from ctypes import wintypes

    class MonitorInfo(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("screen", wintypes.RECT),
                    ("work", wintypes.RECT), ("flags", wintypes.DWORD)]

    # Query pixel bounds after TkAgg has configured DPI scaling.
    user32 = ctypes.WinDLL("user32")
    info = MonitorInfo(ctypes.sizeof(MonitorInfo))
    if not user32.GetMonitorInfoW(wintypes.HMONITOR(monitor), ctypes.byref(info)):
        return  # The display was disconnected.

    x, y = info.work.left, info.work.top
    width, height = info.work.right - x, info.work.bottom - y
    window.geometry(f"{9*width//10}x{9*height//10}+{x + width//20}+{y + height//20}")
    window.update_idletasks()


def explorer_figure(data, boundaries):
    """Return the interactive figure and retain its callback controller."""
    with plt.rc_context(theme_style(dark=True)):
        viewer = PhaseExplorer(data, boundaries)
    viewer.figure._ground_state_explorer = viewer
    return viewer.figure
