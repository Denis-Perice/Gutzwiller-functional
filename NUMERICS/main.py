"""Save themed PDFs or explore saved ground states with the mouse."""

import argparse
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", str(ROOT / ".matplotlib"))
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

from ground_state import boundary, density_contours, horizontal_data, phase_data, response_data
from settings import Accuracy, run_metadata
from state_cache import WEB_DIRECTORY, load_phase_run, track_phase_run


def generate_figures(accuracy, selected, output, cache_dir=None):
    """Save selected PDFs, publish freshly computed phase data, and return it."""
    import matplotlib
    matplotlib.use("Agg")
    import figures as plots

    selected = set(selected)
    if not selected or not selected <= {1, 2, 3, 4, 5, 6}:
        raise ValueError("Select one or more figure numbers from 1 to 6.")
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    print("Loading or computing the saved phase diagram and source lookup...", flush=True)
    with track_phase_run() as run:
        phase = phase_data(accuracy=accuracy, progress=True, cache_dir=cache_dir,
                           include_responses=True)
    boundaries = ([boundary(n, accuracy=accuracy) for n in plots.lobe_occupations()]
                  if selected & {1, 2, 4, 6} else ())
    if selected & {1, 2, 6}:
        if 1 in selected:
            contours = density_contours(accuracy=accuracy, progress=True, cache_dir=cache_dir)
            plots.save_themes(output / "phase_diagram.pdf", plots.phase_figure,
                              phase["alpha0"], contours, boundaries=boundaries)
        if 2 in selected:
            plots.save_themes(output / "condensate_fraction.pdf", plots.phase_figure,
                              phase["condensate_fraction"], condensate=True, boundaries=boundaries)
        if 6 in selected:
            plots.save_themes(output / "density.pdf", plots.phase_figure,
                              phase["rho0"], density=True, boundaries=boundaries)
    if 3 in selected:
        data = horizontal_data(accuracy=accuracy, progress=True, cache_dir=cache_dir)
        plots.save_themes(output / "horizontal_observables.pdf", plots.horizontal_figure, data)
    if 4 in selected:
        plots.save_themes(output / "phase_samples.pdf", plots.phase_figure,
                          samples=True, boundaries=boundaries)
    if 5 in selected:
        data = response_data(accuracy=accuracy, progress=True, cache_dir=cache_dir)
        plots.save_themes(output / "response_energy.pdf", plots.response_figure, data)
    metadata = run_metadata(accuracy, selected)
    metadata["cache_directory"] = str(Path(cache_dir).resolve()) if cache_dir is not None else None
    (output / "run_settings.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(f"Saved light and dark PDFs and run_settings.json in {output}")
    if run.updated:
        plots.save_web_explorer(output.parent, phase, run, progress=True)
        print(f"Saved web explorer in {output.parent / WEB_DIRECTORY}", flush=True)
    return phase


def _launch_monitor():
    """Remember the active Windows display before loading or computing the run."""
    if os.name != "nt":
        return None

    import ctypes
    from ctypes import wintypes

    user32 = ctypes.WinDLL("user32")
    user32.GetForegroundWindow.restype = wintypes.HWND
    user32.MonitorFromWindow.argtypes = (wintypes.HWND, wintypes.DWORD)
    user32.MonitorFromWindow.restype = wintypes.HMONITOR
    return user32.MonitorFromWindow(user32.GetForegroundWindow(), 2)  # nearest display


def run_explorer(accuracy, cache_dir, selected=None, output=None):
    """Open a matching saved run, or prepare it through the common PDF pipeline."""
    monitor = _launch_monitor()
    data = load_phase_run(cache_dir, accuracy)
    if data is None:
        data = generate_figures(accuracy, {1, 2, 3, 4, 5, 6} if selected is None else selected,
                                ROOT / "figures" if output is None else output, cache_dir=cache_dir)
    open_explorer(accuracy, data, monitor)
    return data


def open_explorer(accuracy, data, monitor=None):
    """Open the native window using supplied arrays, without loading or solving."""
    import matplotlib
    matplotlib.use("TkAgg")
    import matplotlib.pyplot as plt
    from explorer import explorer_figure, maximize_window
    from figures import lobe_occupations

    boundaries = [boundary(n, accuracy=accuracy) for n in lobe_occupations()]
    figure = explorer_figure(data, boundaries)
    maximize_window(figure.canvas.manager.window, monitor)
    plt.show(block=True)


def main():
    precision = 2  # <1 for quick checks; >1 for finer calculations.
    figure = "all"  # "all" or a number from "1" to "6".
    interactive = True  # True opens the viewer after preparing any missing run.
    output = ROOT / "figures"
    cache = ROOT / "solved-ground-states"

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", choices=["all", "1", "2", "3", "4", "5", "6"], default=figure,
                        help="1: order parameter; 2: condensate fraction; 3: horizontal observables; "
                             "4: sample points; 5: response and energy; 6: density; all: all six.")
    parser.add_argument("--explore", action=argparse.BooleanOptionalAction, default=interactive,
                        help="Open the hover viewer after preparation. Use --no-explore to skip the window.")
    args = parser.parse_args()
    accuracy = Accuracy(precision)
    selected = {1, 2, 3, 4, 5, 6} if args.figure == "all" else {int(args.figure)}
    if args.explore:
        run_explorer(accuracy, cache, selected=selected, output=output)
    else:
        os.environ.setdefault("MPLBACKEND", "Agg")
        generate_figures(accuracy, selected, output, cache_dir=cache)


if __name__ == "__main__":
    main()
