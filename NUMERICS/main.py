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


def generate_figures(accuracy, selected, output, cache_dir=None):
    """Reuse numerical datasets and draw each selected figure in both themes."""
    import figures as plots

    selected = set(selected)
    if not selected or not selected <= {1, 2, 3, 4, 5, 6}:
        raise ValueError("Select one or more figure numbers from 1 to 6.")
    output = Path(output)
    boundaries = ([boundary(n, accuracy=accuracy) for n in plots.lobe_occupations()]
                  if selected & {1, 2, 4, 6} else ())
    if selected & {1, 2, 6}:
        print("Loading or computing the saved phase diagram...", flush=True)
        data = phase_data(accuracy=accuracy, progress=True, cache_dir=cache_dir)
        if 1 in selected:
            contours = density_contours(accuracy=accuracy, progress=True, cache_dir=cache_dir)
            plots.save_themes(output / "phase_diagram.pdf", plots.phase_figure,
                              data["alpha0"], contours, boundaries=boundaries)
        if 2 in selected:
            plots.save_themes(output / "condensate_fraction.pdf", plots.phase_figure,
                              data["condensate_fraction"], condensate=True, boundaries=boundaries)
        if 6 in selected:
            plots.save_themes(output / "density.pdf", plots.phase_figure,
                              data["rho0"], density=True, boundaries=boundaries)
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


def run_explorer(accuracy, cache_dir):
    """Prepare lookup data, then open a native interactive Matplotlib window."""
    data = phase_data(accuracy=accuracy, progress=True, cache_dir=cache_dir,
                      include_responses=True)
    import matplotlib
    matplotlib.use("TkAgg")
    import matplotlib.pyplot as plt
    from explorer import explorer_figure
    from figures import lobe_occupations

    boundaries = [boundary(n, accuracy=accuracy) for n in lobe_occupations()]
    explorer_figure(data, boundaries)
    plt.show(block=True)


def main():
    precision = 1  # <1 for quick checks; >1 for finer calculations.
    figure = "all"  # "all" or a number from "1" to "6".
    interactive = False  # True opens the hover viewer instead of saving PDFs.
    output = ROOT / "figures"
    cache = ROOT / "solved-ground-states"

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", choices=["all", "1", "2", "3", "4", "5", "6"], default=figure,
                        help="1: order parameter; 2: condensate fraction; 3: horizontal observables; "
                             "4: sample points; 5: response and energy; 6: density; all: all six.")
    parser.add_argument("--explore", action="store_true", default=interactive,
                        help="Open the cached condensate-fraction map and hover panels.")
    args = parser.parse_args()
    accuracy = Accuracy(precision)
    if args.explore:
        run_explorer(accuracy, cache)
    else:
        os.environ.setdefault("MPLBACKEND", "Agg")
        selected = {1, 2, 3, 4, 5, 6} if args.figure == "all" else {int(args.figure)}
        generate_figures(accuracy, selected, output, cache_dir=cache)


if __name__ == "__main__":
    main()
