"""Compute and save selected figures for the unit-hopping mean-field model."""

import argparse
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", str(ROOT / ".matplotlib"))
os.environ.setdefault("MPLBACKEND", "Agg")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import figures as plots
from ground_state import boundary, density_contours, horizontal_data, phase_data, response_data
from settings import Accuracy, run_metadata


def generate_figures(accuracy, selected, output):
    """Compute each dataset once and render each selected figure in both themes."""
    selected = set(selected)
    if not selected or not selected <= {1, 2, 3, 4, 5}:
        raise ValueError("Select one or more figure numbers from 1 to 5.")
    output = Path(output)
    boundaries = [boundary(n, accuracy=accuracy) for n in range(1, 4)] if selected & {1, 2, 4} else ()
    if selected & {1, 2}:
        print("Computing the phase diagram...", flush=True)
        data = phase_data(accuracy=accuracy, progress=True)
        if 1 in selected:
            contours = density_contours(accuracy=accuracy, progress=True)
            plots.save_themes(output / "phase_diagram.pdf", plots.phase_figure,
                              data["alpha0"], contours, boundaries=boundaries)
        if 2 in selected:
            plots.save_themes(output / "condensate_fraction.pdf", plots.phase_figure,
                              data["condensate_fraction"], condensate=True, boundaries=boundaries)
    if 3 in selected:
        data = horizontal_data(accuracy=accuracy, progress=True)
        plots.save_themes(output / "horizontal_observables.pdf", plots.horizontal_figure, data)
    if 4 in selected:
        plots.save_themes(output / "phase_samples.pdf", plots.phase_figure,
                          samples=True, boundaries=boundaries)
    if 5 in selected:
        data = response_data(accuracy=accuracy, progress=True)
        plots.save_themes(output / "response_energy.pdf", plots.response_figure, data)
    metadata = run_metadata(accuracy, selected)
    (output / "run_settings.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(f"Saved light and dark PDFs and run_settings.json in {output}")


def main():
    precision = 0.1  # <1 for quick checks; >1 for finer calculations.
    figure = "all"  # "all", "1", "2", "3", "4", or "5".
    output = ROOT / "figures"

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", choices=["all", "1", "2", "3", "4", "5"], default=figure,
                        help="1: order parameter; 2: condensate fraction; 3: horizontal observables; "
                             "4: sample points; 5: response and energy; all: all five.")
    args = parser.parse_args()
    selected = {1, 2, 3, 4, 5} if args.figure == "all" else {int(args.figure)}
    generate_figures(Accuracy(precision), selected, output)


if __name__ == "__main__":
    main()
