# Numerical ground states

[ground_state.py](ground_state.py) solves the mean-field problem. [figures.py](figures.py) generates the plots, and [explorer.py](explorer.py) displays saved results.

From `NUMERICS/` with Python 3.10 or later, run

```sh
python -m pip install -r requirements.txt
python main.py --no-explore
```

## Settings in [main.py](main.py)

Edit the first lines of `main()` before running.

- `precision` controls the cutoff, grid sizes and solver tolerance. Use `0.1` for a quick check (default) or **`2` for the paper** (occupations 0–29, 362 × 702 phase grid).
- `figure` selects `"all"` or `"1"` through `"6"`. Run `python main.py --help` for the list.
- `interactive = True` opens the viewer with `python main.py` (requires Tkinter). `--no-explore` skips the viewer and writes light and dark PDFs.
- `output` and `cache` default to `figures/` and `solved-ground-states/`, respectively.
