# Reproducing the checks

Run `python3 verification/check.py` from the repository root. The script uses only the Python standard library and exact integer/rational arithmetic. It checks finite cases and is not the proof.

The Lean project in `lean/` contains four modules plus an independent axiom-printing file. It was verified serially under Lean 4.33.1 and the pinned Mathlib revision, treating warnings as errors; all printed declarations depend only on the permitted standard axioms.
