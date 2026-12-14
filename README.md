# Infinitely many finite deficient places for a fixed modular multiplier

Yuanhongde Wang · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)  
Preprint · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [MIT](LICENSE)

[Calegari, Dimitrov, and Tang, §7.4.8, p. 695](https://math.uchicago.edu/~fcale/papers/UDC.pdf#page=69) ask whether the set of deficient places of a fixed multiplier is always finite. This preprint answers no with one fixed eight-dimensional multiplier and the same rational integer-power Fourier component for infinitely many primes. A separate appendix strengthens the result to all primes greater than 42 for that component. This does not address the separate questions about the infinite place.

The construction uses a hypergeometric pullback and a symmetric power. An exact coefficient valuation supplies a prime progression, and a Gauss-norm argument transports unboundedness into the fixed modular component.

## Verification

```sh
python3 verification/check.py
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true Audit.lean
```

Lean 4.33.1 with pinned Mathlib verifies the arithmetic of the prime progression, including the exact negative valuation of the rational hypergeometric coefficient and the arbitrary-index cutoff estimate. The [33 audited declarations](verification/axioms.txt) use only the standard axioms. An independent pure Python check verifies finite instances with exact arithmetic. The analytic pullback, norm transfer, cofinite appendix, and full modular theorem are proved in the paper, not in Lean.

AI assistance materially contributed to research, verification, and preparation. The independent AI-assisted mathematical checks are not external peer review. This work is a preprint, not a publication in JAMS.
