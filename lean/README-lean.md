# Lean 4 proof of the MO 503314 theorem (odd d)

Lean v4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. `lake exe cache get && lake build`.

| Module | Content |
|---|---|
| `Analytic` | Σ_w ψ⁻¹(w) log‖1 − e(w)‖ ≠ 0 for even primitive ψ ≠ 1 (Abel summation, Gauss sum, `LFunction_apply_one_ne_zero`) |
| `Norms` | Lemma 2(c) core (characters kill non-unit exponents), Fourier helpers, unit sums of log‖1 − e(ua)‖ |
| `UnitDFT` | DFT injectivity relative to a set T of primes (replaces τ(χ) ≠ 0) |
| `Lemma3` | Lemma 3 at the full modulus: averaging operator over 1, t, t², one prime at a time |
| `CharDecomp` | orthogonal to all χ with T ⊆ primes(cond χ) ⇒ sum of (N/p)-periodic functions, p ∈ T |
| `TwoC` | the hypothesis `Hyp`, descent to divisors, `ind`/`ff`/`cc`, Lemma 2(c) |
| `Kernels` | Lemma 2(b): norm sums, unique factorization, equal orders mod N/q, a common kernel element |
| `Lemma4` | generalized CRT; pairwise agreement gives agreement |
| `Fibre` | identity (‡) and orthogonality from fibre sums / periodicity |
| `Main` | cases of the induction, prime case, `core` (squarefree N), reduction to the radical, `theorem mo503314` |
| `Check` | the statement restated (from `Statement.lean.txt`) and proved by `exact mo503314 …` |

`MO503314Full.lean` is all modules concatenated (single file; not in the Lake library).
