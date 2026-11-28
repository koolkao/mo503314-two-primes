# MathOverflow 503314: the odd-d conjecture holds

**Status:** v1.0.0: full answer for odd d, **machine-checked in Lean 4** (Mathlib, `lean/`, standard axioms
only); paper proof refereed by three independent AI referees (Fable, Gemini, Astra: CORRECT on the full proof, two on
the two-prime case); Ikeda 1983 read in full (v1.0.1): it does not contain the Theorem.
Computer search: no odd-d counterexample for any m ≤ 4200. Version 1.0.1, 28 November 2026 (v1.0.0 with the Ikeda 1983 check; v1.0.0 was v0.2.1 plus the Lean
formalization; v0.2.1 had the referees' fixes, see `REVIEW-RESPONSES.md`; v0.1.0 had the two-prime case only). The referees are AI models; no
human expert has checked the proof yet. Novelty: new as far as we searched. Ikeda's 1983 paper (J. Math. Soc. Japan 35 (1983) 437–444,
doi:10.2969/jmsj/03530437) has now been read in full: it treats isospectral spherical space forms with *isomorphic*
noncyclic Type 1 groups and only restates the odd-prime case of this question (see "Known before"); it does not
contain the Theorem or Theorem A.

## The question and the result

MathOverflow [503314](https://mathoverflow.net/questions/503314) ("Identity involving primitive roots of unity",
asked by emiliocba, 31 October 2025; no answers when last checked, 28 November 2026) considers m, d with
gcd(m, d) = 1, ξ = e^{2πi/m}, and integers r1, r2 of multiplicative order exactly d mod m with
gcd(r_i − 1, m) = 1, satisfying for all k ∈ ℤ

    Π_{u=1}^{d−1} (ξ^k − ξ^{k r1^u})(ξ^k − ξ^{−k r1^u}) = Π_{u=1}^{d−1} (ξ^k − ξ^{k r2^u})(ξ^k − ξ^{−k r2^u}).   (*)

**Conjecture (MO 503314).** If d is odd, then r1^c ≡ r2 (mod m) for some c, i.e. ⟨r1⟩ = ⟨r2⟩ in (ℤ/m)^×.

**Theorem (this note).** The conjecture holds: for every odd d and every m as above, ⟨r1⟩ = ⟨r2⟩. Only the
absolute values of (*) are used.

**Theorem A (appendix; v0.1.0).** A separate, shorter proof when m has at most two distinct prime factors, using
only the absolute values of (*) at k coprime to m.

Known before: d an odd prime (Ikeda, Osaka J. Math. 17 (1980), Theorem 3.7, the algebraic step of his
Theorem 3.1; restated geometrically in Ikeda, J. Math. Soc. Japan 35 (1983), Theorem 2, p. 443, whose "only if"
part cites the 1980 paper) and (ℤ/m)^× cyclic, i.e. m = p^k
(Colantonio and Lauret, arXiv:2602.12939, Remark 2.6 and Corollary 1.8). We do not claim to answer Question 5.3
of Colantonio and Lauret (isospectral spherical space forms), which is the geometric problem behind the MO
question; our result concerns (*) as stated there.

The proof (NOTE.md, Part I) reduces to squarefree m, then uses (**) at roots of unity of every order: the zero
pattern and field norms show that G_i = ±⟨r_i⟩ have the same kernels modulo each m/q; even primitive Dirichlet
characters (where non-unit exponents drop out and L(1, ψ) ≠ 0) give a vanishing identity for the shifted
difference f(x + 1) + f(x − 1) of the indicator functions; a K-invariance vanishing lemma (additive Fourier
analysis on ℤ/M, M squarefree) and a lemma that pairwise projections determine a cyclic subgroup then finish an
induction on the number of prime factors. The appendix proof of Theorem A instead uses a "chain rule" on the
multiset {g − 1}.

## Lean formalization (v1.0.0)

`lean/` is a Lake project (Lean v4.33.1, Mathlib `0df444a`, the pinned environment of formal-conjectures) that
proves the Theorem for every odd d and every m, as `theorem mo503314` in `lean/Main.lean`, with axioms
`propext, Classical.choice, Quot.sound` only. `lean/Check.lean` restates the statement independently (the text of
`lean/Statement.lean.txt`) and proves it by `exact mo503314 …`. `lean/MO503314Full.lean` is the same proof as one
file (not part of the Lake build; check it with `lake env lean MO503314Full.lean`). Build: `cd lean && lake exe
cache get && lake build`; `BUILD-LOG.txt` records a build from a fresh clone. The formal proof follows Part I with
three changes of route: (1) instead of τ(χ) ≠ 0 for imprimitive characters (absent from Mathlib) it uses injectivity
of the additive Fourier transform relative to a set T of primes (a function vanishing at multiples of primes in T,
whose transform vanishes at frequencies prime to T, is zero); (2) Lemma 3 is proved at the full modulus,
coordinate-free (averaging over the multipliers 1, t, t² one prime at a time), so the "fix the other coordinates"
step disappears; (3) the case with one non-essential prime p uses an explicit (N/p)-periodic correction term
λ(y) = Λ(y mod N/p)/(p − 1). The analytic input L(1, ψ) ≠ 0 is Mathlib's. The formalization was written by Lane A,
a Claude Code agent (Anthropic); module list in `lean/README-lean.md`.

**Note on the statement.** In Lean, `π` must come from `open Real`; with only `open Complex` an auto-bound
implicit `π : ℂ` silently changes the meaning. `lean/Statement.lean.txt` uses `open Complex Real`.

## Files

- `NOTE.md`: credits, statement, the proof of the Theorem (Part I) and the proof of Theorem A (Appendix).
- `code/search.py`: exact search. For each m it groups the admissible subgroups ⟨r⟩ by d and compares the
  polynomials Π (1 − x^{±r^u − 1}) modulo x^m − 1 (hash mod a 31-bit prime, every collision re-checked in exact
  integer arithmetic). Equality of these polynomials is equivalent to (*).
- `code/fast.py`, `code/driver.py`: hash search for squarefree m (evaluation at an m-th root of unity modulo a
  61-bit prime, several points per divisor level, collisions re-checked exactly), run in short bursts with
  `state.json` checkpoints.
- `code/check_full.py`: numerical checks of Lemma 2(b) (norm formula) and the character identity behind
  Lemma 2(c) on m = 1729, 2387, 20801. `code/referee_lemma3.py`: rank of the Lemma 3 linear map on K-invariant
  pairs (injective when all |K_j| ≥ 3; kernels when some |K_j| ≤ 2). `code/referee_checks.py thm`: direct
  comparison of |(*)| over all admissible subgroups for 9 moduli up to 63973; `code/referee_checks.py lemmas`:
  Lemma 2(b), 2(c) and identity (‡) on three 3-prime moduli. The last two scripts were written by the Fable
  referee.
- `REVIEW-RESPONSES.md`: referee findings on v0.2.0 and how v0.2.1 answers them; `reviews/`: the full Astra
  and Gemini reports.
- `code/lemma3_kernel_examples.py`: the Lemma 3 cases raised by the Astra referees (log in `code/output/`).
- `code/output/`: logs. `check_full.log`, `referee_lemma3.log`, `referee_checks_thm.log`,
  `referee_checks_lemmas.log`: outputs of the four checks above (v0.2.0, run 28 November 2026).
  `search_odd_3_400.log`, `search_odd_401_2000.log`, `search_odd_2001_4200.log`: odd d, no HIT line (no
  counterexample; the last run was started for 2001–10000 and stopped after m = 4200). `search_all_d_3_100.log`:
  all d, reproduces the asker's even-d table for m ≤ 100 exactly. `hash_search_state.json` and `hash_search_last_burst.log`: partial squarefree search (2588 of
  11481 prime sets done, no hit; `driver.py LIMIT SECONDS` resumes from `state.json` in the working directory,
  so copy `hash_search_state.json` there first).

## How to check

Python 3 with numpy and sympy (tested with Python 3.13, numpy 2, sympy 1.14).

    cd code
    python3 search.py 3 400 odd    # odd d only; prints HIT lines for counterexamples (none)
    python3 search.py 3 100 all    # all d; prints the 16 even-d classes of the MO table
    python3 fast.py 19,37 100      # hash search, m = 19·37, odd composite d ≥ 9 (no HIT)
    python3 fast.py 19,37 100 all  # same modulus, all d: even-d collisions appear as HIT lines
    python3 check_full.py          # Lemma 2(b), 2(c) numerics (seconds)
    python3 referee_lemma3.py      # Lemma 3 injectivity ranks
    python3 referee_checks.py thm  # direct search on 9 moduli
    python3 referee_checks.py lemmas
    python3 lemma3_kernel_examples.py

## Credits

The question, the conjecture and the even-d table are due to the MathOverflow asker; the reformulation as a
congruence modulo x^m − 1 is from Fedor Petrov's comment there. The method for prime d is Ikeda's (1980). The
core argument of the full proof came from a Gemini 4 Neon (Google DeepMind) brainstorm; it was checked step by
step and rewritten by Lane A, a Claude Code agent (Anthropic). The two-prime proof (Theorem A) was found by
Claude Code agents (Fable). All of this was directed by the author, Ming-Chih Kao (Stanford University), who is
responsible for the work.

## License

Apache-2.0. Cite via `CITATION.cff`. Changes: `CHANGELOG.md`.
