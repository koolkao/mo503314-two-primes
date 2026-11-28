# MathOverflow 503314: the odd-d conjecture holds when m has at most two prime factors

**Status: preliminary.** Paper proof; two independent referees (Fable, Gemini) CORRECT; no Lean.
Computer search: no odd-d counterexample for any m ≤ 4200. Version 0.1.0, 28 November 2026.
Novelty: new as far as we searched; Ikeda's 1983 paper (J. Math. Soc. Japan 35) has not yet been read, and this note
will be updated if it already contains the two-prime case.

## The question and the result

MathOverflow [503314](https://mathoverflow.net/questions/503314) ("Identity involving primitive roots of unity",
asked by emiliocba, 31 October 2025; no answers when last checked, 28 November 2026) considers m, d with
gcd(m, d) = 1, ξ = e^{2πi/m}, and integers r1, r2 of multiplicative order exactly d mod m with
gcd(r_i − 1, m) = 1, satisfying for all k ∈ ℤ

    Π_{u=1}^{d−1} (ξ^k − ξ^{k r1^u})(ξ^k − ξ^{−k r1^u}) = Π_{u=1}^{d−1} (ξ^k − ξ^{k r2^u})(ξ^k − ξ^{−k r2^u}).   (*)

**Conjecture (MO 503314).** If d is odd, then r1^c ≡ r2 (mod m) for some c, i.e. ⟨r1⟩ = ⟨r2⟩ in (ℤ/m)^×.

**Theorem A (this note).** The conjecture holds whenever m has at most two distinct prime factors, for every odd
d. Only the absolute values of (*) at k coprime to m are needed.

Known before: d an odd prime (Ikeda, Osaka J. Math. 17 (1980), Theorem 3.7) and (ℤ/m)^× cyclic, i.e. m = p^k
(Colantonio and Lauret, arXiv:2602.12939, Remark 2.6 and Corollary 1.8). The general case (three or more prime
factors) is still open, as is Question 5.3 of Colantonio and Lauret, which we do not answer.

The proof (NOTE.md) uses Dirichlet characters that are nontrivial on every prime-power factor (where non-unit
exponents drop out and L(1, χ) ≠ 0), field norms to recover the orders of r_i modulo each prime power, and a
"chain rule" on the multiset {g − 1} that forces every generator t of ⟨r1⟩ to satisfy t ≡ 3 modulo some prime
of m; with two primes this is impossible.

## Files

- `NOTE.md`: credits, statement and full proof.
- `code/search.py`: exact search. For each m it groups the admissible subgroups ⟨r⟩ by d and compares the
  polynomials Π (1 − x^{±r^u − 1}) modulo x^m − 1 (hash mod a 31-bit prime, every collision re-checked in exact
  integer arithmetic). Equality of these polynomials is equivalent to (*).
- `code/fast.py`, `code/driver.py`: hash search for squarefree m (evaluation at an m-th root of unity modulo a
  61-bit prime, several points per divisor level, collisions re-checked exactly), run in short bursts with
  `state.json` checkpoints.
- `code/output/`: logs. `search_odd_3_400.log`, `search_odd_401_2000.log`, `search_odd_2001_4200.log`: odd d,
  no HIT line (no counterexample; the last run was started for 2001–10000 and stopped after m = 4200). `search_all_d_3_100.log`: all d, reproduces the asker's even-d table for
  m ≤ 100 exactly. `hash_search_state.json` and `hash_search_last_burst.log`: partial squarefree search (2588 of
  11481 prime sets done, no hit; `driver.py LIMIT SECONDS` resumes from `state.json` in the working directory,
  so copy `hash_search_state.json` there first).

## How to check

Python 3 with numpy and sympy (tested with Python 3.13, numpy 2, sympy 1.14).

    cd code
    python3 search.py 3 400 odd    # odd d only; prints HIT lines for counterexamples (none)
    python3 search.py 3 100 all    # all d; prints the 16 even-d classes of the MO table
    python3 fast.py 19,37 100      # hash search, m = 19·37, odd composite d ≥ 9 (no HIT)
    python3 fast.py 19,37 100 all  # same modulus, all d: even-d collisions appear as HIT lines

## Credits

The question, the conjecture and the even-d table are due to the MathOverflow asker; the reformulation as a
congruence modulo x^m − 1 is from Fedor Petrov's comment there. The method for prime d is Ikeda's (1980). The
proof was found and written by Claude Code agents directed by the author, Ming-Chih Kao (Stanford University),
who is responsible for the work.

## License

Apache-2.0. Cite via `CITATION.cff`.
