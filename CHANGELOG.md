# Changelog

## 1.0.1 (28 November 2026)
- Read Ikeda, J. Math. Soc. Japan 35 (1983) 437–444 in full. It does not contain the Theorem or Theorem A: it
  treats isomorphic groups (Theorems 1, 3, 4) and restates the odd-prime case as Theorem 2 (p. 443), citing the
  1980 paper. "Unread" wording replaced by page-specific citations (README, NOTE, CITATION.cff, .zenodo.json).

## 1.0.0 (28 November 2026)
- Lean 4 formalization of the Theorem for every odd d and every m (`lean/`, Lean v4.33.1, Mathlib 0df444a;
  axioms propext, Classical.choice, Quot.sound). `lean/Check.lean` restates the statement and checks it.
- Route changes in the formal proof: DFT injectivity relative to a set of primes instead of τ(χ) ≠ 0;
  full-modulus, coordinate-free Lemma 3; explicit periodic correction term in the one-non-essential-prime case.
- Statement note: `π` needs `open Real` in Lean (an auto-bound `π : ℂ` otherwise).
- README/NOTE status updated; "preliminary" removed.

## 0.2.1 (28 November 2026)
- Referee fixes (Astra x2, Gemini): s ≥ 2 in Lemmas 2(b) and 4, clarifications (`REVIEW-RESPONSES.md`).

## 0.2.0
- Proof of the odd-d conjecture for every m (paper, preliminary).

## 0.1.0
- Proof when m has at most two distinct prime factors (now the Appendix, Theorem A).
