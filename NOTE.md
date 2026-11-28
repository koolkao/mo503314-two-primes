# MathOverflow 503314 when m has at most two distinct prime factors

Ming-Chih Kao (Stanford University). Version 0.1.0, 28 November 2026. **Preliminary.**

## Credits and prior work

- **The question.** MathOverflow [503314](https://mathoverflow.net/questions/503314), "Identity involving
  primitive roots of unity", asked by user emiliocba (31 October 2025, edited 23 November 2025). The question, the
  conjecture for odd d, the counterexample table for even d and m ≤ 100, and the link with the spectra of the
  lens spaces L(m; 1, r, …, r^{d−1}) are all from the asker. Fedor Petrov's comment there reformulates (*) as a
  congruence of polynomials modulo x^m − 1, which is how our search code tests it.
- **d an odd prime.** A. Ikeda, *On the spectrum of a Riemannian manifold of positive constant curvature II*,
  Osaka J. Math. 17 (1980), 691–702, doi:10.18910/10475, Theorem 3.7 (via Franz's lemma). We use his idea of
  removing the factors 1 − ξ^a with a not prime to m.
- **(ℤ/m)^× cyclic (m = p^k).** Then ⟨r1⟩ = ⟨r2⟩ holds for any two elements of the same order; see
  M. Colantonio and E. A. Lauret, *The fundamental group of a spherical space form is not audible*,
  arXiv:2602.12939 v2 (August 2026; Doc. Math., in press), Remark 2.6 and Corollary 1.8. Their Question 5.3
  (isospectral spherical space forms of dimension ≡ 1 mod 4 with non-isomorphic fundamental groups) is the
  geometric problem behind the MO question. **We do not claim to answer Question 5.3**, not even for two primes.
- What is new here, as far as we have searched (27–28 November 2026): the case of every odd d when m has exactly two
  distinct prime factors.

The proof was found and written by Claude Code agents (Fable, Anthropic) directed by the author, who is
responsible for the work. Two independent referee passes (a fresh Fable instance with numerical checks, and
Gemini 4 Neon) found no error. Nothing is formalised in Lean.

## Statement

**Setting.** m, d ≥ 2, gcd(m, d) = 1, ξ = e^{2πi/m}. The integers r1, r2 have multiplicative order exactly d
mod m and gcd(r_i − 1, m) = 1. d is odd. Hypothesis (*): for all k ∈ ℤ,

  Π_{u=1}^{d−1} (ξ^k − ξ^{k r1^u})(ξ^k − ξ^{−k r1^u}) = Π_{u=1}^{d−1} (ξ^k − ξ^{k r2^u})(ξ^k − ξ^{−k r2^u}).

**Theorem A.** If m has at most two distinct prime factors, then ⟨r1⟩ = ⟨r2⟩ in (ℤ/m)^×, that is, r1^c ≡ r2
(mod m) for some c. In fact the proof uses only the absolute values of the two sides of (*) for k coprime to m.

## 0. Preliminaries

Write U = (ℤ/m)^×, H_i = ⟨r_i⟩ (order d), m = Π_p q_p with q_p = p^{a_p}.

(a) m is odd: an odd-order unit r ≢ 1 mod 2 is impossible, since r odd gives 2 | r − 1. For every p | m,
    r_i ≢ 1 mod p.

(b) −1 ∉ H_i (d odd, m > 2), so G_i := ±H_i = ⟨−r_i⟩ is cyclic of order 2d and H_i is its unique subgroup of
    order d. Hence G1 = G2 ⇔ H1 = H2, and H_i ⊂ G_j implies H_i = H_j.

(c) Every generator t of H_i satisfies gcd(t − 1, m) = 1: if t = r^c with gcd(c, d) = 1 and p | t − 1, then
    d_p := ord_p(r) divides c and d, so d_p = 1, contradicting (a).

(d) For g ∈ −H_i, g − 1 is a unit: g ≡ 1 mod p would give r^u ≡ −1 mod p with r^u of odd order.

(e) For h ∈ H_i: h ≡ 1 mod p ⇔ h ≡ 1 mod q_p (H_i has order prime to p). So gcd(g − 1, m) is a product of full
    prime powers q_p.

(f) (*) is equivalent to P_{G_1}(ζ) = P_{G_2}(ζ) for every m-th root of unity ζ ≠ 1, where

      P_G(ζ) := Π_{g ∈ G∖{1,−1}} (1 − ζ^{g−1}).

    Each factor is ξ^k − ξ^{±k r^u} = ξ^k (1 − ξ^{k(±r^u − 1)}), the prefactor ξ^{2k(d−1)} is the same on both
    sides, and (−H∖{−1}) ∪ (H∖{1}) = G∖{±1}. At k ≡ 0 both sides are 0. We only use ζ = ξ^k with gcd(k, m) = 1.

## 1. Full-support character sums (any m)

Let X_G = {g − 1 : g ∈ G∖{±1}, g − 1 ∈ U} (a set, since g ↦ g − 1 is injective). Let χ be an even Dirichlet
character mod m that is nontrivial on every factor (ℤ/q_p)^× (via CRT). Then

  Σ_{k∈U} χ(k) log|P_G(ξ^k)| = T(χ) · Σ_{x∈X_G} χ̄(x),   T(χ) := Σ_{k∈U} χ(k) log|1 − ξ^k|.

*Proof.* For a non-unit exponent a = g − 1 we have g ∈ H (by (d)), so by (e) q_p | a for some p. Then ξ^{ka}
depends only on k mod m/q_p, and the sum of χ over each fibre of U → (ℤ/(m/q_p))^× vanishes because χ is
nontrivial on the kernel ≅ (ℤ/q_p)^×. For a unit a, substitute k → k a^{−1}.

T(χ) ≠ 0: the conductor f of χ has the same prime support as m, so {k ∈ U : k ≡ k0 mod f} is a full residue class
mod f and Π_{j<m/f} (1 − ξ^{k0+fj}) = 1 − e^{2πi k0/f}. Hence T(χ) = T_f(χ_f), which is a nonzero multiple of
L(1, χ̄_f) for the even primitive character χ_f ≠ 1 (classical).

Consequently (*) implies Σ_{X_{G1}} χ̄ = Σ_{X_{G2}} χ̄ for all such χ.

## 2. The case m = q1 q2 (two primes p1 ≠ p2)

Let d_j = ord_{q_j}(r) and K_j = {h ∈ H : h ≡ 1 mod q_j}, so |K_j| = d/d_j.

(2a) **Norms.** A factor 1 − ξ^{g−1} of P_G(ξ) is a non-unit of ℤ[ξ] iff ξ^{g−1} has prime-power order, i.e. iff
g ≡ 1 mod q_j for some j, i.e. g ∈ K_j∖{1}. Then ξ^{g−1} has order exactly q_{j'} (j' ≠ j) and
N_{ℚ(ξ)/ℚ}(1 − ξ^{g−1}) = p_{j'}^{φ(q_j)}. So

  |N(P_G(ξ))| = p_2^{(|K_1|−1) φ(q1)} · p_1^{(|K_2|−1) φ(q2)}.

The norm is the product of P_G(ξ^k) over k ∈ U, so it is determined by the absolute values at coprime k. Equal
values give equal |K_j|, hence equal d_j, for G1 and G2.

(2b) **Projections.** Let C_1 be the unique subgroup of order d_1 of the cyclic group (ℤ/q1)^×. For
y ∈ (ℤ/q1)^×, the number of x ∈ X_G with x ≡ y − 1 mod q1 is 0 unless y ∈ ±C_1 ∖ {1}, and otherwise
d/d_1 − [y ∈ image of K_2 in C_1] − [y = −1]. The image of K_2 is the unique subgroup of order d/d_2 of C_1.
So the projection of X_G to the first coordinate depends only on (q1, d, d_1, d_2); likewise for the second
coordinate and for |X_G|.

(2c) Hence all Fourier coefficients of the even function S_G(u) = 1_{X_G}(u) + 1_{X_G}(−u) on U agree for
G1 and G2: even characters nontrivial on both factors by §1, characters trivial on a factor by (2b), and odd
characters vanish on S_G. So S_{G1} = S_{G2}, i.e. X_{G1} ⊎ (−X_{G1}) = X_{G2} ⊎ (−X_{G2}) as multisets.

## 3. Chain rule (any m, assuming S_{G1} = S_{G2})

Let N = G1 ∩ G2 (it contains ±1) and A_i = G_i ∖ N; then A_i = −A_i. Elements of N contribute equally, so

  Σ_{g∈A_1, g−1∈U} ([g−1] + [1−g]) = Σ_{g∈A_2, g−1∈U} ([g−1] + [1−g]).

For x ∈ A_i with x − 1 ∈ U, the class [x − 1] occurs on the other side either as g' − 1 (then g' = x ∈ G_j,
impossible) or as 1 − g', so 2 − x ∈ A_j and x − 2 ∈ A_j. Applied to −x: if x + 1 ∈ U then x + 2 ∈ A_j.  (R)

Suppose H1 ≠ H2 and let s generate H1. By (b), s ∉ G2, so s ∈ A1; s ± 1 ∈ U by (c) and (d). By (R), s ± 2 ∈ A2,
so s² − 4 = (s − 2)(s + 2) ∈ G2. Also s² generates H1 and s² − 1 ∈ U, so s² − 2 ∈ A2. If s² − 3 ∈ U, then (R)
applied to s² − 2 ∈ A2 gives s² − 4 ∈ A1 ⊂ G1 ∖ G2, a contradiction. Since squaring permutes the generators of H1:

  (C) every generator t of H1 satisfies t ≡ 3 (mod p) for some prime p | m.

## 4. Conclusion for two primes

Let t generate H1. Then t, t², t⁴ are generators, and by (C) two of them are ≡ 3 modulo the same prime p.
t ≡ t² or t² ≡ t⁴ mod p forces t ≡ 1 mod p (t has odd order mod p), contradicting (c). So t ≡ t⁴ ≡ 3 mod p,
t³ ≡ 1 and 27 ≡ 1 mod p, so p | 26 and p = 13 (m is odd). Since t² ≡ 9 ≢ 3 mod 13, t² ≡ 3 mod p', the other
prime. Apply the same to the generator t² and the generators t², t⁴, t⁸: t⁸ ≡ 3 mod 13 would give t⁴ ≡ 1
mod 13, and t⁸ ≡ 3 ≡ t² mod p' would give t⁶ ≡ 1 mod p', i.e. 27 = 3³ ≡ (t²)³ ≡ 1 mod p', so p' = 13 = p.
Contradiction. Hence H1 = H2. ∎

(One prime factor: U is cyclic, so H1 = H2 at once. The argument never uses that t, t², t⁴, t⁸ are distinct, so
d = 3 and d = 7 cause no trouble.)

## Remarks

- §1 and §3 hold for every m. The gap for three or more prime factors is §2: characters trivial on some factors
  see exponents g − 1 with g in nontrivial kernels, which are invisible at the levels where (*) reads 0 = 0.
- **Computation** (`code/`). For odd d there is no counterexample for any m ≤ 4200 (exact search over all
  moduli, including prime powers and m with three or more prime factors). The same code with even d allowed
  reproduces the asker's table for m ≤ 100 exactly (16 classes, 21 pairs). A partial hash search over squarefree
  m ≤ 2·10^5 with 2–4 prime factors from the primes 5…397 (2588 of 11481 prime sets done, in increasing order of
  m) found no counterexample either.
- Referee checks (numerical) confirmed the §1 identity, the §2a norm formula and the §2b counts on 52 (m, H)
  pairs over 14 two-prime moduli, and that no two distinct admissible H share S_G for odd m < 2500 with two
  prime factors. §3 is checked only by reading, since no S_G collisions exist in that range.
