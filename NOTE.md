# MathOverflow 503314: the odd-d conjecture holds

Ming-Chih Kao (Stanford University). Version 1.0.1, 28 November 2026.

**Status:** v1.0.0: full answer for odd d, machine-checked in Lean 4 (`lean/`, standard axioms only; see README for
the three route changes in the formal proof); three independent AI referees (Fable, Gemini, Astra) CORRECT on the
paper proof, two (Fable, Gemini) on the two-prime case; Ikeda 1983 read in full (v1.0.1; no overlap, see Credits).
v0.2.1 adds the referees' fixes (s ≥ 2 in Lemmas 2(b) and 4, and clarifications); see `REVIEW-RESPONSES.md`.

## Credits and prior work

- **The question.** MathOverflow [503314](https://mathoverflow.net/questions/503314), "Identity involving
  primitive roots of unity", asked by user emiliocba (31 October 2025, edited 23 November 2025). The question, the
  conjecture for odd d, the counterexample table for even d and m ≤ 100, and the link with the spectra of the
  lens spaces L(m; 1, r, …, r^{d−1}) are all from the asker. Fedor Petrov's comment there reformulates (*) as a
  congruence of polynomials modulo x^m − 1, which is how our search code tests it.
- **d an odd prime.** A. Ikeda, *On the spectrum of a Riemannian manifold of positive constant curvature II*,
  Osaka J. Math. 17 (1980), 691–702, doi:10.18910/10475, Theorem 3.7 (via Franz's lemma). We use his idea of
  removing the factors 1 − ξ^a with a not prime to m.
- **Ikeda 1983.** A. Ikeda, *On spherical space forms which are isospectral but not isometric*, J. Math. Soc.
  Japan 35 (1983), 437–444, doi:10.2969/jmsj/03530437 (read in full for v1.0.1). Theorem 1 (p. 442) shows that
  irreducible Type 1 space forms with *isomorphic* noncyclic groups are isospectral (an explicit bijection
  A^sB^t ↦ A^sB^{lt} matching characteristic polynomials via (3.9), p. 443); Theorem 2 (p. 443) states that for
  d an odd prime, (2d − 1)-dimensional forms with noncyclic groups are isospectral iff their groups are
  isomorphic, the "only if" part being quoted from the 1980 paper above; Theorems 3–4 (p. 444) give isospectral
  non-isometric pairs with isomorphic groups. The paper never compares different subgroups ⟨r_1⟩ ≠ ⟨r_2⟩ for
  composite d, and contains neither the Theorem nor Theorem A below.
- **(ℤ/m)^× cyclic (m = p^k).** Then ⟨r1⟩ = ⟨r2⟩ holds for any two elements of the same order; see
  M. Colantonio and E. A. Lauret, *The fundamental group of a spherical space form is not audible*,
  arXiv:2602.12939 v2 (August 2026; Doc. Math., in press), Remark 2.6 and Corollary 1.8. Their Question 5.3
  (isospectral spherical space forms of dimension ≡ 1 mod 4 with non-isomorphic fundamental groups) is the
  geometric problem behind the MO question. **We do not claim to answer Question 5.3.** The Theorem below concerns
  the identity (*) exactly as stated in MO 503314.
- **What is new here**, as far as we have searched (27–28 November 2026; Ikeda 1983 checked in full): the conjecture for every odd d and
  every m (Theorem, Part I), and, with a separate and shorter proof, the case where m has at most two distinct
  prime factors (Theorem A, Appendix; this was version 0.1.0).

**How the proofs were found.** The core argument of Part I (reduction to squarefree m, the norm and
primitive-character identities of Lemma 2, the K-invariance vanishing Lemma 3, Lemma 4 and the induction on the
number of prime factors) came from a brainstorm by Gemini 4 Neon (Google DeepMind). Lane A, a Claude Code agent
(Anthropic), checked every step by hand, rewrote it in the form given here and ran the numerical checks in
`code/`. Theorem A was found by Claude Code agents (Fable, Anthropic). All of this was directed by the author, who
is responsible for the work. Referees: a fresh Fable instance (adversarial, with numerical checks), Gemini 4 Neon and Astra 6.2
(two separate runs) each found Part I correct; their fixes are applied here (`REVIEW-RESPONSES.md`). Fable and
Gemini 4 Neon independently found the Appendix correct. These are AI referees; no human expert has checked the
proof yet. The Theorem (Part I, all odd d) is formalised in Lean 4 with Mathlib (`lean/`; v1.0.0), with
the route changes listed in README.md; the Appendix (Theorem A) is not formalised separately (it is a special case).

## Statement

**Setting.** m, d ≥ 2, gcd(m, d) = 1, ξ = e^{2πi/m}. The integers r1, r2 have multiplicative order exactly d
mod m and gcd(r_i − 1, m) = 1. Hypothesis (*): for all k ∈ ℤ,

  Π_{u=1}^{d−1} (ξ^k − ξ^{k r1^u})(ξ^k − ξ^{−k r1^u}) = Π_{u=1}^{d−1} (ξ^k − ξ^{k r2^u})(ξ^k − ξ^{−k r2^u}).

**Theorem.** If d is odd, then ⟨r1⟩ = ⟨r2⟩ in (ℤ/m)^×, that is, r1 ≡ r2^c (mod m) for some c. Only the
absolute values of the two sides of (*) are used. (d = 1 or m = 1 is trivial.)

**Theorem A (Appendix).** The same conclusion when m has at most two distinct prime factors, using only the
absolute values of (*) at k coprime to m. It is a special case of the Theorem, with an independent proof.

# Part I. Proof of the Theorem

## 0. Preliminaries
Notation: U_n = (ℤ/n)^×, H_i = ⟨r_i⟩, G_i = ±H_i, f = 1_{G1} − 1_{G2} on ℤ/m.
(a) m is odd (r_i odd would give 2 | r_i − 1). For p | m: ord_p(r_i) > 1, odd, divides p − 1, so p ≥ 7.
(b) −1 ∉ H_i; G_i = H_i × {±1} is cyclic of order 2d, H_i = G_i² is its unique subgroup of order d. So
    G1 = G2 ⇔ H1 = H2, and H1 ⊂ G2 ⇒ H1 = H2. G_i = −G_i, so f is even.
(c) For h ∈ H_i and p | m: −h ≢ 1 (mod p) (r^u ≡ −1 mod p impossible, odd order).
(d) Absolute-value form. Each factor ξ^k − ξ^{±k r^u} = ξ^k(1 − ξ^{k(±r^u − 1)}), and {±r^u : 1 ≤ u ≤ d−1} = G∖{±1}.
    Multiplying by the common factor |1 − ζ^{−2}| ≠ 0 (ζ ≠ ±1, m odd) gives, for every m-th root of unity ζ ≠ 1,
      Φ_{G1}(ζ) = Φ_{G2}(ζ),  Φ_G(ζ) := Π_{g ∈ G∖{1}} |1 − ζ^{g−1}|.          (**)
    If e | m and G → U_e is injective, Φ_G(ζ) for ζ ∈ μ_e equals Φ_{Ḡ}(ζ) with Ḡ = G mod e = ±⟨r mod e⟩.
    (**) is equivalent to the absolute values of (*) agreeing, and only this direction ((*) ⇒ (**)) is used. The
    complex identity (*) also follows from (**): for e | m, e > 1, at ζ = e^{2πi/e} one has
    ζ^{−1}(ζ − ζ^a)(ζ − ζ^{−a}) = 2cos(2π/e) − 2cos(2πa/e) ≥ 0 for every unit a mod e, so both sides of (*) have
    the common phase ζ^{d−1}; Galois conjugation gives the other primitive e-th roots (Astra).
    From now on "the hypotheses" means: ord_m(r_i) = d odd, gcd(r_i − 1, m) = 1, gcd(m, d) = 1 and (**).

## 1. Reduction to squarefree m
Let m0 = rad(m). For p^a ‖ m the kernel of U_{p^a} → U_p has order p^{a−1}, which is odd (m is odd) and prime
to d, so reduction mod m0 is injective on 2d-torsion, in particular on G_i and on d-torsion: ord_{m0}(r_i) = d,
gcd(r_i − 1, m0) = 1, gcd(m0, d) = 1, and by (d) the hypothesis (**) holds for m0 (restrict to μ_{m0}). If r1 ≡ r2^c mod m0, then r1 r2^{−c} is d-torsion and ≡ 1 mod m0, hence ≡ 1
mod m. So assume m = p_1 ⋯ p_s squarefree, and identify U_m = Π_j U_{p_j} (CRT coordinates x = (x_1,…,x_s)).
Let P_j be the averaging operator over x_j ∈ U_{p_j} on functions on U_m, and c := f(x+1) + f(x−1) on U_m
(c(x) = c_1(x) − c_2(x), c_i(x) = 1_{G_i}(x+1) + 1_{G_i}(x−1) = #{g ∈ G_i : g − 1 = ±x}, using G_i = −G_i).

## 2. Lemma 2 (consequences of (**))
(a) Zero pattern: for e | m, e > 1, Φ_{G_i}(ζ_e) = 0 iff G_i → U_e is not injective; so injectivity mod e is the
    same for i = 1, 2. Let S_ess = {p | m : G_i not injective mod m/p}.
(b) Kernels: assume s ≥ 2. For a prime q | m let K_i(q) = {g ∈ G_i : g ≡ 1 mod m/q}. Then
    K_1(q) = K_2(q) =: K_q ⊂ H1 ∩ H2. (For s = 1 the kernel is all of G_i, e.g. m = 7, r = 2; only s ≥ 2 is used.)
    Proof: N_i := Π_{u∈U_m} Φ_{G_i}(ξ^u) (all factors nonzero: G_i injective mod m). For a ≠ 0 with
    gcd(a, m) = t, m' = m/t: U_m → U_{m'} is onto with fibres of size φ(t), so Π_u |1 − ξ^{ua}| = Φ_{m'}(1)^{φ(t)},
    where here Φ_{m'} is the m'-th cyclotomic polynomial (not Φ_G), and Φ_{m'}(1) = q if m' = q is prime,
    = 1 if m' is composite squarefree. Hence
    N_i = Π_q q^{φ(m/q) (|K_i(q)| − 1)}. (For s ≥ 2, g ≡ 1 mod m/q forces g ∈ H_i by (c).) Unique factorization
    gives |K_1(q)| = |K_2(q)|; both lie in {x : x ≡ 1 mod m/q} ≅ U_q, which is cyclic, so they are equal.
    |K_q| is odd; q ∈ S_ess ⇔ |K_q| ≥ 3. (s = 1 is trivial: U_m cyclic.)
(c) Π_{j=1}^s (I − P_j) c = 0 on U_m.
    Proof: let ψ be an even primitive character mod m (= nontrivial on every U_{p_j}). Apply Σ_{u∈U_m} ψ̄(u) log(·)
    to (**) at ζ = ξ^u. A factor with a = g − 1 non-unit (p | a) depends only on u mod m/p, and ψ_p ≠ 1 kills it.
    A unit a contributes ψ(a)·T(ψ), T(ψ) = Σ_w ψ̄(w) log|1 − ξ^w| = −τ(ψ̄) L(1, ψ) ≠ 0 (expand
    −log|1 − ξ^w| = ½ Σ_n (ξ^{nw} + ξ^{−nw})/n, conditionally convergent; only the finite sum over w is
    interchanged; Σ_w ψ̄(w) ξ^{nw} = ψ(n) τ(ψ̄) for all n as ψ is primitive). Hence Σ_{g∈G_i, g−1∈U} ψ(g − 1) agree for
    i = 1, 2. As G_i = −G_i and ψ is even, Σ_x c_i(x) ψ(x) = 2 Σ_{g∈G_i, g−1∈U} ψ(g − 1), so
    Σ_x c(x) ψ(x) = 0 for all even primitive ψ; odd ψ give 0 because c is even. Π_j (I − P_j) is the projection
    onto the span of primitive characters.

## 3. Lemma 3 (K-invariance vanishing)
M = q_1⋯q_r squarefree odd (r ≥ 1), K_j ≤ U_{q_j} of order ≥ 3, K = Π K_j ≤ U_M. Let A, B : ℤ/M → ℚ be
K-invariant (A(tx) = A(x), t ∈ K) and supported on U_M, and h(x) = A(x+1) + B(x−1) on U_M. If
Π_{j=1}^r (I − P_j) h = 0 on U_M, then A ≡ B ≡ 0.
Proof. h = h − Π(I−P_j)h = Σ_j F_j with F_j independent of x_j (group terms by the least j with P_j present).
Extend F_j to ℤ/M: zero if some x_i = 0 (i ≠ j), independent of x_j ∈ ℤ/q_j. Then E := A(·+1) + B(·−1) − Σ F_j
vanishes on U_M, so E = Σ_j 1_{x_j = 0} E_j(x_{−j}). Additive Fourier transform ĝ(k) = Σ_x g(x) ζ_M^{kx},
k ∈ U_M, ζ_M^{k} = Π_j ω_j^{k_j} (ω_j primitive q_j-th roots): F̂_j(k) = 0, the transform of 1_{x_j=0}E_j does
not depend on k_j, so ζ_M^{−k} Â(k) + ζ_M^{k} B̂(k) = Σ_j Ẽ_j(k_{−j}). K-invariance gives Â(t) = Â(1),
B̂(t) = B̂(1) for t ∈ K. The ≥ 3 values z = ω_j^{t} (t ∈ K_j) are distinct; a relation a + bz + cz^{−1} = 0 at all of them makes
bz² + az + c vanish at ≥ 3 points, so a = b = c = 0: (1), (ω_j^{t}), (ω_j^{−t}) are linearly independent in ℂ^{K_j}; pick w_j with Σ w_j = 0, Σ w_j ω_j^{t} = 1, Σ w_j ω_j^{−t} = 0. Evaluating at k = t ∈ K,
weighting by Π w_j(t_j) and summing: RHS → 0, LHS → B̂(1). So B̂(1) = 0; with w̄_j, Â(1) = 0. Since M is
squarefree, {ζ_M^y : y ∈ U_M} is a ℚ-basis of ℚ(ζ_M), and A, B are ℚ-valued on U_M: A ≡ B ≡ 0.

## 4. Lemma 4 (pairs determine cyclic subgroups)
Let s ≥ 2. If H1, H2 ≤ Π_{j=1}^s U_{p_j} are cyclic and H1 mod p_a p_b = H2 mod p_a p_b for all a < b, then
H1 = H2. (For s = 1 the pair condition is vacuous: {1} and ⟨2⟩ in U_7.)
Proof. Let r1 = (u_j), r2 = (v_j) be generators. The pair condition (s ≥ 2) gives ⟨u_j⟩ = ⟨v_j⟩ =: C_j of order
d_j, so v_j = u_j^{k_j} with k_j a unit mod d_j. For a < b, (v_a, v_b) = (u_a, u_b)^{c_ab} gives c_ab ≡ k_a mod d_a and
c_ab ≡ k_b mod d_b, so k_a ≡ k_b mod gcd(d_a, d_b). The generalized CRT gives k ≡ k_j mod d_j for all j, so
r2 = r1^k ∈ H1; |H1| = |H2| = lcm_j d_j, so H1 = H2.

## 5. Induction on s (m squarefree)
The statement proved by induction is the Theorem with (*) replaced by (**) (the hypotheses of §0(d)).
s = 1: trivial (U_{p_1} is cyclic). s ≥ 2: assume it for fewer prime factors. Order S_ess = {p_1,…,p_r}.
For j > r, G_i is injective mod m/p_j by 2(a), so ord_{m/p_j}(r_i) = d; the gcd conditions descend, and (**)
holds mod m/p_j by restricting to μ_{m/p_j} and §0(d). So by induction
G1 mod (m/p_j) = G2 mod (m/p_j) =: Ḡ^{(j)}. Let L_i^{(j)} = {g mod m/p_j : g ∈ G_i, g ≡ 1 mod p_j} ≤ Ḡ^{(j)}.
Summing over x_j ∈ U_{p_j} (x_j + 1 ≠ 1, x_j − 1 ≠ −1) and using the bijection G_i → Ḡ^{(j)}:
  (p_j − 1) P_j c (x') = [1_{L2}(x'+1) − 1_{L1}(x'+1)] + [1_{−L2}(x'−1) − 1_{−L1}(x'−1)].       (‡)
Case r = 0, s ≥ 3: each pair p_a p_b divides some m/p_j (j ∉ {a,b}); Lemma 4.
Case r = 0, s = 2: L_i = {1}, so P_1 c = P_2 c = 0 and c = 0 on U_m by 2(c); for non-units x ≠ 0, c_i(x) = 0
  (g − 1 = ±x non-unit forces g = 1 by injectivity mod p_1, p_2), and c(0) = 0. So f(x+1) + f(x−1) ≡ 0 on ℤ/m;
  at k = 1: (ζ_m + ζ_m^{−1}) f̂(1) = 0, ζ_m + ζ_m^{-1} ≠ 0 (m odd), f supported on U_m ⇒ f ≡ 0.
Case r = s: K = Π K_{p_j} ≤ H1 ∩ H2 by 2(b), f is K-invariant; Lemma 3 with A = B = f and 2(c) ⇒ f ≡ 0.
Case 1 ≤ r ≤ s−2: for j > r pick k > r, k ≠ j: G1 ≡ G2 mod m/p_k ⇒ G1 mod p_j = G2 mod p_j ⇒ |L_1^{(j)}| =
  |L_2^{(j)}|, both subgroups of the cyclic Ḡ^{(j)} ⇒ equal ⇒ P_j c = 0 by (‡). So Π_{j≤r}(I − P_j) c = 0.
  M = p_1⋯p_r, K = Π_{j≤r} K_{p_j} (trivial on coordinates > r). For fixed x'' ∈ U_{m/M} put
  A(y') = f(y', x''+1), B(y') = f(y', x''−1): K-invariant, supported on U_M, A(x'+1) + B(x'−1) = c(x', x'').
  Lemma 3 ⇒ f(y', x''+1) = 0 for all y' ∈ U_M, x'' ∈ U_{m/M}. For h ∈ H1, −h has (−h)'' − 1 a unit by (c), so
  f(−h) = 0, −h ∈ G2, H1 ⊂ G2, H1 = H2.
Case r = s−1: M = m/p_s, K = Π_{j<s} K_{p_j} ≤ L_1^{(s)} ∩ L_2^{(s)} (elements of K_{p_j} are ≡ 1 mod p_s).
  From 2(c): Π_{j<s}(I − P_j)(c − P_s c) = 0. For fixed x_s ∈ U_{p_s} put
  Ã(y') = f(y', x_s+1) − (1_{L2} − 1_{L1})(y')/(p_s − 1), B̃(y') = f(y', x_s−1) − (1_{−L2} − 1_{−L1})(y')/(p_s − 1).
  By (‡), Ã(x'+1) + B̃(x'−1) = c(x', x_s) − P_s c(x'); Ã, B̃ are K-invariant, ℚ-valued, supported on U_M.
  Lemma 3 ⇒ f(y', x_s+1) = (1_{L2} − 1_{L1})(y')/(p_s − 1) ∈ {0, ±1/(p_s−1)}, while f ∈ {0, ±1} and p_s ≥ 7:
  so f(y', z) = 0 for all y' ∈ U_M, z ≢ 1 mod p_s. Take (y', z) = −h (h ∈ H1): −h ∈ G2, H1 = H2.  ∎

# Appendix. Theorem A: a separate proof when m has at most two prime factors

This is the proof of version 0.1.0, kept because it is independent of Part I and uses less: only the values of
(*) at k coprime to m. Inside the appendix, items (a)–(f) refer to A0 and § numbers to the appendix.

### A0. Preliminaries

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

### A1. Full-support character sums (any m)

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

### A2. The case m = q1 q2 (two primes p1 ≠ p2)

Let d_j = ord_{q_j}(r) and K_j = {h ∈ H : h ≡ 1 mod q_j}, so |K_j| = d/d_j.

(A2a) **Norms.** A factor 1 − ξ^{g−1} of P_G(ξ) is a non-unit of ℤ[ξ] iff ξ^{g−1} has prime-power order, i.e. iff
g ≡ 1 mod q_j for some j, i.e. g ∈ K_j∖{1}. Then ξ^{g−1} has order exactly q_{j'} (j' ≠ j) and
N_{ℚ(ξ)/ℚ}(1 − ξ^{g−1}) = p_{j'}^{φ(q_j)}. So

  |N(P_G(ξ))| = p_2^{(|K_1|−1) φ(q1)} · p_1^{(|K_2|−1) φ(q2)}.

The norm is the product of P_G(ξ^k) over k ∈ U, so it is determined by the absolute values at coprime k. Equal
values give equal |K_j|, hence equal d_j, for G1 and G2.

(A2b) **Projections.** Let C_1 be the unique subgroup of order d_1 of the cyclic group (ℤ/q1)^×. For
y ∈ (ℤ/q1)^×, the number of x ∈ X_G with x ≡ y − 1 mod q1 is 0 unless y ∈ ±C_1 ∖ {1}, and otherwise
d/d_1 − [y ∈ image of K_2 in C_1] − [y = −1]. The image of K_2 is the unique subgroup of order d/d_2 of C_1.
So the projection of X_G to the first coordinate depends only on (q1, d, d_1, d_2); likewise for the second
coordinate and for |X_G|.

(A2c) Hence all Fourier coefficients of the even function S_G(u) = 1_{X_G}(u) + 1_{X_G}(−u) on U agree for
G1 and G2: even characters nontrivial on both factors by §A1, characters trivial on a factor by (A2b), and odd
characters vanish on S_G. So S_{G1} = S_{G2}, i.e. X_{G1} ⊎ (−X_{G1}) = X_{G2} ⊎ (−X_{G2}) as multisets.

### A3. Chain rule (any m, assuming S_{G1} = S_{G2})

Let N = G1 ∩ G2 (it contains ±1) and A_i = G_i ∖ N; then A_i = −A_i. Elements of N contribute equally, so

  Σ_{g∈A_1, g−1∈U} ([g−1] + [1−g]) = Σ_{g∈A_2, g−1∈U} ([g−1] + [1−g]).

For x ∈ A_i with x − 1 ∈ U, the class [x − 1] occurs on the other side either as g' − 1 (then g' = x ∈ G_j,
impossible) or as 1 − g', so 2 − x ∈ A_j and x − 2 ∈ A_j. Applied to −x: if x + 1 ∈ U then x + 2 ∈ A_j.  (R)

Suppose H1 ≠ H2 and let s generate H1. By (b), s ∉ G2, so s ∈ A1; s ± 1 ∈ U by (c) and (d). By (R), s ± 2 ∈ A2,
so s² − 4 = (s − 2)(s + 2) ∈ G2. Also s² generates H1 and s² − 1 ∈ U, so s² − 2 ∈ A2. If s² − 3 ∈ U, then (R)
applied to s² − 2 ∈ A2 gives s² − 4 ∈ A1 ⊂ G1 ∖ G2, a contradiction. Since squaring permutes the generators of H1:

  (C) every generator t of H1 satisfies t ≡ 3 (mod p) for some prime p | m.

### A4. Conclusion for two primes

Let t generate H1. Then t, t², t⁴ are generators, and by (C) two of them are ≡ 3 modulo the same prime p.
t ≡ t² or t² ≡ t⁴ mod p forces t ≡ 1 mod p (t has odd order mod p), contradicting (c). So t ≡ t⁴ ≡ 3 mod p,
t³ ≡ 1 and 27 ≡ 1 mod p, so p | 26 and p = 13 (m is odd). Since t² ≡ 9 ≢ 3 mod 13, t² ≡ 3 mod p', the other
prime. Apply the same to the generator t² and the generators t², t⁴, t⁸: t⁸ ≡ 3 mod 13 would give t⁴ ≡ 1
mod 13, and t⁸ ≡ 3 ≡ t² mod p' would give t⁶ ≡ 1 mod p', i.e. 27 = 3³ ≡ (t²)³ ≡ 1 mod p', so p' = 13 = p.
Contradiction. Hence H1 = H2. ∎

(One prime factor: U is cyclic, so H1 = H2 at once. The argument never uses that t, t², t⁴, t⁸ are distinct, so
d = 3 and d = 7 cause no trouble.)

(Remark on the appendix: §A1 and §A3 hold for every m, but §A2 does not extend to three or more prime factors,
because characters trivial on some factors see exponents g − 1 with g in nontrivial kernels, which are invisible
at the levels where (*) reads 0 = 0. Part I gets around this with Lemma 2(b) and Lemma 3.)

# Checks and scope

- **Computation, independent of the proofs** (`code/`). For odd d there is no counterexample for any m ≤ 4200
  (exact search over all moduli, including prime powers and m with three or more prime factors). The same code
  with even d allowed reproduces the asker's table for m ≤ 100 exactly (16 classes, 21 pairs). A partial hash
  search over squarefree m ≤ 2·10^5 with 2–4 prime factors from the primes 5…397 (2588 of 11481 prime sets
  done, in increasing order of m) found no counterexample either.
- **Checks of Part I** (`code/check_full.py`, `code/referee_lemma3.py`, `code/referee_checks.py`; outputs in
  `code/output/`). The norm formula of Lemma 2(b) and the character identity behind Lemma 2(c) hold numerically
  on m = 1729, 2387, 20801 and on three 3-prime moduli (errors ≤ 3·10^{−7}). The linear map of Lemma 3 is
  injective on K-invariant pairs whenever all |K_j| ≥ 3 in the tested cases (M = 7, 13, 77, 91, 143, 1729). It
  can have a nontrivial kernel when some |K_j| ≤ 2: it does for M = 7 with |K| ≤ 2 and for M = 91 with K of
  order 3 × 1, but not for M = 91 with orders 3 × 2, nor (examples from the Astra referees) for M = 77 with
  K_7 = {±1}, K_11 = U_11 or M = 91 with K_7 = {±1}, K_13 = U_13 (`code/output/lemma3_kernel_examples.log`). So
  the hypothesis |K_j| ≥ 3 cannot simply be dropped, though it is not always necessary. Identity (‡) has no
  mismatch on 47 (pair, j) instances with G1 ≠ G2. A direct comparison of |(*)| over
  all admissible subgroups finds no collision for m = 91, 133, 217, 247, 1729, 2821, 4921, 9139, 63973; these
  moduli have few subgroups each, so this is a sanity check only.
- **Checks of the Appendix.** Referee checks confirmed the §A1 identity, the §A2a norm formula and the §A2b counts
  on 52 (m, H) pairs over 14 two-prime moduli, and that no two distinct admissible H share S_G for odd m < 2500
  with two prime factors. §A3 is checked only by reading, since no S_G collisions exist in that range.
- **Scope.** The identity (*) exactly as stated in MO 503314. We do not claim anything about Question 5.3 of
  Colantonio and Lauret.
