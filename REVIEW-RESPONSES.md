# Review responses (v0.2.0 → v0.2.1)

Part I of NOTE.md (the proof for every odd d) was refereed by four independent AI runs. Each was given the full
text of the proof and asked for a CORRECT / GAP / WRONG verdict section by section:

| Referee | Verdict | Text |
| --- | --- | --- |
| Fable (fresh instance, adversarial, with numerical checks) | OVERALL: CORRECT | summarised in NOTE.md; scripts in `code/referee_*.py` |
| Astra 6.2, run 1 (Lane A) | OVERALL: CORRECT, three fixes | not included (agent log) |
| Astra 6.2, run 2 (`codex exec -s read-only`, no tools) | OVERALL: CORRECT | `reviews/astra-6.2-v0.2.0.md` |
| Gemini 4 Neon (`agy --mode plan`, no tools) | OVERALL: CORRECT | `reviews/gemini-4-neon-v0.2.0.md` |

No referee found a gap in the proof of the Theorem. The two lemma-statement problems below were wrong only as
standalone statements for s = 1, a case the proof never uses them in. Line references are to the v0.2.0 text.

## Findings and responses

1. **Lemma 2(b) is false for s = 1** (Astra 1, Astra 2, Gemini). If m is prime, K_i(q) = G_i has order 2d and
   does not lie in H1 ∩ H2 (e.g. m = 7, r = 2). *Fixed:* "assume s ≥ 2" added to the statement, with the example.
   The proof already used s ≥ 2 and §5 calls 2(b) only for s ≥ 2.
2. **Lemma 4 is false for s = 1** (Astra 1, Astra 2, Gemini). The pair condition is vacuous: {1} and ⟨2⟩ in U_7.
   *Fixed:* "Let s ≥ 2" added to the statement. It is applied only for s ≥ 3.
3. **The kernel remark about Lemma 3 was too strong** (Astra 1, Astra 2). v0.2.0 said the map "has a kernel when
   some |K_j| ≤ 2", but it is injective for M = 77 with K_7 = {±1}, K_11 = U_11 (Astra 1) and for M = 91 with
   K_7 = {±1}, K_13 = U_13 (Astra 2). *Fixed:* the remark now says it "can have" a nontrivial kernel, and lists
   injective and non-injective examples. We confirmed both Astra examples numerically
   (`code/lemma3_kernel_examples.py`, `code/output/lemma3_kernel_examples.log`). The remark is not part of the
   proof.
4. **§1 needs injectivity on G_i, not only on d-torsion** (Gemini). Applying §0(d) mod m0 needs G_i → U_{m0}
   injective, i.e. injectivity on 2d-torsion. *Fixed:* §1 now notes that the kernel order Π p^{a−1} is odd and
   prime to d, hence prime to 2d.
5. **Which statement is proved by induction** (Gemini). §5 cited §0(d) for "the hypotheses hold mod m/p_j", which
   gives (**) rather than (*). *Fixed:* §0(d) now defines "the hypotheses" with (**), and §5 says that the induction
   proves the Theorem with (*) replaced by (**). It also spells out the descent: injectivity mod m/p_j by 2(a)
   gives order d, the gcd conditions descend, and (**) restricts to μ_{m/p_j}. Both referees confirmed there is
   no circularity.
6. **(**) vs (*), "equivalent form"** (Astra 2). The computation in §0(d) shows (**) is equivalent to the
   *absolute values* of (*) agreeing. *Clarified:* §0(d) is now titled "Absolute-value form", says that only
   (*) ⇒ (**) is used, and records Astra's argument that (**) also gives the complex identity (*): at
   ζ = e^{2πi/e}, ζ^{−1}(ζ − ζ^a)(ζ − ζ^{−a}) = 2cos(2π/e) − 2cos(2πa/e) ≥ 0, so both sides have the same
   phase, and Galois conjugation covers the other primitive e-th roots. Not needed for the Theorem.
7. **Notation clash in 2(b)** (Gemini). Φ_{m'}(1) means the cyclotomic polynomial, not Φ_G. *Fixed:* this is now
   said in the text.
8. **Factor 2 in 2(c)** (Gemini). Σ_x c_i(x)ψ(x) = 2 Σ_{g∈G_i, g−1∈U} ψ(g − 1) for even ψ. The factor is harmless,
   and it is now written out.
9. **"M odd" in Lemma 3 is redundant given |K_j| ≥ 3** (Gemini). *No change:* the hypothesis is harmless and holds
   in every application.
10. **Simpler ending for r = 0, s = 2** (Astra 2, Gemini). f(x + 2) = −f(x) with m odd gives f = −f directly.
    *No change:* the Fourier argument in the text is correct, and both referees accepted it.
11. **Human review** (Fable). A clean AI referee report is not a substitute for a human expert read before the
    result is publicised. *Agreed:* the status stays "preliminary".

Version 0.2.1 contains no change to the mathematical argument, only to statements, wording and remarks.
