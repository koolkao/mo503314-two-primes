# astra (127 s)

The proof establishes the theorem for every odd \(d\), including the stronger version that assumes only equality of absolute values. The induction uses every lemma within its valid range. Two lemma statements need an \(s\ge 2\) qualification, and the final remark about kernels is false if read as a general claim. Line numbers below refer to the supplied `theorem-full.md`.

### Statement and §0 — CORRECT

Lines 3–8 match the MO question as quoted. Since both generators have order \(d\), the congruence \(r_1\equiv r_2^c\pmod m\) implies equality of their subgroups and forces \(\gcd(c,d)=1\).

Lines 15–18 are correct. An even \(m\) would force each unit \(r_i\) to be odd, contradicting \(\gcd(r_i-1,m)=1\). At each \(p\mid m\), the local order is an odd divisor of \(p-1\) greater than one. This excludes \(2,3,5\). The odd order of \(H_i\) excludes \(-1\) both globally and in every local image. Thus \(G_i\) is cyclic of order \(2d\), and its subgroup of order \(d\) is unique.

**Equivalent form (lines 19–22).** The displayed calculation proves exactly that \((**)\) is equivalent to the absolute-value version of \((*)\). The added factor is nonzero at every nonidentity root because \(m\) is odd. At \(\zeta=1\), both original products vanish for \(d>1\).

If “equivalent” is intended to include the original *complex* equality, one further argument proves it. For each \(e>1\) dividing \(m\), take \(\zeta=e^{2\pi i/e}\). For a unit \(a\bmod e\),
\[
\zeta^{-1}(\zeta-\zeta^a)(\zeta-\zeta^{-a})
=2\cos(2\pi/e)-2\cos(2\pi a/e)\ \ge 0.
\]
Thus the two products at this root have the common phase factor \(\zeta^{d-1}\), and equality of magnitudes gives equality of products, including when they vanish. Galois conjugation gives the complex equality at every root of order \(e\). The forward implication alone suffices for the theorem.

### §1, squarefree reduction — CORRECT

Lines 24–30 use \(\gcd(m,d)=1\) at the necessary point. The kernel of reduction to \(\operatorname{rad}(m)\) has order \(\prod_{p^a\parallel m}p^{a-1}\), coprime to \(d\). It therefore meets the \(d\)-torsion trivially. Reduction is also injective on \(G_i\), as required by line 22, since the kernel has odd order coprime to \(d\), hence to \(2d\). The lifting argument works because \(U_m\) is abelian, so \(r_1r_2^{-c}\) is \(d\)-torsion. This covers prime powers and composite odd \(d\).

### §2, consequences of \((**)\)

**Lemma 2(a) — CORRECT.** At a primitive \(e\)-th root, a factor vanishes exactly when some \(g\ne1\) satisfies \(g\equiv1\pmod e\). This is precisely failure of injectivity. The \(e>1\) restriction in lines 33–34 causes no issue in the induction, where each deletion leaves at least one prime.

**Lemma 2(b) — WRONG as stated for \(s=1\), CORRECT for \(s\ge2\).** The norm computation in lines 36–40 is correct. For \(a=g-1\ne0\bmod m\), put \(t=\gcd(a,m)\) and \(m'=m/t\). Squarefreeness gives \(\gcd(t,m')=1\), so each unit modulo \(m'\) has \(\varphi(t)\) lifts. Multiplication by \(a/t\) permutes those units. The only contribution to the exponent of \(q\) comes from \(m'=q\), exactly the \(|K_i(q)|-1\) nonidentity kernel elements. Equal norms give equal kernel orders, and the coordinate group \(U_q\) is cyclic, so the kernels coincide.

For \(s\ge2\), a kernel element is \(1\) at another prime, excluding membership in \(-H_i\) by §0(c). This proves \(K_q\subset H_1\cap H_2\) and oddness. For \(s=1\), the kernel is all of \(G_i\). For example, take \(m=7,d=3,r_1=r_2=2\). Then \(K_7=U_7\) has order six. Put the restriction \(s\ge2\) on the containment and oddness assertions in lines 35–41. Section 5 already handles \(s=1\) separately.

**Lemma 2(c) — CORRECT.** At the primitive \(m\)-th roots all factors being logged are nonzero. A nonunit \(a=g-1\) omits at least one coordinate of \(u\) from \(\xi^{ua}\), so summing against the nontrivial local character kills that term. For a unit \(a\), substituting \(w=ua\) gives the stated factor \(\psi(a)\). In lines 45–47 one may take finite partial sums of the logarithm series first. The primitive Gauss-sum identity holds also for nonunit \(n\), with \(\psi(n)=0\), and evenness makes the two exponential terms equal after summation. This gives \(-\tau(\bar\psi)L(1,\psi)\), which is nonzero by primitivity and Dirichlet nonvanishing for the nonprincipal character \(\psi\).

Passing to \(c\) doubles the unit sum for even characters. Odd characters vanish against \(c\) by symmetry. On the character basis, \(P_j\) acts by one if the \(j\)-th component is trivial and by zero otherwise. Thus \(\prod_j(I-P_j)\) retains exactly the characters nontrivial in every coordinate, precisely the primitive characters for squarefree \(m\). Conjugation preserves this set, so the Fourier convention introduces no gap.

### §3, Lemma 3 — CORRECT

The extension on line 56 preserves independence of \(x_j\), even at \(x_j=0\). The error \(E\) is supported on the union of the coordinate hyperplanes. Its stated decomposition exists by assigning each point of the support to its first zero coordinate, which takes care of intersections.

At a unit frequency, the transform of each extended \(F_j\) vanishes by summing over \(x_j\). The transform of a term supported on \(x_j=0\) is independent of \(k_j\). The signs in the Fourier identity are correct for the stated positive-exponent convention. The \(\omega_j\) can be chosen using the CRT idempotents so that their product gives the specified factorization of \(\zeta_M^k\).

The three vectors in lines 60–61 are linearly independent by the quadratic-root argument. A complex linear functional can therefore take the prescribed three values, giving the weights \(w_j\). Each right-hand term is killed by a zero-sum weight in its missing coordinate. On the left, \(K\)-invariance makes the transforms constant on \(K\), and the product weights select \(\widehat B(1)\). Conjugating the weights selects \(\widehat A(1)\).

The rational-basis assertion on line 63 holds. For prime \(q_j\), the nonzero powers of \(\omega_j\) form a rational basis of \(\mathbb Q(\omega_j)\). Products of these bases span the compositum and number \(\prod_j(q_j-1)=\varphi(M)\), its degree. By CRT those products are exactly the unit powers of \(\zeta_M\). Rationality and unit support now give coefficientwise vanishing.

### §4, Lemma 4 — WRONG as stated for \(s=1\), CORRECT for \(s\ge2\)

Line 66 omits the restriction that line 67 uses. In \(U_7\), the distinct cyclic subgroups \(\{1\}\) and \(\langle2\rangle\) satisfy every pair condition vacuously. Add \(s\ge2\) to the statement. Then each coordinate occurs in a pair, the pairwise exponent congruences are exactly the generalized CRT compatibility conditions, and the common coordinate orders give the same global order. The sole application is at \(s\ge3\).

### §5, induction and \((‡)\) — CORRECT

**Descent (lines 73–75).** For \(j>r\), injectivity preserves the full order \(d\) of each generator. Both gcd hypotheses descend to the divisor \(m/p_j\). Every nonidentity root of that order or a dividing order is already covered by \((**)\), and injectivity identifies each product with the product for the reduced group. Thus the absolute-value theorem itself is a valid induction statement. No induction hypothesis is used at an essential deletion.

**Identity \((‡)\) (lines 75–77).** For a fixed projected element \(x'+1\in\bar G^{(j)}\), there is exactly one lift in each \(G_i\). Summing over \(x_j\ne0\) counts that lift unless its \(j\)-coordinate equals \(1\). The excluded projections are exactly \(L_i\). For \(x'-1\), the excluded coordinate is \(-1\), giving \(-L_i\). Subtraction cancels the common projected-group indicators and gives precisely the displayed signs and normalization.

| Case | Verdict and reason |
|---|---|
| \(s=1\) | **CORRECT.** The cyclic group \(U_p\) has a unique subgroup of order \(d\). |
| \(r=0,\ s=2\) | **CORRECT.** Injectivity at both individual primes makes each \(L_i\) trivial. Thus both averages vanish and 2(c) gives \(c=0\) on units. For a nonzero nonunit difference, congruence to \(1\) at one prime forces \(g=1\), impossible for that difference. At zero, \(f(1)+f(-1)=0\). The resulting relation \(f(x+2)=-f(x)\) already gives \(f=0\) by iterating \(m\) times. The paper’s frequency-one argument also works by the squarefree basis from §3. |
| \(r=0,\ s\ge3\) | **CORRECT.** Every pair survives a deletion of a third prime. Induction gives equality on the pair, and Lemma 4 applies to the cyclic \(G_i\). |
| \(1\le r\le s-2\) | **CORRECT.** A second nonessential deletion preserves coordinate \(j\), proving equality of the two images there. The corresponding kernels have equal orders, and their projected copies \(L_i^{(j)}\) lie in the same cyclic group. Hence \((‡)\) gives \(P_jc=0\). The remaining projection equation holds on each fixed slice. Lemma 3 applies since \(K\) acts only on the essential coordinates and preserves both indicators. For \(h\in H_1\), taking \(x''=(-h)''-1\) is legitimate at every remaining prime by §0(c), so the slice conclusion gives \(f(-h)=0\). |
| \(r=s-1\) | **CORRECT.** After projection to \(M\), each factor of \(K\) belongs to both \(L_i^{(s)}\), since its \(p_s\)-coordinate is \(1\). Hence the correction terms in lines 91–92 preserve \(K\)-invariance, rationality and unit support. Lemma 3 and \((‡)\) force the integer \(f(y',x_s+1)\) to have absolute value at most \(1/(p_s-1)<1\). The values \(x_s+1\) cover every residue except \(1\), which includes the last coordinate of every \(-h\) in the argument. |
| \(r=s\) | **CORRECT.** The coordinate kernels have disjoint coordinate supports and lie in both \(H_i\). Their product preserves \(f\). Lemma 3 with \(A=B=f\) applies directly. |

For \(s\ge2\), these cover all \(0\le r\le s\). In particular, at \(s=2\) the middle range is empty and \(r=1\) is the \(s-1\) case. For \(d=1\), the gcd hypothesis forces \(m=1\), since an order-one generator is \(1\bmod m\). For \(m=1\), only order one is possible and the subgroups coincide.

### Final remarks — WRONG if the kernel claim is universal

Lines 98–99 say the Lemma 3 map “has a kernel when some \(|K_j|\le2\).” If this means a nonzero kernel for every such choice, there is a counterexample even at the listed \(M=91\). Take \(K_7=\{\pm1\}\) and \(K_{13}=U_{13}\). An invariant \(A\) on the units is then an even function \(a\) of the \(7\)-coordinate alone, extended by zero off the units, and likewise for \(B\) and \(b\). After centering in the \(13\)-coordinate, the two shifted terms have independent factors
\[
1/12-\mathbf1_{x_{13}=-1},\qquad
1/12-\mathbf1_{x_{13}=1}.
\]
Thus zero full projection forces \(a(x_7+1)\) and \(b(x_7-1)\) each to be constant on \(U_7\). Each constant is zero by evaluation at \(x_7=-1\) or \(1\), respectively. This leaves \(a\) supported on \(\{1\}\) and \(b\) on \(\{-1\}\), and evenness forces both to vanish. The map is injective. The valid weaker remark is that a nonzero kernel **can** occur, for example with one prime and trivial \(K\), where \(A=\mathbf1_{\{1\}}, B=0\) works.

The reported searches were not independently checked here. Neither the searches nor the kernel remark enters the theorem’s proof.

OVERALL: CORRECT

