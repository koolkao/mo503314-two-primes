import Mathlib
import Fibre
import Lemma4

/-!
# MO 503314: the induction (squarefree moduli) and the reduction to squarefree moduli
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-! ## CRT counting in a fibre -/

lemma crt_exists {p : ℕ} (hsq : Squarefree N) (hp : p ∈ N.primeFactors) (a : ZMod p)
    (b : ZMod (N / p)) : ∃ y : ZMod N, (ZMod.cast y : ZMod p) = a ∧ (ZMod.cast y : ZMod (N / p)) = b := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hcop : Nat.Coprime p (N / p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro h
    have : p * p ∣ N := by
      have := Nat.mul_dvd_mul_left p h; rwa [Nat.mul_div_cancel' hpN] at this
    exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
  have hN : p * (N / p) = N := Nat.mul_div_cancel' hpN
  set E : ZMod N ≃+* ZMod p × ZMod (N / p) :=
    (ZMod.ringEquivCongr hN).symm.trans (ZMod.chineseRemainder hcop) with hE
  have h1 : (RingHom.fst _ _).comp (E : ZMod N →+* ZMod p × ZMod (N / p)) =
      ZMod.castHom hpN (ZMod p) := Subsingleton.elim _ _
  have h2 : (RingHom.snd _ _).comp (E : ZMod N →+* ZMod p × ZMod (N / p)) =
      ZMod.castHom (Nat.div_dvd_of_dvd hpN) (ZMod (N / p)) := Subsingleton.elim _ _
  refine ⟨E.symm (a, b), ?_, ?_⟩
  · have hx : (E (E.symm (a, b))).1 = ZMod.castHom hpN (ZMod p) (E.symm (a, b)) :=
      RingHom.congr_fun h1 _
    rw [RingEquiv.apply_symm_apply] at hx
    exact hx.symm
  · have hx : (E (E.symm (a, b))).2 =
        ZMod.castHom (Nat.div_dvd_of_dvd hpN) (ZMod (N / p)) (E.symm (a, b)) :=
      RingHom.congr_fun h2 _
    rw [RingEquiv.apply_symm_apply] at hx
    exact hx.symm

lemma sum_uind_fib {p : ℕ} (hsq : Squarefree N) (hp : p ∈ N.primeFactors) {xb : ZMod (N / p)}
    (hxb : IsUnit xb) : ∑ y ∈ fib p xb, uind y = ((p - 1 : ℕ) : ℂ) := by
  classical
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqsq : ¬ p * p ∣ N := fun h ↦ hpp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p h))
  haveI : Fact p.Prime := ⟨hpp⟩
  simp only [uind]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hset : (fib p xb).filter IsUnit =
      (fib p xb).filter (fun y ↦ (ZMod.cast y : ZMod p) ≠ 0) := by
    refine Finset.filter_congr fun y hy ↦ ?_
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [isUnit_iff_split hp, hy]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxb, h⟩⟩
  rw [hset]
  have hinj : Set.InjOn (fun y : ZMod N ↦ (ZMod.cast y : ZMod p))
      ↑((fib p xb).filter (fun y ↦ (ZMod.cast y : ZMod p) ≠ 0)) := by
    intro y hy y' hy' h
    have hy1 := Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    have hy2 := Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).1
    exact eq_of_cast_eq hpp hpN hqsq h (by rw [hy1.2, hy2.2])
  rw [← Finset.card_image_of_injOn hinj]
  have himg : ((fib p xb).filter (fun y ↦ (ZMod.cast y : ZMod p) ≠ 0)).image
      (fun y : ZMod N ↦ (ZMod.cast y : ZMod p)) = Finset.univ.erase 0 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, fib, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
    · intro ha
      obtain ⟨y, hy1, hy2⟩ := crt_exists hsq hp a xb
      exact ⟨y, ⟨hy2, by rw [hy1]; exact ha⟩, hy1⟩
  rw [himg, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Fibre sum of `uind · (A(·+1) + A(1-·))`. -/
lemma fibre_sym {p : ℕ} (A : ZMod N → ℂ) (xb : ZMod (N / p)) (hp : p ∣ N) :
    ∑ y ∈ fib p xb, uind y * (A (y + 1) + A (1 - y)) =
      ∑ y ∈ fib p xb, uind y * A (y + 1) + ∑ y ∈ fib p (-xb), uind y * A (y + 1) := by
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hp
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun y ↦ -y) (fun y ↦ -y) ?_ ?_ (fun y _ ↦ neg_neg y)
    (fun y _ ↦ neg_neg y) ?_
  · intro y hy
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [ZMod.cast_neg hdN, hy]
  · intro y hy
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [ZMod.cast_neg hdN, hy, neg_neg]
  · intro y _
    simp only [uind, IsUnit.neg_iff]
    congr 2; ring


/-! ## Natural-number versions, integrality, conclusion -/

noncomputable def indN (d : ℕ) (ρ x : ZMod N) : ℕ :=
  ∑ u ∈ range d, ((if ρ ^ u = x then 1 else 0) + (if -ρ ^ u = x then 1 else 0))

lemma ind_eq_indN (d : ℕ) (ρ x : ZMod N) : ind d ρ x = (indN d ρ x : ℂ) := by
  simp only [ind, indN]; push_cast; rfl

lemma ind_eq_zero_of_not_unit {ρ : ZMod N} (hρ : IsUnit ρ) (d : ℕ) {x : ZMod N}
    (hx : ¬ IsUnit x) : ind d ρ x = 0 := by
  simp only [ind]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [if_neg (fun h ↦ hx (by rw [← h]; exact hρ.pow u)),
    if_neg (fun h ↦ hx (by rw [← h]; exact (hρ.pow u).neg)), add_zero]

lemma ff_eq_zero_of_not_unit {ρ₁ ρ₂ : ZMod N} (h₁ : IsUnit ρ₁) (h₂ : IsUnit ρ₂) (d : ℕ)
    {x : ZMod N} (hx : ¬ IsUnit x) : ff d ρ₁ ρ₂ x = 0 := by
  rw [ff, ind_eq_zero_of_not_unit h₁ d hx, ind_eq_zero_of_not_unit h₂ d hx, sub_zero]

/-- From `ff(-ρ₂) = 0` to the conclusion. -/
theorem conclude {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : Odd d) (hd1 : 1 < d) (ho₁ : orderOf ρ₁ = d)
    (ho₂ : orderOf ρ₂ = d) (hN : 2 < N) (h : ff d ρ₁ ρ₂ (-ρ₂) = 0) : ∃ c : ℕ, ρ₁ ^ c = ρ₂ := by
  rw [ff, sub_eq_zero, ind_eq_indN, ind_eq_indN] at h
  have h1 : indN d ρ₁ (-ρ₂) = indN d ρ₂ (-ρ₂) := by exact_mod_cast h
  have h2 : 1 ≤ indN d ρ₂ (-ρ₂) := by
    unfold indN
    refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦ (if ρ₂ ^ u = -ρ₂ then 1 else 0) +
      (if -ρ₂ ^ u = -ρ₂ then 1 else 0)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 hd1))
    simp
  rw [← h1] at h2
  have h3 : indN d ρ₁ (-ρ₂) ≠ 0 := by omega
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  by_cases ha : -ρ₁ ^ u = -ρ₂
  · exact ⟨u, neg_inj.1 ha⟩
  · by_cases hb : ρ₁ ^ u = -ρ₂
    · exfalso
      have hρ1d : ρ₁ ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
      have hneg : ρ₂ ^ d = -1 := by
        rw [show ρ₂ = -ρ₁ ^ u by rw [hb, neg_neg], hd.neg_pow, ← pow_mul, mul_comm, pow_mul,
          hρ1d, one_pow]
      have h4 : ρ₂ ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
      haveI : Fact (2 < N) := ⟨hN⟩
      exact ZMod.neg_one_ne_one (hneg.symm.trans h4)
    · simp [ha, hb] at hne


/-! ## Lemma 3 with character input -/

lemma dvd_div_of_ne {a j : ℕ} (ha : a ∈ N.primeFactors) (hj : j ∈ N.primeFactors) (h : a ≠ j) :
    a ∣ N / j := by
  have hcop : Nat.Coprime a j :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha) (Nat.prime_of_mem_primeFactors hj)).2 h
  have hjN := Nat.dvd_of_mem_primeFactors hj
  have haN := Nat.dvd_of_mem_primeFactors ha
  exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hjN]; exact haN)

lemma cast_goodMult {p q : ℕ} {t : ZMod N} (ht : GoodMult p t) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hqp : q ≠ p) : (ZMod.cast t : ZMod q) = 1 := by
  obtain ⟨a, ha⟩ := ht.cong
  have hqN := Nat.dvd_of_mem_primeFactors hq
  rw [ha, ZMod.cast_add hqN, ZMod.cast_one hqN, ZMod.cast_mul hqN, nn, ZMod.cast_natCast hqN,
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_div_of_ne hq hp hqp), zero_mul, add_zero]

lemma cast_add_nn {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hqp : q ≠ p)
    (x y : ZMod N) : (ZMod.cast (x + nn N p * y) : ZMod q) = ZMod.cast x := by
  have hqN := Nat.dvd_of_mem_primeFactors hq
  rw [ZMod.cast_add hqN, ZMod.cast_mul hqN, nn, ZMod.cast_natCast hqN,
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_div_of_ne hq hp hqp), zero_mul, add_zero]

/-- **Lemma 3, full form.** -/
theorem lemma3full (hsq : Squarefree N) (T R : Finset ℕ) (hTR : T ∪ R = N.primeFactors)
    (hdisj : Disjoint T R) (hne : T.Nonempty) (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p))
    (A : ZMod N → ℂ) (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hAs : ∀ x, ¬ Cop T x → A x = 0)
    (horth : ∀ χ : DirichletCharacter ℂ N, (∀ p ∈ T, p ∣ χ.conductor) →
      ∑ x, (A (x + 1) + A (1 - x)) * χ x = 0) :
    ∀ y, (∀ q ∈ R, (ZMod.cast (y - 1) : ZMod q) ≠ 0) → A y = 0 := by
  classical
  have hT : T ⊆ N.primeFactors := hTR ▸ Finset.subset_union_left
  have hR : R ⊆ N.primeFactors := hTR ▸ Finset.subset_union_right
  have hTRne : ∀ p ∈ T, ∀ q ∈ R, q ≠ p := fun p hp q hq h ↦
    Finset.disjoint_left.1 hdisj hp (h ▸ hq)
  obtain ⟨F, hFp, hFu⟩ := char_decomp T hT (fun x ↦ A (x + 1) + A (1 - x)) horth
  set Ind : ZMod N → ℂ := fun y ↦ if ∀ q ∈ R, (ZMod.cast y : ZMod q) ≠ 0 then 1 else 0 with hInd
  have hIndc : ∀ y y', (∀ q ∈ R, (ZMod.cast y : ZMod q) = ZMod.cast y') → Ind y = Ind y' := by
    intro y y' h
    simp only [hInd]
    congr 1
    exact propext ⟨fun h1 q hq ↦ h q hq ▸ h1 q hq, fun h1 q hq ↦ (h q hq).symm ▸ h1 q hq⟩
  have hIndneg : ∀ y, Ind (-y) = Ind y := by
    intro y
    simp only [hInd]
    congr 1
    refine propext ⟨fun h1 q hq ↦ ?_, fun h1 q hq ↦ ?_⟩
    · have := h1 q hq
      rwa [ZMod.cast_neg (Nat.dvd_of_mem_primeFactors (hR hq)), neg_ne_zero] at this
    · rw [ZMod.cast_neg (Nat.dvd_of_mem_primeFactors (hR hq)), neg_ne_zero]; exact h1 q hq
  set A' : ZMod N → ℂ := fun y ↦ A y * Ind (y - 1) with hA'
  set B' : ZMod N → ℂ := fun y ↦ A' (-y) with hB'
  set F' : ℕ → ZMod N → ℂ := fun p x ↦ F p x * Ind x with hF'
  have hinvA : ∀ p ∈ T, ∀ x, A' (t p * x) = A' x := by
    intro p hp x
    simp only [hA']
    rw [hA p hp x]
    congr 1
    apply hIndc
    intro q hq
    have hqN := Nat.dvd_of_mem_primeFactors (hR hq)
    rw [ZMod.cast_sub hqN, ZMod.cast_sub hqN, ZMod.cast_mul hqN,
      cast_goodMult (ht p hp) (hT hp) (hR hq) (hTRne p hp q hq), one_mul]
  have hL := lemma3 hsq T hT hne t ht A' B' hinvA
    (fun p hp x ↦ by simp only [hB']; rw [← mul_neg, hinvA p hp])
    (fun x hx ↦ by simp only [hA']; rw [hAs x hx, zero_mul])
    (fun x hx ↦ by
      simp only [hB', hA']
      rw [hAs (-x) (fun h ↦ hx (by
        have := cop_neg hT h; rwa [neg_neg] at this)), zero_mul])
    F'
    (fun p hp x ↦ by
      simp only [hF']
      rw [hFp p hp x]
      congr 1
      apply hIndc
      intro q hq
      have := cast_add_nn (hT hp) (hR hq) (hTRne p hp q hq) x 1
      rwa [mul_one] at this)
    (fun x hx ↦ by
      simp only [hA', hB', hF']
      rw [show x + 1 - 1 = x by ring, show -(x - 1) - 1 = -x by ring, hIndneg,
        show -(x - 1) = 1 - x by ring, ← Finset.sum_mul, ← add_mul]
      by_cases hx' : ∀ q ∈ R, (ZMod.cast x : ZMod q) ≠ 0
      · congr 1
        apply hFu
        apply isUnit_of_cast_ne_zero
        intro q hq
        rw [← hTR, Finset.mem_union] at hq
        rcases hq with hq | hq
        · exact hx q hq
        · exact hx' q hq
      · simp only [hInd, if_neg hx', mul_zero])
  intro y hy
  have h1 := congrFun hL.1 y
  simp only [hA', hInd, if_pos hy, mul_one, Pi.zero_apply] at h1
  exact h1


/-! ## Helpers for the case analysis -/

lemma coprime_of_orderOf_pow {M : Type*} [Monoid M] {x : M} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf x = d) (ho₂ : orderOf (x ^ c) = d) : Nat.Coprime c d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [pow_zero, orderOf_one] at ho₂
    rw [← ho₂]; exact Nat.coprime_one_right 0
  have h := orderOf_pow' x hc0.ne'
  rw [ho₁, ho₂] at h
  have hpos : 0 < Nat.gcd d c := Nat.gcd_pos_of_pos_left c hd
  have : Nat.gcd d c = 1 := by
    by_contra hne
    have h2 : d / Nat.gcd d c < d := Nat.div_lt_self hd (by omega)
    omega
  rw [Nat.Coprime, Nat.gcd_comm]; exact this

lemma orderOf_pow_of_coprime' {M : Type*} [Monoid M] {x : M} {d c : ℕ} (hx : x ^ d = 1)
    (hc : Nat.Coprime c d) : orderOf (x ^ c) = orderOf x := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rw [Nat.coprime_zero_left] at hc
    subst hc
    rw [pow_one] at hx
    rw [hx, pow_zero]
  rw [orderOf_pow' x hc0.ne']
  have h1 : Nat.gcd (orderOf x) c ∣ Nat.gcd d c :=
    Nat.gcd_dvd_gcd_of_dvd_left c (orderOf_dvd_of_pow_eq_one hx)
  rw [Nat.gcd_comm d c, hc] at h1
  rw [Nat.dvd_one.1 h1, Nat.div_one]

lemma pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {d : ℕ} (hx : x ^ d = 1) (n : ℕ) :
    x ^ (n % d) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, hx, one_pow, mul_one]

lemma prime_gt_two {q : ℕ} (hodd : Odd N) (hq : q ∈ N.primeFactors) : 2 < q := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have h2 : q ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hqN)
  have := hqp.two_le
  omega

lemma pf_dvd_of_all {c : ℕ} (hsq : Squarefree N) (hc : c ∣ N)
    (h : ∀ q ∈ N.primeFactors, q ∣ c) : c = N := by
  apply Nat.dvd_antisymm hc
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact Finset.prod_primes_dvd _ (fun a ha ↦ (Nat.prime_of_mem_primeFactors ha).prime) h

lemma exists_not_dvd_conductor (hsq : Squarefree N) (χ : DirichletCharacter ℂ N)
    (hχ : ¬ χ.IsPrimitive) : ∃ q ∈ N.primeFactors, ¬ q ∣ χ.conductor := by
  by_contra h
  push_neg at h
  exact hχ (pf_dvd_of_all hsq χ.conductor_dvd_level h)

lemma sum_eq_sum_uind (c : ZMod N → ℂ) (χ : DirichletCharacter ℂ N) :
    ∑ x, c x * χ x = ∑ x, uind x * c x * χ x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsUnit x
  · simp [uind, hx]
  · simp [uind, hx, MulChar.map_nonunit _ hx]

/-- The fibre sum of `uind · ff(· + 1)` when the level-`N/p` counts agree. -/
lemma fibre_ff {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d) {ρ₁ ρ₂ : ZMod N} (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (hind : ∀ z, ind d (ZMod.cast ρ₂ : ZMod (N / p)) z = ind d (ZMod.cast ρ₁ : ZMod (N / p)) z)
    {xb : ZMod (N / p)} (hxb : IsUnit xb) :
    ∑ y ∈ fib p xb, uind y * ff d ρ₁ ρ₂ (y + 1) = Lc p d ρ₂ (xb + 1) - Lc p d ρ₁ (xb + 1) := by
  simp only [ff, mul_sub, Finset.sum_sub_distrib]
  rw [fibre_ind hp hp2 hd hρ₁ hxb, fibre_ind hp hp2 hd hρ₂ hxb, hind]
  ring

lemma cc_eq (d : ℕ) (ρ₁ ρ₂ x : ZMod N) :
    cc d ρ₁ ρ₂ x = ff d ρ₁ ρ₂ (x + 1) + ff d ρ₁ ρ₂ (1 - x) := by
  rw [cc, ← ff_neg d ρ₁ ρ₂ (x - 1), neg_sub]

/-- Orthogonality of `cc` to characters factoring through `N/p`, when the counts agree. -/
lemma orth_cc_fibre {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d) {ρ₁ ρ₂ : ZMod N} (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (hind : ∀ z, ind d (ZMod.cast ρ₂ : ZMod (N / p)) z = ind d (ZMod.cast ρ₁ : ZMod (N / p)) z)
    (hLc : ∀ z, Lc p d ρ₂ z = Lc p d ρ₁ z)
    (χ : DirichletCharacter ℂ N) (hχ : χ.conductor ∣ N / p) :
    ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 := by
  rw [sum_eq_sum_uind]
  have := orth_of_fibre hp (fun y ↦ uind y * cc d ρ₁ ρ₂ y)
    (fun y hy ↦ by simp [uind, hy]) ?_ χ hχ
  · simpa using this
  intro xb hxb
  simp only [cc_eq]
  rw [fibre_sym _ xb (Nat.dvd_of_mem_primeFactors hp), fibre_ff hp hp2 hd hρ₁ hρ₂ hind hxb,
    fibre_ff hp hp2 hd hρ₁ hρ₂ hind hxb.neg, hLc, hLc]
  ring


/-! ## Case: `T ≠ ∅`, every `q ∈ R` has the fibre identity -/

lemma neg_sub_one_cast_ne_zero (hodd : Odd N) {ρ : ZMod N} {d : ℕ} (hd : Odd d) (hρ : ρ ^ d = 1)
    {q : ℕ} (hq : q ∈ N.primeFactors) : (ZMod.cast (-ρ - 1) : ZMod q) ≠ 0 := by
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have hq2 := prime_gt_two hodd hq
  have hρq : (ZMod.cast ρ : ZMod q) ^ d = 1 := by
    rw [← ZMod.cast_pow hqN, hρ, ZMod.cast_one hqN]
  rw [ZMod.cast_sub hqN, ZMod.cast_neg hqN, ZMod.cast_one hqN]
  intro h
  apply pow_ne_neg_one' hd hρq hq2 1
  rw [pow_one]
  linear_combination -h

theorem caseA (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂) (hρ₂ : ρ₂ ^ d = 1)
    (h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (T R : Finset ℕ) (hTR : T ∪ R = N.primeFactors) (hdisj : Disjoint T R) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p))
    (hinv₁ : ∀ p ∈ T, ∀ x, ind d ρ₁ (t p * x) = ind d ρ₁ x)
    (hinv₂ : ∀ p ∈ T, ∀ x, ind d ρ₂ (t p * x) = ind d ρ₂ x)
    (horthR : ∀ q ∈ R, ∀ χ : DirichletCharacter ℂ N, χ.conductor ∣ N / q →
      ∑ x, cc d ρ₁ ρ₂ x * χ x = 0) :
    ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
  have hT : T ⊆ N.primeFactors := hTR ▸ Finset.subset_union_left
  refine lemma3full hsq T R hTR hdisj hne t ht (ff d ρ₁ ρ₂) ?_ ?_ ?_ (-ρ₂) ?_
  · intro p hp x; simp only [ff, hinv₁ p hp, hinv₂ p hp]
  · intro x hx
    apply ff_eq_zero_of_not_unit hu₁ hu₂
    intro hu; exact hx (fun q hq ↦ cast_ne_zero_of_isUnit (hT hq) hu)
  · intro χ hχ
    simp only [← cc_eq]
    by_cases hprim : χ.IsPrimitive
    · exact h2c χ hprim
    · obtain ⟨q, hq, hqc⟩ := exists_not_dvd_conductor hsq χ hprim
      have hqR : q ∈ R := by
        rw [← hTR, Finset.mem_union] at hq
        rcases hq with hq | hq
        · exact absurd (hχ q hq) hqc
        · exact hq
      exact horthR q hqR χ (conductor_dvd_div hq hqc)
  · intro q hq
    exact neg_sub_one_cast_ne_zero hodd hd hρ₂ (hTR ▸ Finset.mem_union_right T hq)


/-! ## Case: `R = {p}` (the correction term) -/

noncomputable def LcN (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : ℕ :=
  ∑ u ∈ range d, if (ZMod.cast ρ : ZMod (N / p)) ^ u = zb ∧ (ZMod.cast ρ : ZMod p) ^ u = 1
    then 1 else 0

lemma Lc_eq_LcN (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : Lc p d ρ zb = (LcN p d ρ zb : ℂ) := by
  simp only [Lc, LcN]; push_cast; rfl

lemma LcN_le_one {p d : ℕ} {ρ : ZMod N} (hσ : orderOf (ZMod.cast ρ : ZMod (N / p)) = d)
    (zb : ZMod (N / p)) : LcN p d ρ zb ≤ 1 := by
  classical
  unfold LcN
  rw [Finset.sum_boole]
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  apply pow_injOn_Iio_orderOf (x := (ZMod.cast ρ : ZMod (N / p)))
  · rw [hσ]; exact ha.1
  · rw [hσ]; exact hb.1
  · simp only; rw [ha.2.1, hb.2.1]

lemma isUnit_cast_of_isUnit {n : ℕ} (hn : n ∣ N) {ρ : ZMod N} (hu : IsUnit ρ) :
    IsUnit (ZMod.cast ρ : ZMod n) := by
  have := hu.map (ZMod.castHom hn (ZMod n))
  simpa using this

lemma Lc_eq_zero_of_not_unit {p d : ℕ} (hpN : p ∣ N) {ρ : ZMod N} (hu : IsUnit ρ)
    {zb : ZMod (N / p)} (hz : ¬ IsUnit zb) : Lc p d ρ zb = 0 := by
  simp only [Lc]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  apply hz
  rw [← h]
  exact (isUnit_cast_of_isUnit (Nat.div_dvd_of_dvd hpN) hu).pow u

lemma Lc_mul_pow {p : ℕ} (hp : p ∈ N.primeFactors) {ρ : ZMod N} {d : ℕ} (hd : 0 < d)
    (hσ : orderOf (ZMod.cast ρ : ZMod (N / p)) = d) (hρ : ρ ^ d = 1) {j : ℕ}
    (hj : (ZMod.cast ρ : ZMod p) ^ j = 1) (z : ZMod (N / p)) :
    Lc p d ρ ((ZMod.cast ρ : ZMod (N / p)) ^ j * z) = Lc p d ρ z := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  simp only [Lc]
  set σ : ZMod (N / p) := ZMod.cast ρ with hσdef
  set τ : ZMod p := ZMod.cast ρ with hτdef
  have hτ : τ ^ d = 1 := by rw [hτdef, ← ZMod.cast_pow hpN, hρ, ZMod.cast_one hpN]
  have hσu : IsUnit σ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, by rw [← hσ, pow_orderOf_eq_one]⟩).isUnit
  conv_lhs => rw [← sum_range_add_mod (d := d) j]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pow_mod_ord hσ, pow_mod_of_pow_eq_one hτ, pow_add, pow_add, hj, mul_one]
  have h1 : (σ ^ u * σ ^ j = σ ^ j * z) ↔ (σ ^ u = z) := by
    rw [mul_comm (σ ^ u)]; exact (hσu.pow j).mul_right_inj
  simp only [h1]


theorem caseB (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂) (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (T : Finset ℕ) {p : ℕ} (hTR : T ∪ {p} = N.primeFactors) (hdisj : Disjoint T {p})
    (hne : T.Nonempty) (t : ℕ → ZMod N) (ht : ∀ q ∈ T, GoodMult q (t q))
    (hinv₁ : ∀ q ∈ T, ∀ x, ind d ρ₁ (t q * x) = ind d ρ₁ x)
    (hinv₂ : ∀ q ∈ T, ∀ x, ind d ρ₂ (t q * x) = ind d ρ₂ x)
    (htpow : ∀ q ∈ T, ∃ j₁ j₂ : ℕ, t q = ρ₁ ^ j₁ ∧ t q = ρ₂ ^ j₂)
    [NeZero (N / p)]
    (hσ₁ : orderOf (ZMod.cast ρ₁ : ZMod (N / p)) = d) (hσ₂ : orderOf (ZMod.cast ρ₂ : ZMod (N / p)) = d)
    (hind : ∀ z, ind d (ZMod.cast ρ₂ : ZMod (N / p)) z = ind d (ZMod.cast ρ₁ : ZMod (N / p)) z) :
    ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
  classical
  have hp : p ∈ N.primeFactors := hTR ▸ Finset.mem_union_right T (Finset.mem_singleton_self p)
  have hT : T ⊆ N.primeFactors := hTR ▸ Finset.subset_union_left
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hp2 := prime_gt_two hodd hp
  have hqp : ∀ q ∈ T, q ≠ p := fun q hq h ↦
    Finset.disjoint_left.1 hdisj hq (by rw [h]; exact Finset.mem_singleton_self p)
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : p ≠ 1)
  set Λ : ZMod (N / p) → ℂ := fun z ↦ Lc p d ρ₂ z - Lc p d ρ₁ z with hΛ
  set lam : ZMod N → ℂ := fun y ↦ Λ (ZMod.cast y : ZMod (N / p)) / ((p : ℂ) - 1) with hlam
  set A : ZMod N → ℂ := fun y ↦ ff d ρ₁ ρ₂ y - lam y with hA
  have hlamper : ∀ (k y : ZMod N),
      (ZMod.cast (k + nn N p * y) : ZMod (N / p)) = ZMod.cast k := by
    intro k y
    rw [ZMod.cast_add hdN, ZMod.cast_mul hdN, nn, ZMod.cast_natCast hdN, ZMod.natCast_self,
      zero_mul, add_zero]
  have key := lemma3full hsq T {p} hTR hdisj hne t ht A ?_ ?_ ?_ (-ρ₂) ?_
  · -- integrality
    simp only [hA, hlam, hΛ, sub_eq_zero] at key
    rw [ff, ind_eq_indN, ind_eq_indN, Lc_eq_LcN, Lc_eq_LcN, eq_div_iff hp1] at key
    have hl₁ := LcN_le_one hσ₁ (ZMod.cast (-ρ₂) : ZMod (N / p))
    have hl₂ := LcN_le_one hσ₂ (ZMod.cast (-ρ₂) : ZMod (N / p))
    have hz : ((indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂)) * ((p : ℤ) - 1)
        = (LcN p d ρ₂ (ZMod.cast (-ρ₂)) : ℤ) - LcN p d ρ₁ (ZMod.cast (-ρ₂)) := by
      exact_mod_cast key
    have hz2 : (indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂) = 0 := by
      have hp3 : (2 : ℤ) ≤ (p : ℤ) - 1 := by omega
      rcases lt_trichotomy ((indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂)) 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [ff, ind_eq_indN, ind_eq_indN, sub_eq_zero]
    exact_mod_cast (sub_eq_zero.1 hz2)
  · -- invariance
    intro q hq x
    simp only [hA, hlam, hΛ, ff, hinv₁ q hq, hinv₂ q hq]
    obtain ⟨j₁, j₂, h₁, h₂⟩ := htpow q hq
    have hcp : (ZMod.cast (t q) : ZMod p) = 1 :=
      cast_goodMult (ht q hq) (hT hq) hp (hqp q hq).symm
    have e₁ : (ZMod.cast ρ₁ : ZMod p) ^ j₁ = 1 := by
      rw [← ZMod.cast_pow hpN, ← h₁, hcp]
    have e₂ : (ZMod.cast ρ₂ : ZMod p) ^ j₂ = 1 := by
      rw [← ZMod.cast_pow hpN, ← h₂, hcp]
    have c₁ : (ZMod.cast (t q * x) : ZMod (N / p)) = (ZMod.cast ρ₁ : ZMod (N / p)) ^ j₁ * ZMod.cast x := by
      rw [ZMod.cast_mul hdN, h₁, ZMod.cast_pow hdN]
    have c₂ : (ZMod.cast (t q * x) : ZMod (N / p)) = (ZMod.cast ρ₂ : ZMod (N / p)) ^ j₂ * ZMod.cast x := by
      rw [ZMod.cast_mul hdN, h₂, ZMod.cast_pow hdN]
    have hL₁ : Lc p d ρ₁ (ZMod.cast (t q * x)) = Lc p d ρ₁ (ZMod.cast x) := by
      rw [c₁, Lc_mul_pow hp hd.pos hσ₁ hρ₁ e₁]
    have hL₂ : Lc p d ρ₂ (ZMod.cast (t q * x)) = Lc p d ρ₂ (ZMod.cast x) := by
      rw [c₂, Lc_mul_pow hp hd.pos hσ₂ hρ₂ e₂]
    rw [hL₁, hL₂]
  · -- support
    intro x hx
    have hxu : ¬ IsUnit x := fun hu ↦ hx (fun q hq ↦ cast_ne_zero_of_isUnit (hT hq) hu)
    simp only [hA, hlam, hΛ, ff_eq_zero_of_not_unit hu₁ hu₂ d hxu, zero_sub, neg_eq_zero,
      div_eq_zero_iff, hp1, or_false]
    have hzb : ¬ IsUnit (ZMod.cast x : ZMod (N / p)) := by
      intro hzu
      apply hx
      intro q hq
      have hqn : q ∣ N / p := dvd_div_of_ne (hT hq) hp (hqp q hq)
      have hq' : q ∈ (N / p).primeFactors := Nat.mem_primeFactors.2
        ⟨Nat.prime_of_mem_primeFactors (hT hq), hqn, NeZero.ne _⟩
      have := cast_ne_zero_of_isUnit hq' hzu
      rwa [cast_cast_eq hqn hdN] at this
    rw [Lc_eq_zero_of_not_unit hpN hu₂ hzb, Lc_eq_zero_of_not_unit hpN hu₁ hzb, sub_zero]
  · -- orthogonality
    intro χ hχ
    by_cases hpc : p ∣ χ.conductor
    · have hprim : χ.IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def]
        apply pf_dvd_of_all hsq χ.conductor_dvd_level
        intro q hq
        rw [← hTR, Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hχ q hq
        · exact hpc
      have hsplit : ∀ x, (A (x + 1) + A (1 - x)) * χ x =
          cc d ρ₁ ρ₂ x * χ x - (lam (x + 1) + lam (1 - x)) * χ x := by
        intro x; simp only [hA, cc_eq]; ring
      simp only [hsplit, Finset.sum_sub_distrib, h2c χ hprim, zero_sub, neg_eq_zero]
      refine orth_of_periodic hsq hp (fun x ↦ lam (x + 1) + lam (1 - x)) ?_ χ hpc
      intro k y
      simp only [hlam]
      rw [show k + nn N p * y + 1 = (k + 1) + nn N p * y by ring,
        show 1 - (k + nn N p * y) = (1 - k) + nn N p * (-y) by ring, hlamper, hlamper]
    · have hcd := conductor_dvd_div hp hpc
      rw [sum_eq_sum_uind]
      have := orth_of_fibre hp (fun y ↦ uind y * (A (y + 1) + A (1 - y)))
        (fun y hy ↦ by simp [uind, hy]) ?_ χ hcd
      · simpa using this
      intro xb hxb
      have hFS : ∀ zb : ZMod (N / p), IsUnit zb → ∑ y ∈ fib p zb, uind y * A (y + 1) = 0 := by
        intro zb hzb
        simp only [hA, mul_sub, Finset.sum_sub_distrib]
        rw [fibre_ff hp hp2 hd hρ₁ hρ₂ hind hzb]
        have hl : ∀ y ∈ fib p zb, uind y * lam (y + 1) = uind y * (Λ (zb + 1) / ((p : ℂ) - 1)) := by
          intro y hy
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [hlam]
          rw [ZMod.cast_add hdN, ZMod.cast_one hdN, hy]
        rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, sum_uind_fib hsq hp hzb]
        simp only [hΛ]
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        field_simp
        ring
      rw [fibre_sym _ xb hpN, hFS xb hxb, hFS (-xb) hxb.neg, add_zero]
  · intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact neg_sub_one_cast_ne_zero hodd hd hρ₂ hp


/-! ## Case: two primes, `T = ∅` -/

lemma e_add_e_neg_ne_zero (hodd : Odd N) (k : ZMod N) : e k + e (-k) ≠ 0 := by
  intro h
  have h1 : e k * e k = -1 := by
    have : e k * (e k + e (-k)) = 0 := by rw [h, mul_zero]
    rw [mul_add, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one] at this
    rw [← AddChar.map_add_eq_mul]; linear_combination this
  have h2 : e (4 * k) = 1 := by
    rw [show 4 * k = (k + k) + (k + k) by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h1]
    norm_num
  rw [e_eq_one_iff] at h2
  have h4 : IsUnit (4 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 4 N).2 ((Nat.coprime_two_left.2 hodd).pow_left 2)
    simpa using this
  have hk : k = 0 := (h4.mul_right_eq_zero).1 h2
  rw [hk, neg_zero, AddChar.map_zero_eq_one] at h
  norm_num at h

/-- If `ρ` has order `d` modulo `q` and `q ∣ x`, then `ind d ρ (x + 1)` only sees `x = 0`. -/
lemma ind_add_one_of_dvd {ρ : ZMod N} {d : ℕ} (hd : Odd d) {q : ℕ} (hq : q ∈ N.primeFactors)
    (hq2 : 2 < q) (hoq : orderOf (ZMod.cast ρ : ZMod q) = d) {x : ZMod N}
    (hx : (ZMod.cast x : ZMod q) = 0) :
    ind d ρ (x + 1) = ∑ u ∈ range d, if u = 0 ∧ x = 0 then 1 else 0 := by
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have hρq : (ZMod.cast ρ : ZMod q) ^ d = 1 := by rw [← hoq, pow_orderOf_eq_one]
  simp only [ind]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  have hneg : ¬ (-ρ ^ u = x + 1) := by
    intro h
    have := congrArg (fun y : ZMod N ↦ (ZMod.cast y : ZMod q)) h
    simp only [ZMod.cast_neg hqN, ZMod.cast_pow hqN, ZMod.cast_add hqN, hx, ZMod.cast_one hqN,
      zero_add] at this
    exact pow_ne_neg_one' hd hρq hq2 u (by rw [← neg_neg ((ZMod.cast ρ : ZMod q) ^ u), this])
  rw [if_neg hneg, add_zero]
  by_cases hpos : ρ ^ u = x + 1
  · have := congrArg (fun y : ZMod N ↦ (ZMod.cast y : ZMod q)) hpos
    simp only [ZMod.cast_pow hqN, ZMod.cast_add hqN, hx, ZMod.cast_one hqN, zero_add] at this
    have hdu : d ∣ u := hoq ▸ orderOf_dvd_of_pow_eq_one this
    have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt hdu hu
    subst hu0
    rw [pow_zero] at hpos
    have hx0 : x = 0 := by linear_combination -hpos
    simp [hx0]
  · rw [if_neg hpos, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hpos (by simp)

theorem caseC (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂)
    (horth : ∀ χ : DirichletCharacter ℂ N, ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (hoq : ∀ q ∈ N.primeFactors, orderOf (ZMod.cast ρ₁ : ZMod q) = d ∧
      orderOf (ZMod.cast ρ₂ : ZMod q) = d) :
    ff d ρ₁ ρ₂ = 0 := by
  obtain ⟨F, -, hFu⟩ := char_decomp ∅ (Finset.empty_subset _) (cc d ρ₁ ρ₂)
    (fun χ _ ↦ horth χ)
  have hffnu : ∀ x, ¬ IsUnit x → ff d ρ₁ ρ₂ (x + 1) = 0 := by
    intro x hx
    have : ∃ q ∈ N.primeFactors, (ZMod.cast x : ZMod q) = 0 := by
      by_contra h; push_neg at h; exact hx (isUnit_of_cast_ne_zero h)
    obtain ⟨q, hq, hxq⟩ := this
    rw [ff, ind_add_one_of_dvd hd hq (prime_gt_two hodd hq) (hoq q hq).1 hxq,
      ind_add_one_of_dvd hd hq (prime_gt_two hodd hq) (hoq q hq).2 hxq, sub_self]
  have hcc : ∀ x, cc d ρ₁ ρ₂ x = 0 := by
    intro x
    by_cases hx : IsUnit x
    · rw [hFu x hx, Finset.sum_empty]
    · rw [cc_eq, hffnu x hx, show (1 : ZMod N) - x = -x + 1 by ring,
        hffnu (-x) (fun h ↦ hx (by simpa using h.neg)), add_zero]
  have hG : GoodPrimes N ∅ := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  refine eq_zero_of_dft_cop hG _ (fun x hx ↦ absurd (fun p hp ↦ absurd hp
    (Finset.notMem_empty p)) hx) fun k _ ↦ ?_
  have h1 : ∑ x, cc d ρ₁ ρ₂ x * e (k * x) = (e (-k) + e k) * fc (ff d ρ₁ ρ₂) k := by
    simp only [cc, add_mul, Finset.sum_add_distrib, fc_shift_add, fc_shift_sub]
  simp only [hcc, zero_mul, Finset.sum_const_zero] at h1
  have h2 := e_add_e_neg_ne_zero hodd k
  rw [add_comm] at h2
  have := (mul_eq_zero.1 h1.symm).resolve_left h2
  simpa [fc] using this

/-! ## The prime case -/

theorem prime_case (hp : N.Prime) {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : 0 < d) (ho₁ : orderOf ρ₁ = d)
    (hρ₂ : ρ₂ ^ d = 1) : ∃ c : ℕ, ρ₁ ^ c = ρ₂ := by
  classical
  haveI : Fact N.Prime := ⟨hp⟩
  set S := (range d).image (fun u ↦ ρ₁ ^ u) with hS
  have hsub : S ⊆ Polynomial.nthRootsFinset d (1 : ZMod N) := by
    intro y hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Polynomial.mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, ← ho₁,
      pow_orderOf_eq_one, one_pow]
  have hinj : Set.InjOn (fun u ↦ ρ₁ ^ u) ↑(range d) := by
    intro u hu v hv h
    simp only [Finset.coe_range] at hu hv
    exact pow_injOn_Iio_orderOf (by rw [ho₁]; exact hu) (by rw [ho₁]; exact hv) h
  have hcard : (Polynomial.nthRootsFinset d (1 : ZMod N)).card ≤ S.card := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
    exact card_nthRootsFinset_le d 1
  have hSeq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : ρ₂ ∈ Polynomial.nthRootsFinset d (1 : ZMod N) :=
    (Polynomial.mem_nthRootsFinset hd 1).2 hρ₂
  rw [← hSeq] at hmem
  obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hmem
  exact ⟨u, hu⟩


/-! ## The composite step -/

lemma two_le_card_pf (hsq : Squarefree N) (hN1 : N ≠ 1) (hNp : ¬ N.Prime) :
    2 ≤ N.primeFactors.card := by
  by_contra h
  push_neg at h
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rcases Nat.lt_succ_iff.1 h |>.lt_or_eq with h0 | h1
  · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    exact hN1 hprod.symm
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    rw [hp, Finset.prod_singleton] at hprod
    have : p ∈ N.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    exact hNp (hprod ▸ Nat.prime_of_mem_primeFactors this)

lemma cast_pow_down {q k : ℕ} (hqk : q ∣ N / k) (hkN : N / k ∣ N) {ρ₁ ρ₂ : ZMod N} {c : ℕ}
    (hc : (ZMod.cast ρ₁ : ZMod (N / k)) ^ c = ZMod.cast ρ₂) :
    (ZMod.cast ρ₁ : ZMod q) ^ c = ZMod.cast ρ₂ := by
  have := congrArg (fun y : ZMod (N / k) ↦ (ZMod.cast y : ZMod q)) hc
  simp only [ZMod.cast_pow hqk] at this
  rwa [cast_cast_eq hqk hkN, cast_cast_eq hqk hkN] at this

theorem step (hsq : Squarefree N) (hN2 : 2 < N) (hodd : Odd N) (hNp : ¬ N.Prime) {d : ℕ}
    (hd : Odd d) (hd1 : 1 < d) {r₁ r₂ : ℤ} (ho₁ : orderOf (r₁ : ZMod N) = d)
    (ho₂ : orderOf (r₂ : ZMod N) = d) (h : Hyp N d r₁ r₂)
    (IH : ∀ q ∈ N.primeFactors, orderOf (r₁ : ZMod (N / q)) = d → orderOf (r₂ : ZMod (N / q)) = d →
      ∃ c : ℕ, (r₁ : ZMod (N / q)) ^ c = r₂) :
    ∃ c : ℕ, (r₁ : ZMod N) ^ c = r₂ := by
  classical
  set ρ₁ : ZMod N := ((r₁ : ℤ) : ZMod N) with hρ₁def
  set ρ₂ : ZMod N := ((r₂ : ℤ) : ZMod N) with hρ₂def
  have hρ₁ : ρ₁ ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
  have hρ₂ : ρ₂ ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
  have hu₁ : IsUnit ρ₁ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hρ₁⟩).isUnit
  have hu₂ : IsUnit ρ₂ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hρ₂⟩).isUnit
  have h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 :=
    fun χ hχ ↦ lemma2c hd h hN2 ho₁ ho₂ χ hχ
  have hNeZ : ∀ q ∈ N.primeFactors, NeZero (N / q) := fun q hq ↦
    ⟨(Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
      (Nat.prime_of_mem_primeFactors hq).pos).ne'⟩
  have hcastI : ∀ q ∈ N.primeFactors, ∀ r : ℤ, (r : ZMod (N / q)) = ZMod.cast (r : ZMod N) :=
    fun q hq r ↦ (ZMod.cast_intCast (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)) r).symm
  have he : ∀ q ∈ N.primeFactors, orderOf (ZMod.cast ρ₂ : ZMod (N / q)) =
      orderOf (ZMod.cast ρ₁ : ZMod (N / q)) := fun q hq ↦
    (orderOf_cast_eq hsq hN2 hNp hodd hd h ho₁ ho₂ hq).symm
  have hdvd : ∀ q ∈ N.primeFactors, orderOf (ZMod.cast ρ₁ : ZMod (N / q)) ∣ d := by
    intro q hq
    apply orderOf_dvd_of_pow_eq_one
    have hdN := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [← ZMod.cast_pow hdN, hρ₁, ZMod.cast_one hdN]
  set T := N.primeFactors.filter (fun q ↦ orderOf (ZMod.cast ρ₁ : ZMod (N / q)) < d) with hT
  set R := N.primeFactors.filter (fun q ↦ ¬ orderOf (ZMod.cast ρ₁ : ZMod (N / q)) < d) with hR
  have hTR : T ∪ R = N.primeFactors := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint T R := Finset.disjoint_filter_filter_not _ _ _
  have hRsub : R ⊆ N.primeFactors := Finset.filter_subset _ _
  have hRord : ∀ q ∈ R, orderOf (ZMod.cast ρ₁ : ZMod (N / q)) = d ∧
      orderOf (ZMod.cast ρ₂ : ZMod (N / q)) = d := by
    intro q hq
    rw [hR, Finset.mem_filter] at hq
    have h1 : orderOf (ZMod.cast ρ₁ : ZMod (N / q)) = d :=
      le_antisymm (Nat.le_of_dvd hd.pos (hdvd q hq.1)) (not_lt.1 hq.2)
    exact ⟨h1, (he q hq.1).trans h1⟩
  have hIH : ∀ q ∈ R, ∃ c : ℕ, (ZMod.cast ρ₁ : ZMod (N / q)) ^ c = ZMod.cast ρ₂ := by
    intro q hq
    have hq' := hRsub hq
    obtain ⟨c, hc⟩ := IH q hq' (by rw [hcastI q hq']; exact (hRord q hq).1)
      (by rw [hcastI q hq']; exact (hRord q hq).2)
    exact ⟨c, by rw [← hcastI q hq', ← hcastI q hq']; exact hc⟩
  have hind : ∀ q ∈ R, ∀ z, ind d (ZMod.cast ρ₂ : ZMod (N / q)) z =
      ind d (ZMod.cast ρ₁ : ZMod (N / q)) z := by
    intro q hq z
    haveI := hNeZ q (hRsub hq)
    obtain ⟨c, hc⟩ := hIH q hq
    exact ind_eq_of_pow hd.pos (hRord q hq).1 (hRord q hq).2 hc z
  have hLc : ∀ q ∈ R, (∃ k ∈ R, k ≠ q) → ∀ z, Lc q d ρ₂ z = Lc q d ρ₁ z := by
    intro q hq ⟨k, hk, hkq⟩ z
    have hq' := hRsub hq
    have hk' := hRsub hk
    obtain ⟨c, hc⟩ := hIH k hk
    have hcop : Nat.Coprime c d := by
      apply coprime_of_orderOf_pow hd.pos (hRord k hk).1
      rw [hc]; exact (hRord k hk).2
    have hqk : q ∣ N / k := dvd_div_of_ne hq' hk' hkq.symm
    have hkN := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hk')
    have hcq : (ZMod.cast ρ₁ : ZMod q) ^ c = ZMod.cast ρ₂ := cast_pow_down hqk hkN hc
    have hqN := Nat.dvd_of_mem_primeFactors hq'
    have hρq : (ZMod.cast ρ₁ : ZMod q) ^ d = 1 := by
      rw [← ZMod.cast_pow hqN, hρ₁, ZMod.cast_one hqN]
    have hop : orderOf (ZMod.cast ρ₁ : ZMod q) = orderOf (ZMod.cast ρ₂ : ZMod q) := by
      rw [← hcq, orderOf_pow_of_coprime' hρq hcop]
    obtain ⟨c', hc'⟩ := hIH q hq
    exact Lc_eq_of_pow hq' hd.pos (hRord q hq).1 (hRord q hq).2 hc' hρ₁ hop z
  have horthR : ∀ q ∈ R, (∃ k ∈ R, k ≠ q) → ∀ χ : DirichletCharacter ℂ N,
      χ.conductor ∣ N / q → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 := by
    intro q hq hk χ hχ
    haveI := hNeZ q (hRsub hq)
    exact orth_cc_fibre (hRsub hq) (prime_gt_two hodd (hRsub hq)) hd hρ₁ hρ₂ (hind q hq)
      (hLc q hq hk) χ hχ
  have hff : ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
    by_cases hTe : T = ∅
    · have hReq : R = N.primeFactors := by rw [← hTR, hTe, Finset.empty_union]
      have hcard := two_le_card_pf hsq (by omega) hNp
      by_cases h3 : 3 ≤ N.primeFactors.card
      · -- Lemma 4
        obtain ⟨K, hK⟩ := lemma4 hsq hd.pos ho₁ (fun a ha b hb ↦ by
          have hc1 := Finset.pred_card_le_card_erase (s := N.primeFactors) (a := a)
          have hc2 := Finset.pred_card_le_card_erase (s := N.primeFactors.erase a) (a := b)
          have hpos : 0 < ((N.primeFactors.erase a).erase b).card := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
          have hjb : j ≠ b := Finset.ne_of_mem_erase hj
          have hj' := Finset.mem_of_mem_erase hj
          have hja : j ≠ a := Finset.ne_of_mem_erase hj'
          have hjpf := Finset.mem_of_mem_erase hj'
          obtain ⟨c, hc⟩ := hIH j (hReq ▸ hjpf)
          have hjN := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hjpf)
          exact ⟨c, cast_pow_down (dvd_div_of_ne ha hjpf hja.symm) hjN hc,
            cast_pow_down (dvd_div_of_ne hb hjpf hjb.symm) hjN hc⟩)
        rw [ff, ind_eq_of_pow hd.pos ho₁ ho₂ hK, sub_self]
      · -- two primes
        have h2 : N.primeFactors.card = 2 := by omega
        obtain ⟨a, b, hab, hpf⟩ := Finset.card_eq_two.1 h2
        have hother : ∀ q ∈ R, ∃ k ∈ R, k ≠ q := by
          intro q hq
          rw [hReq, hpf] at hq ⊢
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨b, by simp, hab.symm⟩
          · rw [Finset.mem_singleton] at hq; subst hq
            exact ⟨a, by simp, hab⟩
        have horth : ∀ χ : DirichletCharacter ℂ N, ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 := by
          intro χ
          by_cases hprim : χ.IsPrimitive
          · exact h2c χ hprim
          · obtain ⟨q, hq, hqc⟩ := exists_not_dvd_conductor hsq χ hprim
            rw [← hReq] at hq
            exact horthR q hq (hother q hq) χ (conductor_dvd_div (hRsub hq) hqc)
        have hNab : N = a * b := by
          rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf, Finset.prod_pair hab]
        have hoq : ∀ q ∈ N.primeFactors, orderOf (ZMod.cast ρ₁ : ZMod q) = d ∧
            orderOf (ZMod.cast ρ₂ : ZMod q) = d := by
          intro q hq
          rw [hpf] at hq
          have ha : a ∈ R := by rw [hReq, hpf]; simp
          have hb : b ∈ R := by rw [hReq, hpf]; simp
          have hapos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hNab; omega)
          have hbpos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hNab; omega)
          rcases Finset.mem_insert.1 hq with rfl | hq
          · have hNb : N / b = q := by rw [hNab, Nat.mul_div_cancel _ hbpos]
            have := hRord b hb
            rw [hNb] at this
            exact this
          · rw [Finset.mem_singleton] at hq; subst hq
            have hNa : N / a = q := by rw [hNab, Nat.mul_div_cancel_left _ hapos]
            have := hRord a ha
            rw [hNa] at this
            exact this
        rw [caseC hsq hodd hd hu₁ hu₂ horth hoq]
        rfl
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.2 hTe
      have hTsub : T ⊆ N.primeFactors := Finset.filter_subset _ _
      have hkern : ∀ q ∈ T, (∃ j, ρ₂ ^ j = ρ₁ ^ orderOf (ZMod.cast ρ₁ : ZMod (N / q))) ∧
          GoodMult q (ρ₁ ^ orderOf (ZMod.cast ρ₁ : ZMod (N / q))) := by
        intro q hq
        have hq' := hTsub hq
        rw [hT, Finset.mem_filter] at hq
        exact common_kernel_elt hsq hd ho₁ ho₂ hu₁ hq' (he q hq').symm hq.2
      set t : ℕ → ZMod N := fun q ↦ ρ₁ ^ orderOf (ZMod.cast ρ₁ : ZMod (N / q)) with htdef
      have ht : ∀ q ∈ T, GoodMult q (t q) := fun q hq ↦ (hkern q hq).2
      have hinv₁ : ∀ q ∈ T, ∀ x, ind d ρ₁ (t q * x) = ind d ρ₁ x :=
        fun q _ x ↦ ind_mul_pow ho₁ hu₁ _ x
      have hinv₂ : ∀ q ∈ T, ∀ x, ind d ρ₂ (t q * x) = ind d ρ₂ x := by
        intro q hq x
        obtain ⟨j, hj⟩ := (hkern q hq).1
        simp only [htdef]
        rw [← hj]; exact ind_mul_pow ho₂ hu₂ j x
      by_cases hR2 : ∀ q ∈ R, ∃ k ∈ R, k ≠ q
      · exact caseA hsq hodd hd hu₁ hu₂ hρ₂ h2c T R hTR hdisj ⟨q₀, hq₀⟩ t ht hinv₁ hinv₂
          (fun q hq ↦ horthR q hq (hR2 q hq))
      · push_neg at hR2
        obtain ⟨p, hp, hpk⟩ := hR2
        have hReq : R = {p} := by
          ext k; rw [Finset.mem_singleton]
          exact ⟨fun hk ↦ by_contra fun h ↦ absurd (hpk k hk) h, fun h ↦ h ▸ hp⟩
        rw [hReq] at hTR hdisj
        haveI := hNeZ p (hRsub hp)
        refine caseB hsq hodd hd hu₁ hu₂ hρ₁ hρ₂ h2c T hTR hdisj ⟨q₀, hq₀⟩ t ht hinv₁ hinv₂
          ?_ (hRord p hp).1 (hRord p hp).2 (hind p hp)
        intro q hq
        obtain ⟨j, hj⟩ := (hkern q hq).1
        exact ⟨_, j, rfl, hj.symm⟩
  exact conclude hd hd1 ho₁ ho₂ hN2 hff


end MO503314

/-! ## The induction on squarefree moduli -/

namespace MO503314

lemma zmod_two_unit {x : ZMod 2} (hx : IsUnit x) : x = 1 := by
  have h0 : x ≠ 0 := hx.ne_zero
  fin_cases x
  · exact absurd rfl h0
  · rfl

lemma odd_of_gcd {N : ℕ} [NeZero N] {d : ℕ} (hd : 0 < d) {r : ℤ} (ho : orderOf (r : ZMod N) = d)
    (hg : Int.gcd (r - 1) N = 1) : Odd N := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  rintro ⟨k, hk⟩
  have hu : IsUnit (r : ZMod N) :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, by rw [← ho, pow_orderOf_eq_one]⟩).isUnit
  have c1 : IsCoprime ((N : ℕ) : ℤ) r := (ZMod.coe_int_isUnit_iff_isCoprime r N).1 hu
  have c2 : IsCoprime ((N : ℕ) : ℤ) (r - 1) := (Int.isCoprime_iff_gcd_eq_one.2 hg).symm
  have hN : ((N : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) := by rw [hk]; push_cast; ring
  rw [hN] at c1 c2
  have d1 : IsUnit (r : ZMod 2) := (ZMod.coe_int_isUnit_iff_isCoprime r 2).2 c1.of_mul_left_left
  have d2 : IsUnit (((r - 1 : ℤ)) : ZMod 2) :=
    (ZMod.coe_int_isUnit_iff_isCoprime _ 2).2 c2.of_mul_left_left
  have e1 := zmod_two_unit d1
  have e2 := zmod_two_unit d2
  rw [Int.cast_sub, e1, Int.cast_one, sub_self] at e2
  exact zero_ne_one e2

theorem core : ∀ N : ℕ, Squarefree N → 0 < N → ∀ {d : ℕ}, Odd d → ∀ {r₁ r₂ : ℤ},
    orderOf (r₁ : ZMod N) = d → orderOf (r₂ : ZMod N) = d → Int.gcd (r₁ - 1) N = 1 →
    Hyp N d r₁ r₂ → ∃ c : ℕ, (r₁ : ZMod N) ^ c = r₂ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hsq hN0 d hd r₁ r₂ ho₁ ho₂ hg h
    haveI : NeZero N := ⟨hN0.ne'⟩
    by_cases hN1 : N = 1
    · subst hN1; exact ⟨0, Subsingleton.elim _ _⟩
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨0, ?_⟩
      rw [pow_zero, orderOf_eq_one_iff.1 ho₂]
    have hd1' : 1 < d := by have := hd.pos; omega
    have hodd : Odd N := odd_of_gcd hd.pos ho₁ hg
    have hN2 : 2 < N := by
      have : N ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      omega
    by_cases hNp : N.Prime
    · exact prime_case hNp hd.pos ho₁ (by rw [← ho₂, pow_orderOf_eq_one])
    refine step hsq hN2 hodd hNp hd hd1' ho₁ ho₂ h ?_
    intro q hq hq₁ hq₂
    have hqN := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hlt : N / q < N := Nat.div_lt_self hN0 hqp.one_lt
    have hpos : 0 < N / q := Nat.div_pos (Nat.le_of_dvd hN0 hqN) hqp.pos
    have hdN : N / q ∣ N := Nat.div_dvd_of_dvd hqN
    refine ih (N / q) hlt (hsq.squarefree_of_dvd hdN) hpos hd hq₁ hq₂ ?_ (h.descend hdN hN0)
    have h1 := Int.isCoprime_iff_gcd_eq_one.2 hg
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hN : ((N : ℕ) : ℤ) = ((N / q : ℕ) : ℤ) * (q : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqN]
    rw [hN] at h1
    exact h1.of_mul_right_left

/-! ## Reduction to the radical -/

lemma unipotent_torsion {m m₀ d : ℕ} [NeZero m] (hm₀ : m₀ ∣ m) (hrad : m ∣ m₀ ^ m)
    (hcop : Nat.Coprime m d) {w : ZMod m} (hw : (ZMod.cast w : ZMod m₀) = 1) (hwd : w ^ d = 1) :
    w = 1 := by
  set y := w - 1 with hy
  have hy0 : (ZMod.cast y : ZMod m₀) = 0 := by
    rw [hy, ZMod.cast_sub hm₀, hw, ZMod.cast_one hm₀, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at hy0
  obtain ⟨z, hz⟩ := hy0
  have hyz : y = (m₀ : ZMod m) * (z : ZMod m) := by
    rw [← Nat.cast_mul, ← hz, ZMod.natCast_zmod_val]
  have hnil : IsNilpotent y := by
    refine ⟨m, ?_⟩
    rw [hyz, mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).2 hrad, zero_mul]
  have hw' : w = 1 + y := by rw [hy]; ring
  -- geometric sums
  have hgeom : (∑ i ∈ range d, w ^ i) * y = 0 := by
    rw [hy, geom_sum_mul, hwd, sub_self]
  have hS : ∃ Q, ∑ i ∈ range d, w ^ i = (d : ZMod m) + y * Q := by
    refine ⟨∑ i ∈ range d, ∑ j ∈ range i, w ^ j, ?_⟩
    rw [Finset.mul_sum]
    have : ∀ i, w ^ i = 1 + y * ∑ j ∈ range i, w ^ j := by
      intro i
      rw [mul_comm, hy, geom_sum_mul]; ring
    rw [Finset.sum_congr rfl (fun i _ ↦ this i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  obtain ⟨Q, hQ⟩ := hS
  have hdu : IsUnit (d : ZMod m) := (ZMod.isUnit_iff_coprime d m).2 hcop.symm
  have hunit : IsUnit (∑ i ∈ range d, w ^ i) := by
    rw [hQ]
    exact ((Commute.all y Q).isNilpotent_mul_right hnil).isUnit_add_left_of_commute hdu
      (Commute.all _ _)
  have : y = 0 := by
    have := congrArg (fun t ↦ (hunit.unit⁻¹ : (ZMod m)ˣ).1 * t) hgeom
    simpa [← mul_assoc] using this
  rw [hw', this, add_zero]

end MO503314

open MO503314 Complex Real in
/-- **MathOverflow 503314.** -/
theorem mo503314 (m d : ℕ) (hm : 0 < m) (hd : Odd d) (hmd : Nat.Coprime m d) (r₁ r₂ : ℤ)
    (ho₁ : orderOf (r₁ : ZMod m) = d) (ho₂ : orderOf (r₂ : ZMod m) = d)
    (hg₁ : Int.gcd (r₁ - 1) m = 1) (hg₂ : Int.gcd (r₂ - 1) m = 1)
    (hstar : ∀ k : ℤ,
      (∏ u ∈ Finset.Icc 1 (d - 1),
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (k * r₁ ^ u) / m)) *
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (-(k * r₁ ^ u)) / m))) =
      ∏ u ∈ Finset.Icc 1 (d - 1),
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (k * r₂ ^ u) / m)) *
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (-(k * r₂ ^ u)) / m))) :
    ∃ c : ℕ, (r₁ : ZMod m) ^ c = (r₂ : ZMod m) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  set m₀ := UniqueFactorizationMonoid.radical m with hm₀
  have hm₀d : m₀ ∣ m := UniqueFactorizationMonoid.radical_dvd_self
  have hm₀sq : Squarefree m₀ := UniqueFactorizationMonoid.squarefree_radical
  have hm₀pos : 0 < m₀ := Nat.radical_pos m
  haveI : NeZero m₀ := ⟨hm₀pos.ne'⟩
  have hrad : m ∣ m₀ ^ m := Nat.dvd_radical_pow_self hm.ne'
  have hρ₁ : (r₁ : ZMod m) ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
  have hρ₂ : (r₂ : ZMod m) ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
  have hcast : ∀ r : ℤ, (r : ZMod m₀) = ZMod.cast (r : ZMod m) :=
    fun r ↦ (ZMod.cast_intCast hm₀d r).symm
  -- orders are preserved
  have hord : ∀ r : ℤ, orderOf (r : ZMod m) = d → orderOf (r : ZMod m₀) = d := by
    intro r ho
    have hρ : (r : ZMod m) ^ d = 1 := by rw [← ho, pow_orderOf_eq_one]
    have h1 : (r : ZMod m₀) ^ d = 1 := by
      rw [hcast, ← ZMod.cast_pow hm₀d, hρ, ZMod.cast_one hm₀d]
    apply le_antisymm (Nat.le_of_dvd hd.pos (orderOf_dvd_of_pow_eq_one h1))
    have h2 : (r : ZMod m) ^ orderOf (r : ZMod m₀) = 1 := by
      apply unipotent_torsion hm₀d hrad hmd
      · rw [ZMod.cast_pow hm₀d, ← hcast, pow_orderOf_eq_one]
      · rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
    rw [← ho]
    exact Nat.le_of_dvd (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, h1⟩).orderOf_pos
      (orderOf_dvd_of_pow_eq_one h2)
  have hg₀ : Int.gcd (r₁ - 1) m₀ = 1 := by
    have h1 := Int.isCoprime_iff_gcd_eq_one.2 hg₁
    rw [← Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨k, hk⟩ := hm₀d
    have hN : ((m : ℕ) : ℤ) = ((m₀ : ℕ) : ℤ) * (k : ℤ) := by rw [hk, Nat.cast_mul]
    rw [hN] at h1
    exact h1.of_mul_right_left
  obtain ⟨c, hc⟩ := core m₀ hm₀sq hm₀pos hd (hord r₁ ho₁) (hord r₂ ho₂) hg₀
    ((show Hyp m d r₁ r₂ from hstar).descend hm₀d hm)
  refine ⟨c, ?_⟩
  set w := (r₁ : ZMod m) ^ c * (r₂ : ZMod m) ^ (d - 1) with hw
  have hw1 : w = 1 := by
    apply unipotent_torsion hm₀d hrad hmd
    · rw [hw, ZMod.cast_mul hm₀d, ZMod.cast_pow hm₀d, ZMod.cast_pow hm₀d, ← hcast, ← hcast, hc,
        ← pow_succ', Nat.sub_add_cancel hd.pos, ← hord r₂ ho₂, pow_orderOf_eq_one]
    · rw [hw, mul_pow, ← pow_mul, mul_comm c d, pow_mul, hρ₁, one_pow, one_mul, ← pow_mul,
        mul_comm, pow_mul, hρ₂, one_pow]
  calc (r₁ : ZMod m) ^ c = (r₁ : ZMod m) ^ c * (r₂ : ZMod m) ^ d := by rw [hρ₂, mul_one]
    _ = w * (r₂ : ZMod m) := by
        rw [hw, mul_assoc, ← pow_succ, Nat.sub_add_cancel hd.pos]
    _ = (r₂ : ZMod m) := by rw [hw1, one_mul]

