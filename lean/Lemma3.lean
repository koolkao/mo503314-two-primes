import Mathlib
import Norms
import UnitDFT

/-!
# Lemma 3 (K-invariance vanishing) for MO 503314, coordinate-free

`N` squarefree, `T` a nonempty set of prime factors of `N`, and for `p ∈ T` a unit `t p ≠ 1` with
`t p ^ 2 ≠ 1` and `t p ≡ 1 (mod N/p)`.  If `A, B` are invariant under every `t p` and
`A (x + 1) + B (x - 1) = ∑_{p ∈ T} F p x` whenever `x` is prime to every `p ∈ T`, where each
`F p` is `N/p`-periodic, then `Â` and `B̂` vanish at every unit.  The proof averages over the
three multipliers `1, t p, t p ^ 2` with Lagrange weights, one prime at a time (operator `Om`).
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-- `n p = N / p` in `ZMod N`. -/
noncomputable abbrev nn (N p : ℕ) : ZMod N := ((N / p : ℕ) : ZMod N)

/-- `R` is `N/p`-periodic. -/
def Periodic' (p : ℕ) (R : ZMod N → ℂ) : Prop := ∀ k y : ZMod N, R (k + nn N p * y) = R k

lemma nn_mul_nn {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hpq : p ≠ q) :
    nn N p * nn N q = 0 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).2 hpq
  obtain ⟨r, hr⟩ := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hq)
  have h1 : N / p = q * r := by
    rw [hr, mul_assoc]; exact Nat.mul_div_cancel_left _ hpp.pos
  have h2 : N / q = p * r := by
    rw [hr, mul_comm p q, mul_assoc]; exact Nat.mul_div_cancel_left _ hqp.pos
  rw [nn, nn, ← Nat.cast_mul, h1, h2, ZMod.natCast_eq_zero_iff]
  exact ⟨r, by rw [hr]; ring⟩

lemma nn_ne_zero {p : ℕ} (hp : p ∈ N.primeFactors) : nn N p ≠ 0 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [nn, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have hpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hpp.pos
  exact absurd (Nat.le_of_dvd hpos h) (not_le.2 (Nat.div_lt_self hN hpp.one_lt))

lemma nn_mul_eq_zero_iff {p : ℕ} (hp : p ∈ N.primeFactors) (y : ZMod N) :
    nn N p * y = 0 ↔ (ZMod.cast y : ZMod p) = 0 :=
  natDiv_mul_eq_zero_iff (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) y

lemma nn_mul_ne_zero {p : ℕ} (hp : p ∈ N.primeFactors) {k : ZMod N}
    (hk : (ZMod.cast k : ZMod p) ≠ 0) : nn N p * k ≠ 0 := by
  rw [Ne, nn_mul_eq_zero_iff hp]; exact hk

lemma nn_mul_eq_zero_of_cast {p : ℕ} (hp : p ∈ N.primeFactors) {x : ZMod N}
    (hx : (ZMod.cast x : ZMod p) = 0) : nn N p * x = 0 := (nn_mul_eq_zero_iff hp x).2 hx

lemma cast_ne_zero_of_isUnit {q : ℕ} (hq : q ∈ N.primeFactors) {t : ZMod N} (ht : IsUnit t) :
    (ZMod.cast t : ZMod q) ≠ 0 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  haveI : Fact q.Prime := ⟨hqp⟩
  have hu : IsUnit (ZMod.cast t : ZMod q) := by
    have := ht.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q))
    simpa using this
  exact hu.ne_zero

lemma cop_mul {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {t k : ZMod N} (ht : IsUnit t)
    (hk : Cop T k) : Cop T (t * k) := by
  intro q hq
  haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors (hT hq)⟩
  rw [ZMod.cast_mul (Nat.dvd_of_mem_primeFactors (hT hq))]
  exact mul_ne_zero (cast_ne_zero_of_isUnit (hT hq) ht) (hk q hq)

lemma cop_neg {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {k : ZMod N} (hk : Cop T k) :
    Cop T (-k) := by
  intro q hq
  rw [ZMod.cast_neg (Nat.dvd_of_mem_primeFactors (hT hq)), neg_ne_zero]
  exact hk q hq

lemma e_ne_zero (y : ZMod N) : e y ≠ 0 := by
  intro h; have := norm_e y; rw [h, norm_zero] at this; exact zero_ne_one this

/-! ### The averaging operator -/

/-- The three multipliers `1, t, t²`. -/
def tau (t : ZMod N) : Fin 3 → ZMod N := ![1, t, t ^ 2]

/-- Lagrange weights for three points. -/
noncomputable def wt (z₁ z₂ z₃ : ℂ) : Fin 3 → ℂ :=
  ![z₁ / ((z₁ - z₂) * (z₁ - z₃)), z₂ / ((z₂ - z₁) * (z₂ - z₃)), z₃ / ((z₃ - z₁) * (z₃ - z₂))]

/-- The points `e((τ - 1) k)`. -/
noncomputable def zz (t k : ZMod N) (a : Fin 3) : ℂ := e ((tau t a - 1) * k)

noncomputable def ww (t k : ZMod N) : Fin 3 → ℂ := wt (zz t k 0) (zz t k 1) (zz t k 2)

/-- The averaging operator attached to `t`. -/
noncomputable def Om (t : ZMod N) (Q : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ a : Fin 3, ww t k a * Q (tau t a * k)

/-- Hypotheses on a multiplier for the prime `p`. -/
structure GoodMult (p : ℕ) (t : ZMod N) : Prop where
  isunit : IsUnit t
  ne_one : t ≠ 1
  sq_ne_one : t ^ 2 ≠ 1
  cong : ∃ a : ZMod N, t = 1 + nn N p * a

lemma tau_isUnit {t : ZMod N} (ht : IsUnit t) (a : Fin 3) : IsUnit (tau t a) := by
  fin_cases a <;> simp [tau, ht, ht.pow]

lemma tau_sub_one {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (a : Fin 3) :
    ∃ b, tau t a - 1 = nn N p * b := by
  obtain ⟨c, hc⟩ := ht.cong
  fin_cases a
  · exact ⟨0, by simp [tau]⟩
  · exact ⟨c, by simp [tau, hc]⟩
  · exact ⟨c * (t + 1), by simp only [tau]; simp; rw [hc]; ring⟩

lemma tau_mul_eq {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (a : Fin 3) (k : ZMod N) :
    ∃ b, tau t a * k = k + nn N p * b := by
  obtain ⟨b, hb⟩ := tau_sub_one ht a
  exact ⟨b * k, by rw [← mul_assoc, ← hb]; ring⟩

lemma zz_injective {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {k : ZMod N} (hk : (ZMod.cast k : ZMod p) ≠ 0) : Function.Injective (zz t k) := by
  intro a b hab
  have h1 := ZMod.injective_stdAddChar hab
  have h2 : tau t a = tau t b := by
    obtain ⟨ba, hba⟩ := tau_sub_one ht a
    obtain ⟨bb, hbb⟩ := tau_sub_one ht b
    have h3 : nn N p * ((ba - bb) * k) = 0 := by
      have : (tau t a - 1) * k - (tau t b - 1) * k = 0 := sub_eq_zero.2 h1
      rw [hba, hbb] at this; rw [← this]; ring
    rw [nn_mul_eq_zero_iff hp] at h3
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [ZMod.cast_mul (Nat.dvd_of_mem_primeFactors hp)] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_right hk
    rw [← nn_mul_eq_zero_iff hp] at h4
    have : tau t a - 1 - (tau t b - 1) = 0 := by rw [hba, hbb, ← mul_sub, h4]
    exact sub_eq_zero.1 (by rw [← this]; ring)
  have hne1 := ht.ne_one
  have hne2 := ht.sq_ne_one
  have hne3 : t ^ 2 ≠ t := by
    intro h
    apply hne1
    have := congrArg (· * (ht.isunit.unit⁻¹ : (ZMod N)ˣ).1) h
    simpa [pow_two, mul_assoc] using this
  revert h2
  fin_cases a <;> fin_cases b <;> simp [tau] <;> intro h <;> first | exact absurd h hne1 | exact absurd h.symm hne1 | exact absurd h hne2 | exact absurd h.symm hne2 | exact absurd h hne3 | exact absurd h.symm hne3

lemma ww_sums {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t) {k : ZMod N}
    (hk : (ZMod.cast k : ZMod p) ≠ 0) :
    ∑ a, ww t k a = 0 ∧ ∑ a, ww t k a * zz t k a = 1 ∧ ∑ a, ww t k a / zz t k a = 0 := by
  have hinj := zz_injective hp ht hk
  have h := three_point_weights (e_ne_zero _) (e_ne_zero _) (e_ne_zero _)
    (fun h ↦ absurd (hinj h) (by decide : (0 : Fin 3) ≠ 1))
    (fun h ↦ absurd (hinj h) (by decide : (0 : Fin 3) ≠ 2))
    (fun h ↦ absurd (hinj h) (by decide : (1 : Fin 3) ≠ 2))
  simp only [Fin.sum_univ_three, ww, wt, zz]
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h

lemma zz_periodic {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hpq : p ≠ q)
    {t : ZMod N} (ht : GoodMult p t) (k y : ZMod N) (a : Fin 3) :
    zz t (k + nn N q * y) a = zz t k a := by
  obtain ⟨b, hb⟩ := tau_sub_one ht a
  simp only [zz]
  congr 1
  rw [hb, mul_add, show nn N p * b * (nn N q * y) = (nn N p * nn N q) * (b * y) by ring,
    nn_mul_nn hp hq hpq, zero_mul, add_zero]

/-- `Om` kills `N/p`-periodic functions. -/
lemma Om_periodic_self {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {R : ZMod N → ℂ} (hR : Periodic' p R) {k : ZMod N} (hk : (ZMod.cast k : ZMod p) ≠ 0) :
    Om t R k = 0 := by
  have h : ∀ a, R (tau t a * k) = R k := by
    intro a; obtain ⟨b, hb⟩ := tau_mul_eq ht a k; rw [hb, hR]
  simp only [Om, h, ← Finset.sum_mul, (ww_sums hp ht hk).1, zero_mul]

/-- `Om` for `p` preserves `N/q`-periodicity, `q ≠ p`. -/
lemma Om_periodic_other {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hpq : p ≠ q) {t : ZMod N} (ht : GoodMult p t) {R : ZMod N → ℂ} (hR : Periodic' q R) :
    Periodic' q (Om t R) := by
  intro k y
  simp only [Om, ww, zz_periodic hp hq hpq ht k y]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [mul_add, show tau t a * (nn N q * y) = nn N q * (tau t a * y) by ring, hR]

lemma e_tau_mul {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (k : ZMod N) (a : Fin 3) :
    e (tau t a * k) = e k * zz t k a := by
  rw [zz, ← AddChar.map_add_eq_mul]; congr 1; ring

/-- `Om` fixes `e · β` for `t`-invariant `β`. -/
lemma Om_e_mul {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {β : ZMod N → ℂ} (hβ : ∀ a k, β (tau t a * k) = β k) {k : ZMod N}
    (hk : (ZMod.cast k : ZMod p) ≠ 0) :
    Om t (fun k ↦ e k * β k) k = e k * β k := by
  simp only [Om, e_tau_mul ht, hβ]
  have h := (ww_sums hp ht hk).2.1
  calc ∑ a, ww t k a * (e k * zz t k a * β k) = e k * β k * ∑ a, ww t k a * zz t k a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    _ = e k * β k := by rw [h, mul_one]

/-- `Om` kills `e(-·) · β` for `t`-invariant `β`. -/
lemma Om_e_neg_mul {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {β : ZMod N → ℂ} (hβ : ∀ a k, β (tau t a * k) = β k) {k : ZMod N}
    (hk : (ZMod.cast k : ZMod p) ≠ 0) :
    Om t (fun k ↦ e (-k) * β k) k = 0 := by
  simp only [Om, hβ]
  have h := (ww_sums hp ht hk).2.2
  have h2 : ∀ a, e (-(tau t a * k)) = e (-k) / zz t k a := by
    intro a
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, e_tau_mul ht, mul_inv, div_eq_mul_inv]
  simp only [h2]
  calc ∑ a, ww t k a * (e (-k) / zz t k a * β k) = e (-k) * β k * ∑ a, ww t k a / zz t k a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    _ = 0 := by rw [h, mul_zero]

lemma Om_sum {t : ZMod N} {ι : Type*} (S : Finset ι) (R : ι → ZMod N → ℂ) (k : ZMod N) :
    Om t (fun k ↦ ∑ j ∈ S, R j k) k = ∑ j ∈ S, Om t (R j) k := by
  simp only [Om, Finset.mul_sum]; rw [Finset.sum_comm]

lemma Om_congr {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {p : ℕ} {t : ZMod N}
    (ht : GoodMult p t) {Q₁ Q₂ : ZMod N → ℂ}
    (h : ∀ k, Cop T k → Q₁ k = Q₂ k) {k : ZMod N} (hk : Cop T k) : Om t Q₁ k = Om t Q₂ k := by
  simp only [Om]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h _ (cop_mul hT (tau_isUnit ht.isunit a) hk)]

/-- Peeling primes one at a time. -/
lemma peel (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (t : ℕ → ZMod N)
    (ht : ∀ p ∈ T, GoodMult p (t p)) (β : ZMod N → ℂ)
    (hβ : ∀ p ∈ T, ∀ a k, β (tau (t p) a * k) = β k) :
    ∀ S ⊆ T, ∀ R : ℕ → ZMod N → ℂ, (∀ j ∈ S, Periodic' j (R j)) →
      (∀ k, Cop T k → e k * β k = ∑ j ∈ S, R j k) → ∀ k, Cop T k → β k = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ R _ h k hk
    have := h k hk
    rw [Finset.sum_empty] at this
    exact (mul_eq_zero.1 this).resolve_left (e_ne_zero k)
  | insert i S hi ih =>
    intro hST R hR h
    have hiT : i ∈ T := hST (Finset.mem_insert_self i S)
    have hiP := hT hiT
    have hti := ht i hiT
    refine ih ((Finset.subset_insert i S).trans hST) (fun j ↦ Om (t i) (R j)) ?_ ?_
    · intro j hj
      have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
      exact Om_periodic_other hiP (hT (hST (Finset.mem_insert_of_mem hj))) hji hti
        (hR j (Finset.mem_insert_of_mem hj))
    · intro k hk
      have h1 := Om_congr hT hti (Q₁ := fun k ↦ e k * β k)
        (Q₂ := fun k ↦ ∑ j ∈ insert i S, R j k) h hk
      rw [Om_e_mul hiP hti (hβ i hiT) (hk i hiT), Om_sum, Finset.sum_insert hi,
        Om_periodic_self hiP hti (hR i (Finset.mem_insert_self i S)) (hk i hiT), zero_add] at h1
      exact h1

/-- Removing the `e(-k)` term with one prime, then peeling the rest. -/
lemma vanish_of_identity (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (α β : ZMod N → ℂ)
    (hα : ∀ p ∈ T, ∀ a k, α (tau (t p) a * k) = α k)
    (hβ : ∀ p ∈ T, ∀ a k, β (tau (t p) a * k) = β k)
    (R : ℕ → ZMod N → ℂ) (hR : ∀ j ∈ T, Periodic' j (R j))
    (h : ∀ k, Cop T k → e (-k) * α k + e k * β k = ∑ j ∈ T, R j k) :
    ∀ k, Cop T k → β k = 0 := by
  obtain ⟨i, hiT⟩ := hne
  have hiP := hT hiT
  have hti := ht i hiT
  refine peel T hT t ht β hβ (T.erase i) (Finset.erase_subset i T) (fun j ↦ Om (t i) (R j)) ?_ ?_
  · intro j hj
    have hji : i ≠ j := fun h ↦ (Finset.notMem_erase i T) (h ▸ hj)
    exact Om_periodic_other hiP (hT (Finset.mem_of_mem_erase hj)) hji hti
      (hR j (Finset.mem_of_mem_erase hj))
  · intro k hk
    have h1 := Om_congr hT hti (Q₁ := fun k ↦ e (-k) * α k + e k * β k)
      (Q₂ := fun k ↦ ∑ j ∈ T, R j k) h hk
    have hadd : Om (t i) (fun k ↦ e (-k) * α k + e k * β k) k
        = Om (t i) (fun k ↦ e (-k) * α k) k + Om (t i) (fun k ↦ e k * β k) k := by
      simp only [Om, mul_add, Finset.sum_add_distrib]
    rw [hadd, Om_e_neg_mul hiP hti (hα i hiT) (hk i hiT), Om_e_mul hiP hti (hβ i hiT) (hk i hiT),
      zero_add, Om_sum, ← Finset.add_sum_erase T _ hiT, Om_periodic_self hiP hti (hR i hiT) (hk i hiT),
      zero_add] at h1
    exact h1

/-! ### The Fourier identity -/

/-- Fourier coefficient. -/
noncomputable def fc (A : ZMod N → ℂ) (k : ZMod N) : ℂ := ∑ x, A x * e (k * x)

lemma fc_invariant {A : ZMod N → ℂ} {s : ZMod N} (hs : IsUnit s) (hA : ∀ x, A (s * x) = A x)
    (k : ZMod N) : fc A (s * k) = fc A k := by
  simp only [fc]
  refine Fintype.sum_equiv (Units.mulLeft hs.unit) _ _ (fun x ↦ ?_)
  simp only [Units.mulLeft_apply, IsUnit.unit_spec, hA]
  congr 2; ring

lemma fc_shift_add (A : ZMod N → ℂ) (k : ZMod N) :
    ∑ x, A (x + 1) * e (k * x) = e (-k) * fc A k := by
  simp only [fc, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun x ↦ ?_)
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring

lemma fc_shift_sub (B : ZMod N → ℂ) (k : ZMod N) :
    ∑ x, B (x - 1) * e (k * x) = e k * fc B k := by
  simp only [fc, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun x ↦ ?_)
  simp only [Equiv.subRight_apply]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring

lemma fc_periodic_of_support {p : ℕ} (hp : p ∈ N.primeFactors) (E : ZMod N → ℂ)
    (hE : ∀ x, (ZMod.cast x : ZMod p) ≠ 0 → E x = 0) : Periodic' p (fc E) := by
  intro k y
  simp only [fc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (ZMod.cast x : ZMod p) = 0
  · rw [add_mul, show nn N p * y * x = y * (nn N p * x) by ring, nn_mul_eq_zero_of_cast hp hx,
      mul_zero, add_zero]
  · rw [hE x hx, zero_mul, zero_mul]

lemma fc_eq_zero_of_periodic {p : ℕ} (hp : p ∈ N.primeFactors) (F : ZMod N → ℂ)
    (hF : ∀ x, F (x + nn N p) = F x) {k : ZMod N} (hk : (ZMod.cast k : ZMod p) ≠ 0) :
    fc F k = 0 := by
  refine sum_mul_e_eq_zero_of_periodic F (nn N p) k hF ?_
  rw [Ne, e_eq_one_iff, mul_comm]
  exact nn_mul_ne_zero hp hk

/-- Splitting a function supported on `∪_{p ∈ T} {p ∣ x}` along `T` (least prime). -/
lemma split_support (T : Finset ℕ) (E : ZMod N → ℂ)
    (hE : ∀ x, (∀ p ∈ T, (ZMod.cast x : ZMod p) ≠ 0) → E x = 0) :
    ∃ Es : ℕ → ZMod N → ℂ, (∀ p ∈ T, ∀ x, (ZMod.cast x : ZMod p) ≠ 0 → Es p x = 0) ∧
      ∀ x, E x = ∑ p ∈ T, Es p x := by
  classical
  refine ⟨fun p x ↦ if p = ((T.filter fun q ↦ (ZMod.cast x : ZMod q) = 0).min.getD 0) ∧
      (ZMod.cast x : ZMod p) = 0 then E x else 0, ?_, ?_⟩
  · intro p _ x hx
    simp [hx]
  · intro x
    by_cases h : ∃ p ∈ T, (ZMod.cast x : ZMod p) = 0
    · have hSne : (T.filter fun q ↦ (ZMod.cast x : ZMod q) = 0).Nonempty := by
        obtain ⟨p, hp, hpx⟩ := h; exact ⟨p, Finset.mem_filter.2 ⟨hp, hpx⟩⟩
      obtain ⟨m, hm⟩ := Finset.min_of_nonempty hSne
      have hmS := Finset.mem_filter.1 (Finset.mem_of_min hm)
      have hgd : (T.filter fun q ↦ (ZMod.cast x : ZMod q) = 0).min.getD 0 = m := by rw [hm]; rfl
      rw [Finset.sum_eq_single m]
      · simp [hgd, hmS.2]
      · intro b _ hb; simp [hgd, hb]
      · intro h; exact absurd hmS.1 h
    · push_neg at h
      rw [hE x h]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp [h p hp]

lemma inv_tau {A : ZMod N → ℂ} {s : ZMod N} (hA : ∀ x, A (s * x) = A x) (a : Fin 3) (x : ZMod N) :
    A (tau s a * x) = A x := by
  fin_cases a
  · simp [tau]
  · simpa [tau] using hA x
  · simp only [tau]; simp; rw [pow_two, mul_assoc, hA, hA]

/-- Lemma 3, `B`-half: `B̂` vanishes at units. -/
lemma lemma3_B (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (A B : ZMod N → ℂ)
    (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hB : ∀ p ∈ T, ∀ x, B (t p * x) = B x)
    (F : ℕ → ZMod N → ℂ) (hF : ∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x)
    (h : ∀ x, (∀ p ∈ T, (ZMod.cast x : ZMod p) ≠ 0) → A (x + 1) + B (x - 1) = ∑ p ∈ T, F p x) :
    ∀ k, Cop T k → fc B k = 0 := by
  set E : ZMod N → ℂ := fun x ↦ A (x + 1) + B (x - 1) - ∑ p ∈ T, F p x with hEdef
  have hE : ∀ x, (∀ p ∈ T, (ZMod.cast x : ZMod p) ≠ 0) → E x = 0 := by
    intro x hx; simp only [hEdef, h x hx, sub_self]
  obtain ⟨Es, hEs, hsum⟩ := split_support T E hE
  have hinvA : ∀ p ∈ T, ∀ a k, fc A (tau (t p) a * k) = fc A k := fun p hp a k ↦
    fc_invariant (tau_isUnit (ht p hp).isunit a) (inv_tau (hA p hp) a) k
  have hinvB : ∀ p ∈ T, ∀ a k, fc B (tau (t p) a * k) = fc B k := fun p hp a k ↦
    fc_invariant (tau_isUnit (ht p hp).isunit a) (inv_tau (hB p hp) a) k
  refine vanish_of_identity T hT hne t ht (fc A) (fc B) hinvA hinvB (fun p ↦ fc (Es p))
    (fun p hp ↦ fc_periodic_of_support (hT hp) (Es p) (hEs p hp)) ?_
  intro k hk
  have h1 : fc E k = ∑ p ∈ T, fc (Es p) k := by
    simp only [fc, hsum, Finset.sum_mul]; rw [Finset.sum_comm]
  have h2 : fc E k = e (-k) * fc A k + e k * fc B k - ∑ p ∈ T, fc (F p) k := by
    simp only [fc, hEdef, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [fc_shift_add, fc_shift_sub]
    simp only [fc, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
  have h3 : ∑ p ∈ T, fc (F p) k = 0 :=
    Finset.sum_eq_zero fun p hp ↦ fc_eq_zero_of_periodic (hT hp) (F p) (hF p hp) (hk p hp)
  rw [← h1, h2, h3, sub_zero]

/-- **Lemma 3.** -/
theorem lemma3 (hsq : Squarefree N) (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (A B : ZMod N → ℂ)
    (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hB : ∀ p ∈ T, ∀ x, B (t p * x) = B x)
    (hAu : ∀ x, ¬ Cop T x → A x = 0) (hBu : ∀ x, ¬ Cop T x → B x = 0)
    (F : ℕ → ZMod N → ℂ) (hF : ∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x)
    (h : ∀ x, (∀ p ∈ T, (ZMod.cast x : ZMod p) ≠ 0) → A (x + 1) + B (x - 1) = ∑ p ∈ T, F p x) :
    A = 0 ∧ B = 0 := by
  have hB0 := lemma3_B T hT hne t ht A B hA hB F hF h
  have hA0 := lemma3_B T hT hne t ht (fun x ↦ B (-x)) (fun x ↦ A (-x))
    (fun p hp x ↦ by rw [← mul_neg, hB p hp])
    (fun p hp x ↦ by rw [← mul_neg, hA p hp])
    (fun p x ↦ F p (-x))
    (fun p hp x ↦ by
      have := hF p hp (-x - nn N p)
      rw [sub_add_cancel] at this
      rw [neg_add, ← sub_eq_add_neg, this])
    (fun x hx ↦ by
      have := h (-x) (cop_neg hT hx)
      rw [show -(x + 1) = -x - 1 by ring, show -(x - 1) = -x + 1 by ring, add_comm]
      exact this)
  have hG : GoodPrimes N T := by
    intro p hp
    have hp' := hT hp
    refine ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', fun h ↦ ?_⟩
    exact (Nat.prime_of_mem_primeFactors hp').one_lt.ne' (Nat.isUnit_iff.1 (hsq p h))
  refine ⟨eq_zero_of_dft_cop hG A hAu fun k hk ↦ ?_, eq_zero_of_dft_cop hG B hBu hB0⟩
  have := hA0 (-k) (cop_neg hT hk)
  simp only [fc] at this
  rw [← this]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x ↦ ?_)
  simp only [Equiv.neg_apply, neg_neg]
  congr 2; ring

end MO503314
