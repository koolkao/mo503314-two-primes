import Mathlib
import Norms
import UnitDFT

/-!
# Hypothesis of MO 503314 and Lemma 2(c)

`ind d ρ x` counts `u < d` with `ρ^u = x` plus those with `-ρ^u = x` (the indicator of `G = ±⟨ρ⟩`),
`ff = ind ρ₁ - ind ρ₂`, `cc x = ff (x + 1) + ff (x - 1)`.  Lemma 2(c): `cc` is orthogonal to every
primitive character.
-/

open Complex Finset

namespace MO503314

/-- The hypothesis (*) of MO 503314 at level `m`. -/
def Hyp (m d : ℕ) (r₁ r₂ : ℤ) : Prop :=
  ∀ k : ℤ,
    (∏ u ∈ Finset.Icc 1 (d - 1),
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (k * r₁ ^ u) / m)) *
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (-(k * r₁ ^ u)) / m))) =
    ∏ u ∈ Finset.Icc 1 (d - 1),
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (k * r₂ ^ u) / m)) *
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (-(k * r₂ ^ u)) / m))

/-- The hypothesis descends to divisors. -/
lemma Hyp.descend {m n d : ℕ} {r₁ r₂ : ℤ} (h : Hyp m d r₁ r₂) (hn : n ∣ m) (hm : 0 < m) :
    Hyp n d r₁ r₂ := by
  obtain ⟨a, rfl⟩ := hn
  have ha : (a : ℂ) ≠ 0 := by
    have : a ≠ 0 := by rintro rfl; simp at hm
    exact_mod_cast this
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; simp at hm
    exact_mod_cast this
  intro k
  have := h (k * a)
  have hc : ∀ z : ℂ, (2 * Real.pi * I * (((k * a : ℤ) : ℂ) * z) / ((n * a : ℕ) : ℂ)) =
      2 * Real.pi * I * ((k : ℂ) * z) / (n : ℂ) := by
    intro z; push_cast; field_simp
  have hc1 : (2 * Real.pi * I * ((k * a : ℤ) : ℂ) / ((n * a : ℕ) : ℂ)) = 2 * Real.pi * I * (k : ℂ) / (n : ℂ) := by
    push_cast; field_simp
  have hc2 : ∀ z : ℂ, (2 * Real.pi * I * (-(((k * a : ℤ) : ℂ) * z)) / ((n * a : ℕ) : ℂ)) =
      2 * Real.pi * I * (-((k : ℂ) * z)) / (n : ℂ) := by
    intro z; push_cast; field_simp
  simp only [hc, hc1, hc2] at this
  exact this

/-- Count indicator of `±⟨ρ⟩`. -/
noncomputable def ind {N : ℕ} (d : ℕ) (ρ x : ZMod N) : ℂ :=
  ∑ u ∈ range d, ((if ρ ^ u = x then 1 else 0) + (if -ρ ^ u = x then 1 else 0))

noncomputable def ff {N : ℕ} (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ℂ := ind d ρ₁ x - ind d ρ₂ x

noncomputable def cc {N : ℕ} (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ℂ := ff d ρ₁ ρ₂ (x + 1) + ff d ρ₁ ρ₂ (x - 1)

variable {N : ℕ} [NeZero N]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)


lemma ind_neg (d : ℕ) (ρ x : ZMod N) : ind d ρ (-x) = ind d ρ x := by
  simp only [ind]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h1 : (ρ ^ u = -x) ↔ (-ρ ^ u = x) := by
    constructor <;> intro h <;> [rw [h, neg_neg]; rw [← h, neg_neg]]
  have h2 : (-ρ ^ u = -x) ↔ (ρ ^ u = x) := neg_inj
  simp only [h1, h2]; ring

lemma ff_neg (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ff d ρ₁ ρ₂ (-x) = ff d ρ₁ ρ₂ x := by
  simp only [ff, ind_neg]

lemma cc_neg (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : cc d ρ₁ ρ₂ (-x) = cc d ρ₁ ρ₂ x := by
  simp only [cc]
  rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, ff_neg, ff_neg, add_comm]

lemma sum_ind_shift (d : ℕ) (ρ : ZMod N) (φ : ZMod N → ℂ) :
    ∑ x, ind d ρ (x + 1) * φ x = ∑ u ∈ range d, (φ (ρ ^ u - 1) + φ (-ρ ^ u - 1)) := by
  simp only [ind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  have h1 : ∀ a : ZMod N, (∑ x : ZMod N, if a = x + 1 then φ x else 0) = φ (a - 1) := by
    intro a
    rw [Finset.sum_eq_single (a - 1)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (by rw [h]; ring)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h1]

/-! ## From (*) to equal log-sums -/

lemma cexp_int (j : ℤ) : cexp (2 * Real.pi * I * (j : ℂ) / N) = e (j : ZMod N) :=
  (ZMod.stdAddChar_coe j).symm

lemma cexp_int_mul (k r : ℤ) (u : ℕ) :
    cexp (2 * Real.pi * I * ((k : ℂ) * (r : ℂ) ^ u) / N) = e ((k : ZMod N) * (r : ZMod N) ^ u) := by
  have := cexp_int (N := N) (k * r ^ u)
  push_cast at this
  exact this

lemma cexp_int_neg_mul (k r : ℤ) (u : ℕ) :
    cexp (2 * Real.pi * I * (-((k : ℂ) * (r : ℂ) ^ u)) / N) =
      e (-((k : ZMod N) * (r : ZMod N) ^ u)) := by
  have := cexp_int (N := N) (-(k * r ^ u))
  push_cast at this
  exact this

lemma norm_e_sub (k a : ZMod N) : ‖e k - e (k * a)‖ = ‖1 - e (k * (a - 1))‖ := by
  have h : e k - e (k * a) = e k * (1 - e (k * (a - 1))) := by
    rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [h, norm_mul, norm_e, one_mul]

/-- The normalized product. -/
noncomputable def PP (d : ℕ) (ρ k : ZMod N) : ℝ :=
  ∏ u ∈ Icc 1 (d - 1), (‖1 - e (k * (ρ ^ u - 1))‖ * ‖1 - e (k * (-ρ ^ u - 1))‖)

lemma PP_eq_prod (d : ℕ) (ρ k : ZMod N) :
    PP d ρ k = ∏ u ∈ Icc 1 (d - 1), (‖e k - e (k * ρ ^ u)‖ * ‖e k - e (-(k * ρ ^ u))‖) := by
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [norm_e_sub k (ρ ^ u), show -(k * ρ ^ u) = k * -ρ ^ u by ring, norm_e_sub k (-ρ ^ u)]

lemma PP_eq {d : ℕ} {r₁ r₂ : ℤ} (h : Hyp N d r₁ r₂) (k : ZMod N) :
    PP d (r₁ : ZMod N) k = PP d (r₂ : ZMod N) k := by
  have hk := h (k.val : ℤ)
  simp only [cexp_int, cexp_int_mul, cexp_int_neg_mul] at hk
  have hkk : (((k.val : ℤ)) : ZMod N) = k := by simp
  rw [hkk] at hk
  have := congrArg norm hk
  simp only [norm_prod, norm_mul] at this
  rw [PP_eq_prod, PP_eq_prod]
  exact this

/-- `ρ^u ≠ -1` for `ρ` of odd order in `ZMod N`, `N > 2`. -/
lemma pow_ne_neg_one {ρ : ZMod N} {d : ℕ} (hd : Odd d) (ho : orderOf ρ = d) (hN : 2 < N)
    (u : ℕ) : ρ ^ u ≠ -1 := by
  intro h
  have h1 : (ρ ^ u) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, ← ho, pow_orderOf_eq_one, one_pow]
  rw [h, hd.neg_one_pow] at h1
  haveI : Fact (2 < N) := ⟨hN⟩
  exact ZMod.neg_one_ne_one h1

lemma one_sub_e_ne_zero {y : ZMod N} (hy : y ≠ 0) : ‖1 - e y‖ ≠ 0 := by
  rw [norm_ne_zero_iff, sub_ne_zero, ne_comm, Ne, e_eq_one_iff]; exact hy

lemma log_PP {ρ : ZMod N} {d : ℕ} (hd : Odd d) (ho : orderOf ρ = d) (hN : 2 < N)
    {k : ZMod N} (hk : IsUnit k) :
    Real.log (PP d ρ k) = ∑ u ∈ Icc 1 (d - 1),
      (Real.log ‖1 - e (k * (ρ ^ u - 1))‖ + Real.log ‖1 - e (k * (-ρ ^ u - 1))‖) := by
  have hne : ∀ u ∈ Icc 1 (d - 1), ‖1 - e (k * (ρ ^ u - 1))‖ ≠ 0 ∧ ‖1 - e (k * (-ρ ^ u - 1))‖ ≠ 0 := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hu1 : ρ ^ u ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf (by omega); rw [ho]; omega
    have hu2 := pow_ne_neg_one hd ho hN u
    refine ⟨one_sub_e_ne_zero ?_, one_sub_e_ne_zero ?_⟩
    · intro h; apply hu1
      have := (hk.mul_right_eq_zero).1 h
      exact sub_eq_zero.1 this
    · intro h; apply hu2
      have := (hk.mul_right_eq_zero).1 h
      rw [sub_eq_zero] at this
      rw [← neg_neg (ρ ^ u), this]
  rw [PP, Real.log_prod]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Real.log_mul (hne u hu).1 (hne u hu).2]
  · intro u hu; exact mul_ne_zero (hne u hu).1 (hne u hu).2

/-! ## Lemma 2(c) -/

/-- Indexed version of `charsum_eq_of_logprod`. -/
theorem charsum_eq_of_logprod2 (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    (hev : ψ.Even) (s : Finset ℕ) (a₁ b₁ a₂ b₂ : ℕ → ZMod N)
    (h : ∀ u : (ZMod N)ˣ, ∑ i ∈ s, (Real.log ‖1 - e (u * a₁ i)‖ + Real.log ‖1 - e (u * b₁ i)‖) =
      ∑ i ∈ s, (Real.log ‖1 - e (u * a₂ i)‖ + Real.log ‖1 - e (u * b₂ i)‖)) :
    ∑ i ∈ s, (ψ (a₁ i) + ψ (b₁ i)) = ∑ i ∈ s, (ψ (a₂ i) + ψ (b₂ i)) := by
  set F : ZMod N → ℂ := fun y ↦ (Real.log ‖1 - e y‖ : ℂ) with hFdef
  set T : ℂ := ∑ u : ZMod N, ψ⁻¹ u * F u with hT
  have hT0 : T ≠ 0 := sum_inv_mul_log_ne_zero ψ hψ hprim hev
  have hprim' : (ψ⁻¹).IsPrimitive := isPrimitive_inv ψ hprim
  have key1 : ∀ a : ZMod N, ∑ u : ZMod N, ψ⁻¹ u * F (u * a) = T * ψ a := by
    intro a
    by_cases ha : IsUnit a
    · have := sum_char_mul_comp_mul_unit ψ⁻¹ F ha.unit
      simp only [IsUnit.unit_spec, inv_inv] at this
      rw [this, mul_comm]
    · rw [sum_char_mul_comp_mul_nonunit ψ⁻¹ hprim' F ha, MulChar.map_nonunit _ ha, mul_zero]
  have key : ∀ a b : ℕ → ZMod N, ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a i) + F (u * b i))
      = T * ∑ i ∈ s, (ψ (a i) + ψ (b i)) := by
    intro a b
    simp_rw [Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, key1, key1]
  have hL : ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a₁ i) + F (u * b₁ i))
      = ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a₂ i) + F (u * b₂ i)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : IsUnit u
    · congr 1
      have := h hu.unit
      simp only [IsUnit.unit_spec] at this
      simp only [hFdef]
      exact_mod_cast this
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul]
  rw [key, key] at hL
  exact mul_left_cancel₀ hT0 hL

lemma Icc_eq_Ico {d : ℕ} (hd : 1 ≤ d) : Icc 1 (d - 1) = Ico 1 d := by
  ext u; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

lemma sum_range_split {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g u = g 0 + ∑ u ∈ Icc 1 (d - 1), g u := by
  rw [Icc_eq_Ico hd, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

/-- **Lemma 2(c).** Under (*), `cc` is orthogonal to every primitive character. -/
theorem lemma2c {d : ℕ} {r₁ r₂ : ℤ} (hd : Odd d) (h : Hyp N d r₁ r₂) (hN : 2 < N)
    (ho₁ : orderOf (r₁ : ZMod N) = d) (ho₂ : orderOf (r₂ : ZMod N) = d)
    (ψ : DirichletCharacter ℂ N) (hprim : ψ.IsPrimitive) :
    ∑ x, cc d (r₁ : ZMod N) (r₂ : ZMod N) x * ψ x = 0 := by
  set ρ₁ : ZMod N := ((r₁ : ℤ) : ZMod N)
  set ρ₂ : ZMod N := ((r₂ : ℤ) : ZMod N)
  have hψ1 : ψ ≠ 1 := by
    intro h1
    have := hprim
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at this
    omega
  have hd1 : 1 ≤ d := hd.pos
  have hsym : ∑ x, cc d ρ₁ ρ₂ x * ψ x = ψ (-1) * ∑ x, cc d ρ₁ ρ₂ x * ψ x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x ↦ ?_)
    simp only [Equiv.neg_apply]
    have hm1 : ψ (-1) ^ 2 = 1 := by rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
    rw [cc_neg, show -x = -1 * x by ring, map_mul]
    linear_combination (-(cc d ρ₁ ρ₂ x * ψ x)) * hm1
  rcases ψ.even_or_odd with hev | hodd
  · -- even case
    have hA : ∑ x, ff d ρ₁ ρ₂ (x + 1) * ψ x = 0 := by
      simp only [ff, sub_mul, Finset.sum_sub_distrib, sum_ind_shift]
      have hcs := charsum_eq_of_logprod2 ψ hψ1 hprim hev (Icc 1 (d - 1))
        (fun u ↦ ρ₁ ^ u - 1) (fun u ↦ -ρ₁ ^ u - 1) (fun u ↦ ρ₂ ^ u - 1) (fun u ↦ -ρ₂ ^ u - 1)
        (fun u ↦ by rw [← log_PP hd ho₁ hN u.isUnit, ← log_PP hd ho₂ hN u.isUnit, PP_eq h])
      rw [sum_range_split hd1, sum_range_split hd1, hcs]
      simp
    have hB : ∑ x, ff d ρ₁ ρ₂ (x - 1) * ψ x = 0 := by
      rw [← hA]
      refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x ↦ ?_)
      simp only [Equiv.neg_apply]
      rw [← ff_neg, show -(x - 1) = -x + 1 by ring, hev.eval_neg]
    simp only [cc, add_mul, Finset.sum_add_distrib, hA, hB, add_zero]
  · -- odd case
    rw [hodd] at hsym
    have : (2 : ℂ) * ∑ x, cc d ρ₁ ρ₂ x * ψ x = 0 := by linear_combination hsym
    simpa using this

end MO503314
