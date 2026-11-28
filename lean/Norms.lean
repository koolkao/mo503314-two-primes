import Mathlib
import Analytic

open Complex Finset ZMod


/-!
# Lemma 2(c) for MO 503314: from equal log-products to equal character sums.
-/

namespace MO503314

variable {N : ℕ} [NeZero N]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-- For a primitive character, twisted sums of a dilated function vanish at non-units. -/
lemma sum_char_mul_comp_mul_nonunit (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (F : ZMod N → ℂ) {a : ZMod N} (ha : ¬ IsUnit a) :
    ∑ u : ZMod N, χ u * F (u * a) = 0 := by
  have hF : ∀ y, F y = (N : ℂ)⁻¹ * ∑ j : ZMod N, e (j * y) * 𝓕 F j := by
    intro y
    have := congrFun ((ZMod.dft (E := ℂ) (N := N)).symm_apply_apply F) y
    rw [← this, ZMod.invDFT_apply]
    simp [smul_eq_mul]
  simp_rw [hF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hg : ∑ u : ZMod N, χ u * e (u * (j * a)) = 0 := by
    have h1 := gaussSum_mulShift_of_isPrimitive e hχ (j * a)
    have hnu : ¬ IsUnit (j * a) := fun h ↦ ha (isUnit_of_mul_isUnit_right h)
    rw [MulChar.map_nonunit _ hnu, zero_mul] at h1
    rw [← h1, gaussSum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [AddChar.mulShift_apply, mul_comm (j * a) u]
  calc ∑ u : ZMod N, χ u * ((N : ℂ)⁻¹ * (e (j * (u * a)) * 𝓕 F j))
      = (N : ℂ)⁻¹ * 𝓕 F j * ∑ u : ZMod N, χ u * e (u * (j * a)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; ring_nf
    _ = 0 := by rw [hg, mul_zero]

/-- At a unit, the twisted sum picks up a character value. -/
lemma sum_char_mul_comp_mul_unit (χ : DirichletCharacter ℂ N) (F : ZMod N → ℂ) (a : (ZMod N)ˣ) :
    ∑ u : ZMod N, χ u * F (u * a) = χ⁻¹ a * ∑ u : ZMod N, χ u * F u := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulRight a) _ _ (fun u ↦ ?_)
  simp only [Units.mulRight_apply]
  have h1 : χ⁻¹ (a : ZMod N) * χ a = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
  rw [map_mul]
  linear_combination (χ u * F (u * a)) * h1.symm

/-- **Lemma 2(c), character form.** Equal log-products at all units force equal sums of an even
primitive character over the unit exponents. -/
theorem charsum_eq_of_logprod (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    (hev : ψ.Even) (X₁ X₂ : Finset (ZMod N))
    (h : ∀ u : (ZMod N)ˣ, ∑ a ∈ X₁, Real.log ‖1 - e (u * a)‖ = ∑ a ∈ X₂, Real.log ‖1 - e (u * a)‖) :
    ∑ a ∈ X₁ with IsUnit a, ψ a = ∑ a ∈ X₂ with IsUnit a, ψ a := by
  set F : ZMod N → ℂ := fun y ↦ (Real.log ‖1 - e y‖ : ℂ) with hFdef
  set T : ℂ := ∑ u : ZMod N, ψ⁻¹ u * F u with hT
  have hT0 : T ≠ 0 := sum_inv_mul_log_ne_zero ψ hψ hprim hev
  have hprim' : (ψ⁻¹).IsPrimitive := isPrimitive_inv ψ hprim
  have key : ∀ X : Finset (ZMod N),
      ∑ u : ZMod N, ψ⁻¹ u * ∑ a ∈ X, F (u * a) = T * ∑ a ∈ X with IsUnit a, ψ a := by
    intro X
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · have := sum_char_mul_comp_mul_unit ψ⁻¹ F ha.unit
      simp only [IsUnit.unit_spec, inv_inv] at this
      rw [this, mul_comm]
    · exact sum_char_mul_comp_mul_nonunit ψ⁻¹ hprim' F ha
  have hL : ∑ u : ZMod N, ψ⁻¹ u * ∑ a ∈ X₁, F (u * a)
      = ∑ u : ZMod N, ψ⁻¹ u * ∑ a ∈ X₂, F (u * a) := by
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

/-! ## Fourier lemmas for Lemma 3 -/

/-- A function invariant under translation by `c` has vanishing Fourier coefficients at every `k`
with `e (k * c) ≠ 1`. -/
lemma sum_mul_e_eq_zero_of_periodic (F : ZMod N → ℂ) (c k : ZMod N) (hF : ∀ x, F (x + c) = F x)
    (hk : e (k * c) ≠ 1) : ∑ x : ZMod N, F x * e (k * x) = 0 := by
  have h : ∑ x : ZMod N, F x * e (k * x) = e (k * c) * ∑ x : ZMod N, F x * e (k * x) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subRight c) _ _ (fun x ↦ ?_))
    have hx : F (x - c) = F x := by simpa using (hF (x - c)).symm
    simp only [Equiv.subRight_apply, hx, mul_sub, AddChar.map_sub_eq_div]
    have : e (k * c) ≠ 0 := by
      intro h0; have := norm_e (k * c); rw [h0, norm_zero] at this; exact zero_ne_one this
    field_simp
  have h2 : (1 - e (k * c)) * ∑ x : ZMod N, F x * e (k * x) = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3).symm hk
  · exact h3

/-- A function supported on `{x | c * x = 0}` has `c`-periodic Fourier coefficients. -/
lemma sum_mul_e_periodic_of_support (E : ZMod N → ℂ) (c : ZMod N)
    (hE : ∀ x, c * x ≠ 0 → E x = 0) (k : ZMod N) :
    ∑ x : ZMod N, E x * e ((k + c) * x) = ∑ x : ZMod N, E x * e (k * x) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : c * x = 0
  · rw [add_mul, hx, add_zero]
  · rw [hE x hx, zero_mul, zero_mul]

/-- Three-point weights: for distinct nonzero `z₁ z₂ z₃`, the Lagrange weights
`wᵢ = zᵢ / ∏_{j ≠ i} (zᵢ - zⱼ)` satisfy `∑ w = 0`, `∑ w z = 1`, `∑ w / z = 0`. -/
lemma three_point_weights {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    let w₁ := z₁ / ((z₁ - z₂) * (z₁ - z₃))
    let w₂ := z₂ / ((z₂ - z₁) * (z₂ - z₃))
    let w₃ := z₃ / ((z₃ - z₁) * (z₃ - z₂))
    w₁ + w₂ + w₃ = 0 ∧ w₁ * z₁ + w₂ * z₂ + w₃ * z₃ = 1 ∧ w₁ / z₁ + w₂ / z₂ + w₃ / z₃ = 0 := by
  intro w₁ w₂ w₃
  have a := sub_ne_zero.2 h12
  have b := sub_ne_zero.2 h13
  have c := sub_ne_zero.2 h23
  have a' := sub_ne_zero.2 h12.symm
  have b' := sub_ne_zero.2 h13.symm
  have c' := sub_ne_zero.2 h23.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [w₁, w₂, w₃]; field_simp; ring
  · simp only [w₁, w₂, w₃]; field_simp; ring
  · simp only [w₁, w₂, w₃]; field_simp; ring

/-! ## Norms: sums of `log ‖1 - e(u a)‖` over units -/

lemma isPrimitiveRoot_e (a : ZMod N) : IsPrimitiveRoot (e a) (addOrderOf a) := by
  have hinj : Function.Injective (AddChar.toMonoidHom e) := by
    intro x y hxy
    exact Multiplicative.toAdd.injective (ZMod.injective_stdAddChar hxy)
  have h := orderOf_injective (AddChar.toMonoidHom e) hinj (Multiplicative.ofAdd a)
  rw [orderOf_ofAdd_eq_addOrderOf] at h
  have h2 : (AddChar.toMonoidHom e) (Multiplicative.ofAdd a) = e a := rfl
  rw [h2] at h
  rw [← h]
  exact IsPrimitiveRoot.orderOf _

lemma e_mul (u a : ZMod N) : e (u * a) = e a ^ u.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- Sum over a surjective group hom: each fibre has the size of the kernel. -/
lemma sum_comp_surj {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : Function.Surjective f) (g : H → ℝ) :
    ∑ x : G, g (f x) = (Fintype.card f.ker : ℝ) * ∑ y : H, g y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun x ↦ g (f x))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfib : (Finset.univ.filter fun x ↦ f x = y).card = Fintype.card f.ker := by
    obtain ⟨x0, rfl⟩ := hf y
    have := MonoidHom.card_fiber_eq_of_mem_range f (x := f x0) (y := 1) ⟨x0, rfl⟩ ⟨1, map_one f⟩
    rw [Fintype.card_subtype]
    convert this using 2
    · simp [MonoidHom.mem_ker]
  rw [Finset.sum_congr rfl (g := fun _ ↦ g y) (by intro x hx; simp only [Finset.mem_filter] at hx; rw [hx.2]),
    Finset.sum_const, hfib, nsmul_eq_mul]

/-- Product of `1 - ζ^v` over units `v` mod `o` is the cyclotomic value at `1`. -/
lemma prod_units_one_sub_pow {o : ℕ} [NeZero o] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ o) :
    ∏ v : (ZMod o)ˣ, (1 - ζ ^ (v : ZMod o).val) = (Polynomial.cyclotomic o ℂ).eval 1 := by
  classical
  have ho : 0 < o := Nat.pos_of_ne_zero (NeZero.ne o)
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hinj : Set.InjOn (fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val) ↑(Finset.univ : Finset (ZMod o)ˣ) := by
    intro v _ w _ hvw
    have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hvw
    exact Units.ext (ZMod.val_injective o this)
  have hsub : Finset.univ.image (fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val) ⊆ primitiveRoots o ℂ := by
    intro μ hμ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hμ
    rw [mem_primitiveRoots ho]
    refine hζ.pow_of_coprime _ ?_
    have := ZMod.val_coe_unit_coprime v
    exact this
  have hcard : (primitiveRoots o ℂ).card ≤ (Finset.univ.image fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val).card := by
    rw [Finset.card_image_of_injOn hinj, hζ.card_primitiveRoots, Finset.card_univ,
      ZMod.card_units_eq_totient]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, Finset.prod_image hinj]

/-- **Norm lemma.** For `a ≠ 0` of additive order `o`, the sum of `log ‖1 - e(u a)‖` over units `u`
is `|ker| · log ‖Φ_o(1)‖`. -/
lemma sum_log_units (a : ZMod N) (ha : a ≠ 0) {o : ℕ} (ho : addOrderOf a = o) (hodvd : o ∣ N) :
    ∑ u : (ZMod N)ˣ, Real.log ‖1 - e (u * a)‖
      = (Fintype.card (ZMod.unitsMap hodvd).ker : ℝ)
        * Real.log ‖(Polynomial.cyclotomic o ℂ).eval 1‖ := by
  classical
  have hopos : 0 < o := ho ▸ addOrderOf_pos a
  haveI : NeZero o := ⟨hopos.ne'⟩
  have ho2 : 2 ≤ o := by
    rcases Nat.lt_or_ge o 2 with h | h
    · have h1 : addOrderOf a = 1 := by omega
      exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h1) ha
    · exact h
  have hζ : IsPrimitiveRoot (e a) o := ho ▸ isPrimitiveRoot_e a
  set g : (ZMod o)ˣ → ℝ := fun v ↦ Real.log ‖1 - e a ^ (v : ZMod o).val‖ with hg
  have hcomp : ∀ u : (ZMod N)ˣ, Real.log ‖1 - e (u * a)‖ = g (ZMod.unitsMap hodvd u) := by
    intro u
    simp only [hg, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply]
    rw [e_mul, ZMod.cast_eq_val, ZMod.val_natCast]
    have hmod : ∀ n : ℕ, e a ^ (n % o) = e a ^ n := by
      intro n
      conv_rhs => rw [← Nat.mod_add_div n o]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hmod]
  simp_rw [hcomp]
  rw [sum_comp_surj _ (ZMod.unitsMap_surjective hodvd) g]
  congr 1
  rw [← prod_units_one_sub_pow hζ, norm_prod, Real.log_prod]
  intro v _
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro h
  have h1 := (hζ.pow_eq_one_iff_dvd _).1 h.symm
  have hv : (v : ZMod o).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
  have : (v : ZMod o) = 0 := (ZMod.val_eq_zero _).1 hv
  have hnu := v.isUnit
  rw [this] at hnu
  have : Fact (1 < o) := ⟨by omega⟩
  exact not_isUnit_zero hnu

/-- For a divisor `o ≥ 2` of a squarefree number, `log ‖Φ_o(1)‖` is `log o` if `o` is prime, else `0`. -/
lemma log_norm_cyclotomic_one {o : ℕ} (hsq : Squarefree o) (ho : 2 ≤ o) :
    Real.log ‖(Polynomial.cyclotomic o ℂ).eval 1‖ = if o.Prime then Real.log o else 0 := by
  split_ifs with hp
  · have : Fact o.Prime := ⟨hp⟩
    rw [Polynomial.eval_one_cyclotomic_prime, Complex.norm_natCast]
  · rw [Polynomial.eval_one_cyclotomic_not_prime_pow, norm_one, Real.log_one]
    intro q hq k hk
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; exact hp (hk ▸ hq)
    · have : q * q ∣ o := ⟨q ^ k, by rw [← hk]; ring⟩
      have := hsq q this
      exact hq.one_lt.ne' (Nat.isUnit_iff.1 this)

end MO503314
