import Mathlib
import Lemma3

/-!
# Character decomposition (MO 503314)

If `c` on `ZMod N` (`N` squarefree) is orthogonal to every Dirichlet character whose conductor is
divisible by all primes of `T`, then on units `c = ∑_{p ∈ T} F p` with `F p` `N/p`-periodic.
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- The primitive character evaluated through the conductor level, as a function on `ZMod N`. -/
noncomputable def primFun (χ : DirichletCharacter ℂ N) (x : ZMod N) : ℂ :=
  χ.primitiveCharacter (ZMod.cast x : ZMod χ.conductor)

lemma primFun_unit (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) : primFun χ x = χ x := by
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  rfl

lemma primFun_periodic (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ.conductor ∣ N / p)
    (x : ZMod N) : primFun χ (x + nn N p) = primFun χ x := by
  have hd := χ.conductor_dvd_level
  simp only [primFun]
  rw [ZMod.cast_add hd, nn, ZMod.cast_natCast hd, (ZMod.natCast_eq_zero_iff _ _).2 h, add_zero]

lemma inv_apply_eq {χ : DirichletCharacter ℂ N} {a : ZMod N} (ha : IsUnit a) :
    χ⁻¹ a = χ a⁻¹ := by
  have h1 : χ⁻¹ a * χ a = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel]; exact MulChar.one_apply ha
  have h2 : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit a ha, map_one]
  have h3 : χ a ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

/-- Fourier inversion on units with characters. -/
lemma totient_mul_eq_sum (c : ZMod N → ℂ) {b : ZMod N} (hb : IsUnit b) :
    (N.totient : ℂ) * c b = ∑ χ : DirichletCharacter ℂ N, χ b * ∑ a, c a * χ⁻¹ a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : ZMod N, ∑ χ : DirichletCharacter ℂ N, χ b * (c a * χ⁻¹ a)
      = c a * if a = b then (N.totient : ℂ) else 0 := by
    intro a
    by_cases ha : IsUnit a
    · rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [inv_apply_eq ha]; ring
    · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      simp only [MulChar.map_nonunit _ ha, mul_zero, Finset.sum_const_zero, if_neg hab]
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma conductor_dvd_div {χ : DirichletCharacter ℂ N} {p : ℕ} (hp : p ∈ N.primeFactors)
    (h : ¬ p ∣ χ.conductor) : χ.conductor ∣ N / p := by
  have hd := χ.conductor_dvd_level
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hcop : Nat.Coprime p χ.conductor := (Nat.Prime.coprime_iff_not_dvd hpp).2 h
  have := hcop.mul_dvd_of_dvd_of_dvd hpN hd
  obtain ⟨r, hr⟩ := this
  exact ⟨r, Nat.div_eq_of_eq_mul_left hpp.pos (hr.trans (by ring))⟩

/-- **Character decomposition.** -/
theorem char_decomp (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (c : ZMod N → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, (∀ p ∈ T, p ∣ χ.conductor) → ∑ x, c x * χ x = 0) :
    ∃ F : ℕ → ZMod N → ℂ, (∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x) ∧
      ∀ x, IsUnit x → c x = ∑ p ∈ T, F p x := by
  classical
  set coef : DirichletCharacter ℂ N → ℂ := fun χ ↦ ∑ a, c a * χ⁻¹ a with hcoef
  set pick : DirichletCharacter ℂ N → ℕ :=
    fun χ ↦ ((T.filter fun p ↦ ¬ p ∣ χ.conductor).min).getD 0 with hpick
  have hpick_spec : ∀ χ, (∃ p ∈ T, ¬ p ∣ χ.conductor) → pick χ ∈ T ∧ ¬ pick χ ∣ χ.conductor := by
    intro χ ⟨p, hp, hpc⟩
    have hne : (T.filter fun p ↦ ¬ p ∣ χ.conductor).Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, hpc⟩⟩
    obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
    have hmS := Finset.mem_filter.1 (Finset.mem_of_min hm)
    simp only [hpick, hm, Option.getD_some]
    exact hmS
  have hpick_none : ∀ χ, pick χ ∈ T → ∃ p ∈ T, ¬ p ∣ χ.conductor := by
    intro χ hχ
    by_contra hcon
    push_neg at hcon
    have : (T.filter fun p ↦ ¬ p ∣ χ.conductor) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp; exact not_not.2 (hcon p hp)
    simp only [hpick, this, Finset.min_empty] at hχ
    have h0 := Nat.prime_of_mem_primeFactors (hT hχ)
    exact Nat.not_prime_zero h0
  refine ⟨fun p x ↦ ((N.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, if pick χ = p then coef χ * primFun χ x else 0, ?_, ?_⟩
  · intro p hp x
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    split_ifs with hχ
    · have hs := hpick_spec χ (hpick_none χ (hχ ▸ hp))
      rw [hχ] at hs
      rw [primFun_periodic χ (conductor_dvd_div (hT hp) hs.2)]
    · rfl
  · intro x hx
    have htot : (N.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
    rw [← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ htot, totient_mul_eq_sum c hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.sum_ite_eq]
    split_ifs with hχ
    · have hpu := primFun_unit χ hx.unit
      rw [IsUnit.unit_spec] at hpu
      rw [hpu]; simp only [hcoef]; ring
    · have : coef χ = 0 := by
        have hall : ∀ p ∈ T, p ∣ χ⁻¹.conductor := by
          intro p hp
          rw [DirichletCharacter.conductor_inv]
          by_contra hpc
          exact hχ (hpick_spec χ ⟨p, hp, hpc⟩).1
        exact h χ⁻¹ hall
      simp only [hcoef] at this
      rw [this, mul_zero]

end MO503314
