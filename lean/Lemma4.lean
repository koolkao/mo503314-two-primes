import Mathlib
import UnitDFT

/-!
# Lemma 4 for MO 503314: pairwise agreement of cyclic subgroups gives agreement

Generalized CRT for pairwise compatible congruences, then: if `ρ₂ ≡ ρ₁^c` modulo every pair of
primes of a squarefree `N` (with `c` depending on the pair), then `ρ₂ = ρ₁^K` in `ZMod N`.
-/

open Finset

namespace MO503314

lemma gcd_lcm_dvd {u v w : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Nat.gcd (Nat.lcm u v) w ∣ Nat.lcm (Nat.gcd u w) (Nat.gcd v w) := by
  have h1 : Nat.lcm u v ≠ 0 := Nat.lcm_ne_zero hu hv
  have g1 : Nat.gcd u w ≠ 0 := Nat.gcd_ne_zero_left hu
  have g2 : Nat.gcd v w ≠ 0 := Nat.gcd_ne_zero_left hv
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left h1) (Nat.lcm_ne_zero g1 g2),
    Nat.factorization_gcd h1 hw, Nat.factorization_lcm hu hv, Nat.factorization_lcm g1 g2,
    Nat.factorization_gcd hu hw, Nat.factorization_gcd hv hw]
  intro p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

lemma gcd_finsetLcm_dvd {ι : Type*} [DecidableEq ι] (S : Finset ι) (D : ι → ℕ)
    (hD : ∀ j ∈ S, D j ≠ 0) {w : ℕ} (hw : w ≠ 0) :
    Nat.gcd (S.lcm D) w ∣ S.lcm (fun j ↦ Nat.gcd (D j) w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert]
    have hS : S.lcm D ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]; push_neg
      intro j hj; exact hD j (Finset.mem_insert_of_mem hj)
    have hb0 := hD b (Finset.mem_insert_self b S)
    refine (gcd_lcm_dvd hb0 hS hw).trans ?_
    exact lcm_dvd_lcm dvd_rfl (ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))

/-- **Generalized CRT.** Pairwise compatible congruences have a common solution. -/
theorem exists_common_exponent {ι : Type*} [DecidableEq ι] (S : Finset ι) (D k : ι → ℕ)
    (hD : ∀ j ∈ S, D j ≠ 0)
    (h : ∀ a ∈ S, ∀ b ∈ S, ((Nat.gcd (D a) (D b) : ℕ) : ℤ) ∣ (k a : ℤ) - k b) :
    ∃ K : ℕ, ∀ j ∈ S, ((D j : ℕ) : ℤ) ∣ (K : ℤ) - k j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨K', hK'⟩ := ih (fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))
      (fun x hx y hy ↦ h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    set L := S.lcm D with hL
    have hDa := hD a (Finset.mem_insert_self a S)
    -- compatibility of K' with k a modulo gcd L (D a)
    have hcomp : ((Nat.gcd L (D a) : ℕ) : ℤ) ∣ (K' : ℤ) - k a := by
      have h1 := gcd_finsetLcm_dvd S D (fun j hj ↦ hD j (Finset.mem_insert_of_mem hj)) hDa
      refine Int.natCast_dvd_natCast.2 h1 |>.trans ?_
      rw [Int.natCast_dvd]
      apply Finset.lcm_dvd
      intro j hj
      rw [← Int.natCast_dvd]
      have h2 := hK' j hj
      have h3 := h j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a S)
      have h4 : ((Nat.gcd (D j) (D a) : ℕ) : ℤ) ∣ (K' : ℤ) - k j :=
        (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans h2
      have := dvd_add h4 h3
      rwa [sub_add_sub_cancel] at this
    have hmod : K' ≡ k a [MOD Nat.gcd L (D a)] := Nat.modEq_iff_dvd.2 (by
      rw [show ((k a : ℕ) : ℤ) - K' = -((K' : ℤ) - k a) by ring]; exact dvd_neg.2 hcomp)
    obtain ⟨K, hK1, hK2⟩ := Nat.chineseRemainder' hmod
    refine ⟨K, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Nat.modEq_iff_dvd.1 hK2.symm
    · have hDL : D j ∣ L := Finset.dvd_lcm hj
      have h1 : ((D j : ℕ) : ℤ) ∣ (K : ℤ) - K' :=
        (Int.natCast_dvd_natCast.2 hDL).trans (Nat.modEq_iff_dvd.1 hK1.symm)
      have := dvd_add h1 (hK' j hj)
      rwa [sub_add_sub_cancel] at this

variable {N : ℕ} [NeZero N]

/-- In `ZMod N`, `N` squarefree, agreement modulo every prime factor gives equality. -/
lemma eq_of_cast_prime_eq (hsq : Squarefree N) {x y : ZMod N}
    (h : ∀ q ∈ N.primeFactors, (ZMod.cast x : ZMod q) = ZMod.cast y) : x = y := by
  rw [← sub_eq_zero]
  have hdvd : ∀ q ∈ N.primeFactors, q ∣ (x - y).val := by
    intro q hq
    rw [← cast_eq_zero_iff_dvd_val, ZMod.cast_sub (Nat.dvd_of_mem_primeFactors hq), h q hq,
      sub_self]
  have hN : N ∣ (x - y).val := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_primes_dvd _ (fun a ha ↦ (Nat.prime_of_mem_primeFactors ha).prime) hdvd
  exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hN (ZMod.val_lt _))

/-- **Lemma 4.** -/
theorem lemma4 (hsq : Squarefree N) {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : 0 < d) (ho : orderOf ρ₁ = d)
    (h : ∀ a ∈ N.primeFactors, ∀ b ∈ N.primeFactors, ∃ c : ℕ,
      (ZMod.cast ρ₁ : ZMod a) ^ c = ZMod.cast ρ₂ ∧ (ZMod.cast ρ₁ : ZMod b) ^ c = ZMod.cast ρ₂) :
    ∃ K : ℕ, ρ₁ ^ K = ρ₂ := by
  classical
  have hpow : ∀ q ∈ N.primeFactors, (ZMod.cast ρ₁ : ZMod q) ^ d = 1 := by
    intro q hq
    rw [← ZMod.cast_pow (Nat.dvd_of_mem_primeFactors hq), ← ho, pow_orderOf_eq_one,
      ZMod.cast_one (Nat.dvd_of_mem_primeFactors hq)]
  set D : ℕ → ℕ := fun q ↦ if hq : q ∈ N.primeFactors then
    orderOf (ZMod.cast ρ₁ : ZMod q) else 1 with hDdef
  have hDq : ∀ q ∈ N.primeFactors, D q = orderOf (ZMod.cast ρ₁ : ZMod q) := by
    intro q hq; simp only [hDdef, dif_pos hq]
  have hD0 : ∀ q ∈ N.primeFactors, D q ≠ 0 := by
    intro q hq
    rw [hDq q hq]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow q hq⟩).orderOf_pos.ne'
  choose! k hk using fun q (hq : q ∈ N.primeFactors) ↦ h q hq q hq
  have hcompat : ∀ a ∈ N.primeFactors, ∀ b ∈ N.primeFactors,
      ((Nat.gcd (D a) (D b) : ℕ) : ℤ) ∣ (k a : ℤ) - k b := by
    intro a ha b hb
    obtain ⟨c, hca, hcb⟩ := h a ha b hb
    have e1 : c ≡ k a [MOD D a] := by
      rw [hDq a ha]
      exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow a ha⟩).pow_inj_mod).1
        (by rw [hca, (hk a ha).1])
    have e2 : c ≡ k b [MOD D b] := by
      rw [hDq b hb]
      exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow b hb⟩).pow_inj_mod).1
        (by rw [hcb, (hk b hb).1])
    have f1 := Nat.modEq_iff_dvd.1 (e1.of_dvd (Nat.gcd_dvd_left (D a) (D b)))
    have f2 := Nat.modEq_iff_dvd.1 (e2.of_dvd (Nat.gcd_dvd_right (D a) (D b)))
    have := dvd_sub f1 f2
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨K, hK⟩ := exists_common_exponent N.primeFactors D k hD0 hcompat
  refine ⟨K, eq_of_cast_prime_eq hsq fun q hq ↦ ?_⟩
  rw [ZMod.cast_pow (Nat.dvd_of_mem_primeFactors hq), ← (hk q hq).1]
  refine ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow q hq⟩).pow_inj_mod).2 ?_
  rw [← hDq q hq]
  exact (Nat.modEq_iff_dvd.2 (hK q hq)).symm

end MO503314
