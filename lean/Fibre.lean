import Mathlib
import Kernels
import CharDecomp

/-!
# Fibre sums for MO 503314 (the identity (‡) and orthogonality from fibres)

For a prime `p ∣ N` (`N` squarefree) and `n = N / p`, fibres of `ZMod N → ZMod n`.
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- The fibre of `ZMod N → ZMod (N/p)` over `xb`. -/
noncomputable def fib (p : ℕ) (xb : ZMod (N / p)) : Finset (ZMod N) :=
  univ.filter fun y ↦ (ZMod.cast y : ZMod (N / p)) = xb

noncomputable def uind (y : ZMod N) : ℂ := if IsUnit y then 1 else 0

lemma cast_cast_eq {a b : ℕ} (hab : a ∣ b) (hb : b ∣ N) (y : ZMod N) :
    (ZMod.cast (ZMod.cast y : ZMod b) : ZMod a) = (ZMod.cast y : ZMod a) := by
  have h : (ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hb (ZMod b)) =
      ZMod.castHom (hab.trans hb) (ZMod a) := Subsingleton.elim _ _
  exact RingHom.congr_fun h y

lemma isUnit_of_cast_ne_zero {y : ZMod N} (h : ∀ q ∈ N.primeFactors, (ZMod.cast y : ZMod q) ≠ 0) :
    IsUnit y := by
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqN : q ∣ N := hqd.trans (Nat.gcd_dvd_right _ _)
  apply h q (Nat.mem_primeFactors.2 ⟨hq, hqN, NeZero.ne N⟩)
  rw [cast_eq_zero_iff_dvd_val]
  exact hqd.trans (Nat.gcd_dvd_left _ _)

/-- Units split as units mod `N/p` and nonzero mod `p`. -/
lemma isUnit_iff_split {p : ℕ} (hp : p ∈ N.primeFactors) (y : ZMod N) :
    IsUnit y ↔ IsUnit (ZMod.cast y : ZMod (N / p)) ∧ (ZMod.cast y : ZMod p) ≠ 0 := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  constructor
  · intro hy
    refine ⟨?_, cast_ne_zero_of_isUnit hp hy⟩
    have := hy.map (ZMod.castHom hdN (ZMod (N / p)))
    simpa using this
  · rintro ⟨h1, h2⟩
    apply isUnit_of_cast_ne_zero
    intro q hq
    by_cases hqp : q = p
    · subst hqp; exact h2
    · have hqn : q ∣ N / p := by
        have hcop : Nat.Coprime q p :=
          (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hpp).2 hqp
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hpN]; exact Nat.dvd_of_mem_primeFactors hq)
      have hqn' : q ∈ (N / p).primeFactors := Nat.mem_primeFactors.2
        ⟨Nat.prime_of_mem_primeFactors hq, hqn,
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hpN) hpp.pos).ne'⟩
      haveI : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
        hpN) hpp.pos).ne'⟩
      have := cast_ne_zero_of_isUnit hqn' h1
      rwa [cast_cast_eq hqn hdN] at this

/-- A single term of the fibre sum. -/
lemma fibre_single {p : ℕ} (hp : p ∈ N.primeFactors) {xb : ZMod (N / p)} (hxb : IsUnit xb)
    (g : ZMod N) :
    ∑ y ∈ fib p xb, uind y * (if g = y + 1 then 1 else 0) =
      if (ZMod.cast g : ZMod (N / p)) = xb + 1 ∧ (ZMod.cast g : ZMod p) ≠ 1 then 1 else 0 := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have h1 : ∀ y, (g = y + 1) ↔ (y = g - 1) := fun y ↦ by
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> ring
  simp only [h1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  have hmem : g - 1 ∈ fib p xb ↔ (ZMod.cast g : ZMod (N / p)) = xb + 1 := by
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.cast_sub hdN, ZMod.cast_one hdN, sub_eq_iff_eq_add]
  by_cases hg : (ZMod.cast g : ZMod (N / p)) = xb + 1
  · rw [if_pos (hmem.2 hg)]
    have hc : (ZMod.cast (g - 1) : ZMod (N / p)) = xb := by
      rw [ZMod.cast_sub hdN, ZMod.cast_one hdN, hg, add_sub_cancel_right]
    have hu : IsUnit (g - 1) ↔ (ZMod.cast g : ZMod p) ≠ 1 := by
      rw [isUnit_iff_split hp, hc, ZMod.cast_sub hpN, ZMod.cast_one hpN, Ne, sub_eq_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxb, h⟩⟩
    simp only [uind, hu, hg, true_and]
  · rw [if_neg (fun h ↦ hg (hmem.1 h)), if_neg (fun h ↦ hg h.1)]

/-- Level-`n` count of the kernel part. -/
noncomputable def Lc (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : ℂ :=
  ∑ u ∈ range d, if (ZMod.cast ρ : ZMod (N / p)) ^ u = zb ∧ (ZMod.cast ρ : ZMod p) ^ u = 1
    then 1 else 0

/-- The fibre sum of `uind · ind(· + 1)`. -/
lemma fibre_ind {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d)
    {ρ : ZMod N} (hρ : ρ ^ d = 1) {xb : ZMod (N / p)} (hxb : IsUnit xb) :
    ∑ y ∈ fib p xb, uind y * ind d ρ (y + 1) =
      ind d (ZMod.cast ρ : ZMod (N / p)) (xb + 1) - Lc p d ρ (xb + 1) := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hρp : (ZMod.cast ρ : ZMod p) ^ d = 1 := by
    rw [← ZMod.cast_pow hpN, hρ, ZMod.cast_one hpN]
  simp only [ind, Finset.mul_sum, mul_add]
  rw [Finset.sum_comm, Lc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_add_distrib, fibre_single hp hxb, fibre_single hp hxb]
  have hneg : (ZMod.cast (-ρ ^ u) : ZMod p) ≠ 1 := by
    rw [ZMod.cast_neg hpN, ZMod.cast_pow hpN]
    intro h
    exact pow_ne_neg_one' hd hρp hp2 u (by rw [← neg_neg ((ZMod.cast ρ : ZMod p) ^ u), h])
  simp only [ZMod.cast_neg hdN, ZMod.cast_pow hdN, ZMod.cast_pow hpN, ne_eq, hneg,
    not_false_eq_true, and_true]
  rw [ZMod.cast_neg hpN, ZMod.cast_pow hpN] at hneg
  by_cases h1 : (ZMod.cast ρ : ZMod (N / p)) ^ u = xb + 1 <;>
    by_cases h2 : (ZMod.cast ρ : ZMod p) ^ u = 1 <;> simp [h1, h2]


/-! ## Equal counts from the induction hypothesis -/

lemma ind_eq_of_pow {n : ℕ} [NeZero n] {σ₁ σ₂ : ZMod n} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf σ₁ = d) (ho₂ : orderOf σ₂ = d) (hc : σ₁ ^ c = σ₂) (z : ZMod n) :
    ind d σ₂ z = ind d σ₁ z := by
  have := sum_filter_pow_eq hd ho₁ ho₂ hc (one_dvd d)
    (fun g ↦ (if g = z then 1 else 0) + (if -g = z then 1 else 0))
  simpa [ind] using this

lemma Lc_eq_of_pow {p : ℕ} (hp : p ∈ N.primeFactors) {ρ₁ ρ₂ : ZMod N} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf (ZMod.cast ρ₁ : ZMod (N / p)) = d) (ho₂ : orderOf (ZMod.cast ρ₂ : ZMod (N / p)) = d)
    (hc : (ZMod.cast ρ₁ : ZMod (N / p)) ^ c = ZMod.cast ρ₂)
    (hρ₁ : ρ₁ ^ d = 1)
    (hop : orderOf (ZMod.cast ρ₁ : ZMod p) = orderOf (ZMod.cast ρ₂ : ZMod p)) (z : ZMod (N / p)) :
    Lc p d ρ₂ z = Lc p d ρ₁ z := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hρp : (ZMod.cast ρ₁ : ZMod p) ^ d = 1 := by
    rw [← ZMod.cast_pow hpN, hρ₁, ZMod.cast_one hpN]
  have he : orderOf (ZMod.cast ρ₁ : ZMod p) ∣ d := orderOf_dvd_of_pow_eq_one hρp
  have := sum_filter_pow_eq hd ho₁ ho₂ hc he (fun g ↦ if g = z then (1 : ℂ) else 0)
  simp only [Lc]
  have h1 : ∀ (ρ : ZMod N) (u : ℕ), ((ZMod.cast ρ : ZMod p) ^ u = 1) ↔
      orderOf (ZMod.cast ρ : ZMod p) ∣ u := fun ρ u ↦ orderOf_dvd_iff_pow_eq_one.symm
  simp only [h1, ← hop]
  convert this using 2 <;> rename_i u _ <;> by_cases h : orderOf (ZMod.cast ρ₁ : ZMod p) ∣ u <;>
    simp [h, and_comm]

/-! ## Orthogonality from fibres and from periodicity -/

lemma primFun_factor (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (h : χ.conductor ∣ N / p) (x : ZMod N) :
    primFun χ x = χ.primitiveCharacter
      (ZMod.cast (ZMod.cast x : ZMod (N / p)) : ZMod χ.conductor) := by
  rw [primFun, cast_cast_eq h (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))]

/-- Orthogonality to characters factoring through `N/p`, from vanishing fibre sums. -/
theorem orth_of_fibre {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (φ : ZMod N → ℂ)
    (hφ : ∀ y, ¬ IsUnit y → φ y = 0)
    (hfib : ∀ xb : ZMod (N / p), IsUnit xb → ∑ y ∈ fib p xb, φ y = 0)
    (χ : DirichletCharacter ℂ N) (hχ : χ.conductor ∣ N / p) : ∑ x, φ x * χ x = 0 := by
  classical
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have h1 : ∀ x, φ x * χ x = φ x * χ.primitiveCharacter
      (ZMod.cast (ZMod.cast x : ZMod (N / p)) : ZMod χ.conductor) := by
    intro x
    by_cases hx : IsUnit x
    · rw [← primFun_factor χ hp hχ, ← IsUnit.unit_spec hx, primFun_unit]
    · rw [hφ x hx, zero_mul, zero_mul]
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ (fun x ↦ (ZMod.cast x : ZMod (N / p)))]
  refine Finset.sum_eq_zero fun xb _ ↦ ?_
  have h2 : ∀ x ∈ univ.filter (fun x ↦ (ZMod.cast x : ZMod (N / p)) = xb),
      φ x * χ.primitiveCharacter (ZMod.cast (ZMod.cast x : ZMod (N / p)) : ZMod χ.conductor)
      = φ x * χ.primitiveCharacter (ZMod.cast xb : ZMod χ.conductor) := by
    intro x hx; rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  by_cases hxb : IsUnit xb
  · have := hfib xb hxb
    simp only [fib] at this
    rw [this, zero_mul]
  · rw [Finset.sum_eq_zero, zero_mul]
    intro x hx
    rw [Finset.mem_filter] at hx
    apply hφ
    intro hu
    apply hxb
    rw [← hx.2]
    have := hu.map (ZMod.castHom hdN (ZMod (N / p)))
    simpa using this

/-- Orthogonality of `N/p`-periodic functions to characters not factoring through `N/p`. -/
theorem orth_of_periodic (hsq : Squarefree N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (g : ZMod N → ℂ) (hg : Periodic' p g) (χ : DirichletCharacter ℂ N) (hχ : p ∣ χ.conductor) :
    ∑ x, g x * χ x = 0 := by
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdN : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hnot : ¬ χ.FactorsThrough (N / p) := by
    intro hf
    have h1 : χ.conductor ∣ N / p :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hdN).1 hf
    have h2 : p * p ∣ N := by
      have := Nat.mul_dvd_mul_left p (hχ.trans h1)
      rwa [Nat.mul_div_cancel' hpN] at this
    exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p h2))
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdN, SetLike.not_le_iff_exists] at hnot
  obtain ⟨u, hu, hχu'⟩ := hnot
  have hχu : χ u ≠ 1 := by
    intro h1; apply hχu'
    rw [MonoidHom.mem_ker]
    exact Units.ext (by rw [MulChar.coe_toUnitHom, h1]; rfl)
  have hcast : (ZMod.cast (u : ZMod N) : ZMod (N / p)) = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    simpa [ZMod.unitsMap_val] using this
  obtain ⟨a, ha⟩ := sub_one_eq_nn_mul hpN hcast
  have hinv : ∀ x, g (u * x) = g x := by
    intro x
    rw [ha, add_mul, one_mul, mul_assoc, hg]
  have hS0 : ∑ x, g (u * x) * χ (u * x) = ∑ x, g x * χ x :=
    Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x ↦ rfl)
  have hS : ∑ x, g x * χ x = χ u * ∑ x, g x * χ x := by
    calc ∑ x, g x * χ x = ∑ x, g (u * x) * χ (u * x) := hS0.symm
      _ = χ u * ∑ x, g x * χ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hinv, map_mul]; ring
  have : (1 - χ u) * ∑ x, g x * χ x = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hχu
  · exact h

end MO503314
