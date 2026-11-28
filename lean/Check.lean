import Mathlib
import Main

open Complex Real

/-- MathOverflow 503314 (draft statement): with `ξ = exp(2πi/m)`, if `d` is odd, `r₁, r₂` have order exactly `d`
mod `m`, `gcd(rᵢ - 1, m) = 1`, `gcd(m, d) = 1`, and the product identity holds for every `k`, then `r₁^c ≡ r₂ (mod m)`
for some `c`. -/
theorem mo503314_check (m d : ℕ) (hm : 0 < m) (hd : Odd d) (hmd : Nat.Coprime m d) (r₁ r₂ : ℤ)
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
  exact mo503314 m d hm hd hmd r₁ r₂ ho₁ ho₂ hg₁ hg₂ hstar

#print axioms mo503314_check
