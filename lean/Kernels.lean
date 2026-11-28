import Mathlib
import TwoC
import Lemma3

/-!
# Lemma 2(b) for MO 503314: kernels

For a prime `q ∣ N` (`N` squarefree, not prime), the orders of `ρ₁, ρ₂` modulo `N/q` agree
(norm computation and unique factorization), and when they are `< d` the two kernels share an
element `t ≠ 1`, `t ≡ 1 (mod N/q)` (all `m`-th roots of unity in `ZMod q` are hit).
-/

open Complex Finset

namespace MO503314

/-! ## Reindexing sums over `range d` -/

lemma sum_range_comp_of_injOn {d : ℕ} (f : ℕ → ℕ) (hf : ∀ u < d, f u < d)
    (hinj : ∀ u < d, ∀ v < d, f u = f v → u = v) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g (f u) = ∑ u ∈ range d, g u := by
  have hinj' : Set.InjOn f ↑(range d) := by
    intro u hu v hv h
    simp only [Finset.coe_range, Set.mem_Iio] at hu hv
    exact hinj u hu v hv h
  have himg : (range d).image f = range d := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hf u (Finset.mem_range.1 hu))
    · rw [Finset.card_image_of_injOn hinj']
  rw [← Finset.sum_image (f := g) hinj', himg]

lemma sum_range_mul_mod {d c : ℕ} (hc : Nat.Coprime c d) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g ((c * u) % d) = ∑ u ∈ range d, g u := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine sum_range_comp_of_injOn (fun u ↦ (c * u) % d) (fun u _ ↦ Nat.mod_lt _ hd) ?_ g
  intro u hu v hv huv
  have h1 : c * u ≡ c * v [MOD d] := huv
  have h2 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hu hv

lemma sum_range_add_mod {d : ℕ} (j : ℕ) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g ((u + j) % d) = ∑ u ∈ range d, g u := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine sum_range_comp_of_injOn (fun u ↦ (u + j) % d) (fun u _ ↦ Nat.mod_lt _ hd) ?_ g
  intro u hu v hv huv
  have h1 : u + j ≡ v + j [MOD d] := huv
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' j h1) hu hv

variable {N : ℕ} [NeZero N]

lemma pow_mod_ord {M : Type*} [Monoid M] {ρ : M} {d : ℕ} (ho : orderOf ρ = d) (n : ℕ) :
    ρ ^ (n % d) = ρ ^ n := by
  rw [← ho, _root_.pow_mod_orderOf]

/-- `ind` is invariant under multiplication by powers of `ρ`. -/
lemma ind_mul_pow {ρ : ZMod N} {d : ℕ} (ho : orderOf ρ = d) (hu : IsUnit ρ) (j : ℕ) (x : ZMod N) :
    ind d ρ (ρ ^ j * x) = ind d ρ x := by
  simp only [ind]
  rw [← sum_range_add_mod (d := d) j]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pow_mod_ord ho, pow_add]
  have hj : IsUnit (ρ ^ j) := hu.pow j
  have h1 : (ρ ^ u * ρ ^ j = ρ ^ j * x) ↔ (ρ ^ u = x) := by
    rw [mul_comm (ρ ^ u)]; exact hj.mul_right_inj
  have h2 : (-(ρ ^ u * ρ ^ j) = ρ ^ j * x) ↔ (-ρ ^ u = x) := by
    rw [show -(ρ ^ u * ρ ^ j) = ρ ^ j * -ρ ^ u by ring]; exact hj.mul_right_inj
  simp only [h1, h2]

/-- Counting with a divisibility filter is unchanged under `ρ ↦ ρ^c`, `c` prime to `d`. -/
lemma sum_filter_pow_eq {M : Type*} [Monoid M] {ρ₁ ρ₂ : M} {d c e : ℕ} (hd : 0 < d)
    (ho₁ : orderOf ρ₁ = d) (ho₂ : orderOf ρ₂ = d) (hc : ρ₁ ^ c = ρ₂) (he : e ∣ d) (Φ : M → ℂ) :
    ∑ u ∈ range d, (if e ∣ u then Φ (ρ₂ ^ u) else 0) =
      ∑ u ∈ range d, (if e ∣ u then Φ (ρ₁ ^ u) else 0) := by
  have hcop : Nat.Coprime c d := by
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [pow_zero] at hc
      rw [← hc, orderOf_one] at ho₂
      rw [← ho₂]; exact Nat.coprime_one_right 0
    have h := orderOf_pow' ρ₁ hc0.ne'
    rw [hc, ho₁, ho₂] at h
    have hpos : 0 < Nat.gcd d c := Nat.gcd_pos_of_pos_left c hd
    have : Nat.gcd d c = 1 := by
      by_contra hne
      have h2 : d / Nat.gcd d c < d := Nat.div_lt_self hd (by omega)
      omega
    rw [Nat.Coprime, Nat.gcd_comm]; exact this
  conv_rhs => rw [← sum_range_mul_mod hcop]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hdiv : e ∣ (c * u) % d ↔ e ∣ u := by
    rw [Nat.dvd_mod_iff he]
    constructor
    · intro h
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.coprime_dvd_right he hcop).symm h
    · intro h; exact Dvd.dvd.mul_left h c
  rw [pow_mod_ord ho₁, pow_mul, hc]
  simp only [hdiv]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-! ## CRT and additive orders -/

lemma eq_of_cast_eq {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) (hsq : ¬ q * q ∣ N) {x y : ZMod N}
    (h1 : (ZMod.cast x : ZMod q) = ZMod.cast y) (h2 : (ZMod.cast x : ZMod (N / q)) = ZMod.cast y) :
    x = y := by
  rw [← sub_eq_zero]
  have hd : N / q ∣ N := Nat.div_dvd_of_dvd hqN
  have a1 : (ZMod.cast (x - y) : ZMod q) = 0 := by rw [ZMod.cast_sub hqN, h1, sub_self]
  have a2 : (ZMod.cast (x - y) : ZMod (N / q)) = 0 := by rw [ZMod.cast_sub hd, h2, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at a1 a2
  have hcop : Nat.Coprime q (N / q) := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h; apply hsq
    have := Nat.mul_dvd_mul_left q h
    rwa [Nat.mul_div_cancel' hqN] at this
  have h3 := hcop.mul_dvd_of_dvd_of_dvd a1 a2
  rw [Nat.mul_div_cancel' hqN] at h3
  have := Nat.eq_zero_of_dvd_of_lt h3 (ZMod.val_lt _)
  exact (ZMod.val_eq_zero _).1 this

lemma addOrderOf_eq_iff {a : ZMod N} (ha : a ≠ 0) {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) :
    addOrderOf a = q ↔ (ZMod.cast a : ZMod (N / q)) = 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [addOrderOf_eq_prime_iff, cast_eq_zero_iff_dvd_val, nsmul_eq_mul]
  have hiff : (q : ZMod N) * a = 0 ↔ N / q ∣ a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact nat_dvd_mul_iff_div hq.pos hqN
  rw [hiff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha⟩⟩

lemma addOrderOf_dvd_N (a : ZMod N) : addOrderOf a ∣ N :=
  addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

/-- `ρ^u ≠ -1` when `ρ^d = 1`, `d` odd. -/
lemma pow_ne_neg_one' {n : ℕ} {ρ : ZMod n} {d : ℕ} (hd : Odd d) (hρ : ρ ^ d = 1) (hn : 2 < n)
    (u : ℕ) : ρ ^ u ≠ -1 := by
  intro h
  have h1 : (ρ ^ u) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [h, hd.neg_one_pow] at h1
  haveI : Fact (2 < n) := ⟨hn⟩
  exact ZMod.neg_one_ne_one h1

/-- Kernel sizes. -/
noncomputable def kap (N q : ℕ) [NeZero N] : ℝ :=
  if h : q ∣ N then (Fintype.card (ZMod.unitsMap h).ker : ℝ) else 0

lemma kap_pos {q : ℕ} (h : q ∣ N) : 0 < kap N q := by
  rw [kap, dif_pos h]; exact_mod_cast Fintype.card_pos

/-- The unit-sum of `log ‖1 - e(k a)‖` for `a ≠ 0`. -/
lemma sum_units_log (hsq : Squarefree N) {a : ZMod N} (ha : a ≠ 0) :
    ∑ k : (ZMod N)ˣ, Real.log ‖1 - e (k * a)‖ =
      ∑ q ∈ N.primeFactors, if addOrderOf a = q then kap N q * Real.log q else 0 := by
  have hdvd := addOrderOf_dvd_N a
  have ho1 : addOrderOf a ≠ 1 := fun h ↦ ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have ho0 : 0 < addOrderOf a := addOrderOf_pos a
  rw [sum_log_units a ha rfl hdvd, log_norm_cyclotomic_one (hsq.squarefree_of_dvd hdvd) (by omega)]
  rw [Finset.sum_ite_eq]
  split_ifs with hp hm hm
  · rw [kap, dif_pos hdvd]
  · exact absurd (Nat.mem_primeFactors.2 ⟨hp, hdvd, NeZero.ne N⟩) hm
  · exact absurd (Nat.prime_of_mem_primeFactors hm) hp
  · rw [mul_zero]

/-- The total norm: sum over units of `log PP`. -/
lemma sum_log_PP (hsq : Squarefree N) (hN2 : 2 < N) (hNp : ¬ N.Prime) (hodd : Odd N)
    {ρ : ZMod N} {d : ℕ} (hd : Odd d) (ho : orderOf ρ = d) :
    ∑ k : (ZMod N)ˣ, Real.log (PP d ρ k) = ∑ q ∈ N.primeFactors, kap N q * Real.log q *
      ((Icc 1 (d - 1)).filter fun u ↦ (ZMod.cast ρ : ZMod (N / q)) ^ u = 1).card := by
  simp only [log_PP hd ho hN2 (Units.isUnit _)]
  rw [Finset.sum_comm]
  have hρ1 : ∀ u ∈ Icc 1 (d - 1), ρ ^ u - 1 ≠ 0 := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [sub_ne_zero]
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [ho]; omega)
  have hρ2 : ∀ u, -ρ ^ u - 1 ≠ 0 := by
    intro u h
    apply pow_ne_neg_one hd ho hN2 u
    rw [← neg_neg (ρ ^ u), sub_eq_zero.1 h]
  have hneg : ∀ u, ∑ q ∈ N.primeFactors,
      (if addOrderOf (-ρ ^ u - 1) = q then kap N q * Real.log q else 0) = 0 := by
    intro u
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [if_neg]
    intro hoq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqN := Nat.dvd_of_mem_primeFactors hq
    rw [addOrderOf_eq_iff (hρ2 u) hqp hqN] at hoq
    have hdN : N / q ∣ N := Nat.div_dvd_of_dvd hqN
    rw [ZMod.cast_sub hdN, ZMod.cast_neg hdN, ZMod.cast_one hdN, sub_eq_zero] at hoq
    have hn2 : 2 < N / q := by
      have h1 : N / q ≠ 1 := by
        intro h1
        apply hNp
        have := Nat.div_mul_cancel hqN
        rw [h1, one_mul] at this
        rw [← this]; exact hqp
      have h0 : N / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hqN) hqp.pos).ne'
      have h2 : N / q ≠ 2 := by
        intro h2
        have : 2 ∣ N := h2 ▸ hdN
        exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
      have h3 : 2 ≤ N / q := (Nat.two_le_iff _).2 ⟨h0, h1⟩
      exact lt_of_le_of_ne h3 (Ne.symm h2)
    have hpow : (ZMod.cast ρ : ZMod (N / q)) ^ d = 1 := by
      rw [← ZMod.cast_pow hdN, ← ho, pow_orderOf_eq_one, ZMod.cast_one hdN]
    rw [ZMod.cast_pow hdN, neg_eq_iff_eq_neg] at hoq
    exact pow_ne_neg_one' hd hpow hn2 u hoq
  calc ∑ u ∈ Icc 1 (d - 1), ∑ k : (ZMod N)ˣ,
        (Real.log ‖1 - e (k * (ρ ^ u - 1))‖ + Real.log ‖1 - e (k * (-ρ ^ u - 1))‖)
      = ∑ u ∈ Icc 1 (d - 1), ∑ q ∈ N.primeFactors,
          (if addOrderOf (ρ ^ u - 1) = q then kap N q * Real.log q else 0) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.sum_add_distrib, sum_units_log hsq (hρ1 u hu), sum_units_log hsq (hρ2 u),
          hneg u, add_zero]
    _ = ∑ q ∈ N.primeFactors, ∑ u ∈ Icc 1 (d - 1),
          (if addOrderOf (ρ ^ u - 1) = q then kap N q * Real.log q else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqN := Nat.dvd_of_mem_primeFactors hq
        have hdN : N / q ∣ N := Nat.div_dvd_of_dvd hqN
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hc : addOrderOf (ρ ^ u - 1) = q ↔ (ZMod.cast ρ : ZMod (N / q)) ^ u = 1 := by
          rw [addOrderOf_eq_iff (hρ1 u hu) hqp hqN, ZMod.cast_sub hdN, ZMod.cast_pow hdN,
            ZMod.cast_one hdN, sub_eq_zero]
        rw [if_congr hc rfl rfl]
        split_ifs <;> simp


/-! ## Unique factorization and equal orders -/

lemma eq_of_sum_mul_log_eq (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (a b : ℕ → ℕ)
    (h : ∑ q ∈ S, (a q : ℝ) * Real.log q = ∑ q ∈ S, (b q : ℝ) * Real.log q) :
    ∀ q ∈ S, a q = b q := by
  have hprod : ∀ c : ℕ → ℕ, ∑ q ∈ S, (c q : ℝ) * Real.log q = Real.log ((∏ q ∈ S, q ^ c q : ℕ) : ℝ) := by
    intro c
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      exact_mod_cast pow_ne_zero _ (hS q hq).ne_zero
  rw [hprod, hprod] at h
  have hpos : ∀ c : ℕ → ℕ, (0 : ℝ) < ((∏ q ∈ S, q ^ c q : ℕ) : ℝ) := by
    intro c
    exact_mod_cast Finset.prod_pos fun q hq ↦ pow_pos (hS q hq).pos _
  have h2 := Real.log_injOn_pos (Set.mem_Ioi.2 (hpos a)) (Set.mem_Ioi.2 (hpos b)) h
  have h3 : (∏ q ∈ S, q ^ a q : ℕ) = ∏ q ∈ S, q ^ b q := by exact_mod_cast h2
  have hfact : ∀ c : ℕ → ℕ, ∀ q ∈ S, (∏ p ∈ S, p ^ c p).factorization q = c q := by
    intro c q hq
    rw [Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero), Finset.sum_apply']
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(hS p hp).factorization_pow])]
    simp [Finsupp.single_apply, hq]
  intro q hq
  rw [← hfact a q hq, ← hfact b q hq, h3]

lemma div_sub_one_eq {d f : ℕ} (hf : f ∣ d) (hf0 : 0 < f) (hd : 0 < d) :
    (d - 1) / f = d / f - 1 := by
  obtain ⟨m, rfl⟩ := hf
  have hm : 0 < m := Nat.pos_of_mul_pos_left hd
  rw [Nat.mul_div_cancel_left _ hf0]
  apply Nat.div_eq_of_lt_le
  · have : f * (m - 1) + f = f * m := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [mul_comm (m - 1) f]
    omega
  · have : (m - 1 + 1) * f = f * m := by rw [Nat.sub_add_cancel hm, mul_comm]
    omega

lemma card_filter_pow_eq_one {n : ℕ} {σ : ZMod n} {d : ℕ} (hd : 0 < d) (hσ : σ ^ d = 1) :
    ((Icc 1 (d - 1)).filter fun u ↦ σ ^ u = 1).card = d / orderOf σ - 1 := by
  have hdvd : orderOf σ ∣ d := orderOf_dvd_of_pow_eq_one hσ
  have hpos : 0 < orderOf σ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hσ⟩).orderOf_pos
  have hIcc : Icc 1 (d - 1) = Ioc 0 (d - 1) := by ext u; simp; omega
  rw [hIcc]
  simp only [← orderOf_dvd_iff_pow_eq_one]
  rw [Nat.Ioc_filter_dvd_card_eq_div, div_sub_one_eq hdvd hpos hd]

/-- **Lemma 2(b)**: equal orders modulo `N/q`. -/
theorem orderOf_cast_eq (hsq : Squarefree N) (hN2 : 2 < N) (hNp : ¬ N.Prime) (hodd : Odd N)
    {d : ℕ} {r₁ r₂ : ℤ} (hd : Odd d) (h : Hyp N d r₁ r₂)
    (ho₁ : orderOf (r₁ : ZMod N) = d) (ho₂ : orderOf (r₂ : ZMod N) = d)
    {q : ℕ} (hq : q ∈ N.primeFactors) :
    orderOf (ZMod.cast (r₁ : ZMod N) : ZMod (N / q)) = orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) := by
  have hS := sum_log_PP hsq hN2 hNp hodd hd ho₁
  have hS2 := sum_log_PP hsq hN2 hNp hodd hd ho₂
  have heq : ∑ k : (ZMod N)ˣ, Real.log (PP d (r₁ : ZMod N) k)
      = ∑ k : (ZMod N)ˣ, Real.log (PP d (r₂ : ZMod N) k) := by
    simp only [PP_eq h]
  rw [hS, hS2] at heq
  -- write kap as a natural number
  have hkap : ∀ q' ∈ N.primeFactors, ∃ κ : ℕ, 0 < κ ∧ kap N q' = κ := by
    intro q' hq'
    refine ⟨Fintype.card (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hq')).ker, Fintype.card_pos, ?_⟩
    rw [kap, dif_pos]
  choose! κ hκ0 hκ using hkap
  have heq' : ∑ q' ∈ N.primeFactors, ((κ q' * ((Icc 1 (d - 1)).filter fun u ↦
        (ZMod.cast (r₁ : ZMod N) : ZMod (N / q')) ^ u = 1).card : ℕ) : ℝ) * Real.log q'
      = ∑ q' ∈ N.primeFactors, ((κ q' * ((Icc 1 (d - 1)).filter fun u ↦
        (ZMod.cast (r₂ : ZMod N) : ZMod (N / q')) ^ u = 1).card : ℕ) : ℝ) * Real.log q' := by
    convert heq using 2 <;> rename_i q' hq' <;> rw [hκ q' hq'] <;> push_cast <;> ring
  have h1 := eq_of_sum_mul_log_eq _ (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _ _ heq' q hq
  have h2 := Nat.eq_of_mul_eq_mul_left (hκ0 q hq) h1
  have hdN : N / q ∣ N := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  have hp1 : (ZMod.cast (r₁ : ZMod N) : ZMod (N / q)) ^ d = 1 := by
    rw [← ZMod.cast_pow hdN, ← ho₁, pow_orderOf_eq_one, ZMod.cast_one hdN]
  have hp2 : (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) ^ d = 1 := by
    rw [← ZMod.cast_pow hdN, ← ho₂, pow_orderOf_eq_one, ZMod.cast_one hdN]
  rw [card_filter_pow_eq_one hd.pos hp1, card_filter_pow_eq_one hd.pos hp2] at h2
  have hd1 := orderOf_dvd_of_pow_eq_one hp1
  have hd2 := orderOf_dvd_of_pow_eq_one hp2
  have hm1 : 0 < d / orderOf (ZMod.cast (r₁ : ZMod N) : ZMod (N / q)) :=
    Nat.div_pos (Nat.le_of_dvd hd.pos hd1) (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp1⟩).orderOf_pos
  have hm2 : 0 < d / orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) :=
    Nat.div_pos (Nat.le_of_dvd hd.pos hd2) (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp2⟩).orderOf_pos
  have h3 : d / orderOf (ZMod.cast (r₁ : ZMod N) : ZMod (N / q))
      = d / orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) := by omega
  have e1 := Nat.div_mul_cancel hd1
  have e2 := Nat.div_mul_cancel hd2
  have h4 : d / orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) *
      orderOf (ZMod.cast (r₁ : ZMod N) : ZMod (N / q)) =
      d / orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) *
      orderOf (ZMod.cast (r₂ : ZMod N) : ZMod (N / q)) := by
    rw [← h3, e1, h3, e2]
  exact Nat.eq_of_mul_eq_mul_left hm2 h4


/-! ## A common kernel element -/

lemma card_nthRootsFinset_le (m : ℕ) {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    (Polynomial.nthRootsFinset m a).card ≤ m := by
  classical
  unfold Polynomial.nthRootsFinset
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

lemma sub_one_eq_nn_mul {q : ℕ} (hq : q ∣ N) {t : ZMod N}
    (ht : (ZMod.cast t : ZMod (N / q)) = 1) : ∃ a : ZMod N, t = 1 + nn N q * a := by
  have hdN : N / q ∣ N := Nat.div_dvd_of_dvd hq
  have h0 : (ZMod.cast (t - 1) : ZMod (N / q)) = 0 := by
    rw [ZMod.cast_sub hdN, ht, ZMod.cast_one hdN, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at h0
  obtain ⟨c, hc⟩ := h0
  refine ⟨(c : ZMod N), ?_⟩
  have : t - 1 = ((t - 1).val : ZMod N) := (ZMod.natCast_zmod_val _).symm
  rw [hc, Nat.cast_mul] at this
  rw [nn, ← this]; ring

theorem common_kernel_elt (hsq : Squarefree N) {d : ℕ} (hd : Odd d) {ρ₁ ρ₂ : ZMod N}
    (ho₁ : orderOf ρ₁ = d) (ho₂ : orderOf ρ₂ = d) (hu₁ : IsUnit ρ₁) {q : ℕ}
    (hq : q ∈ N.primeFactors)
    (he : orderOf (ZMod.cast ρ₁ : ZMod (N / q)) = orderOf (ZMod.cast ρ₂ : ZMod (N / q)))
    (hlt : orderOf (ZMod.cast ρ₁ : ZMod (N / q)) < d) :
    (∃ j, ρ₂ ^ j = ρ₁ ^ orderOf (ZMod.cast ρ₁ : ZMod (N / q))) ∧
      GoodMult q (ρ₁ ^ orderOf (ZMod.cast ρ₁ : ZMod (N / q))) := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have hqsq : ¬ q * q ∣ N := fun h ↦ hqp.one_lt.ne' (Nat.isUnit_iff.1 (hsq q h))
  haveI : Fact q.Prime := ⟨hqp⟩
  have hdN : N / q ∣ N := Nat.div_dvd_of_dvd hqN
  set E := orderOf (ZMod.cast ρ₁ : ZMod (N / q)) with hE
  have hp1 : (ZMod.cast ρ₁ : ZMod (N / q)) ^ d = 1 := by
    rw [← ZMod.cast_pow hdN, ← ho₁, pow_orderOf_eq_one, ZMod.cast_one hdN]
  have hEd : E ∣ d := orderOf_dvd_of_pow_eq_one hp1
  have hE0 : 0 < E := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp1⟩).orderOf_pos
  obtain ⟨m, hm⟩ := hEd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; exact absurd hm hd.pos.ne'
    · exact h
  have hcast1 : (ZMod.cast (ρ₁ ^ E) : ZMod (N / q)) = 1 := by
    rw [ZMod.cast_pow hdN, hE, pow_orderOf_eq_one]
  refine ⟨?_, ?_⟩
  · -- the roots argument in `ZMod q`
    have hcast2 : ∀ j, (ZMod.cast (ρ₂ ^ (E * j)) : ZMod (N / q)) = 1 := by
      intro j
      rw [ZMod.cast_pow hdN, pow_mul, he, pow_orderOf_eq_one, one_pow]
    set S := (range m).image (fun j ↦ (ZMod.cast (ρ₂ ^ (E * j)) : ZMod q)) with hS
    have hsub : S ⊆ Polynomial.nthRootsFinset m (1 : ZMod q) := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hm0, ← ZMod.cast_pow hqN, ← pow_mul,
        show E * j * m = d * j by rw [hm]; ring, pow_mul, ← ho₂, pow_orderOf_eq_one, one_pow,
        ZMod.cast_one hqN]
    have hinj : Set.InjOn (fun j ↦ (ZMod.cast (ρ₂ ^ (E * j)) : ZMod q)) ↑(range m) := by
      intro j hj j' hj' hjj
      simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
      have h1 := eq_of_cast_eq hqp hqN hqsq hjj (by rw [hcast2, hcast2])
      have hfin : IsOfFinOrder ρ₂ := isOfFinOrder_iff_pow_eq_one.2
        ⟨d, hd.pos, by rw [← ho₂, pow_orderOf_eq_one]⟩
      rw [hfin.pow_inj_mod, ho₂, hm] at h1
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.mul_left_cancel' hE0.ne' h1) hj hj'
    have hcard : (Polynomial.nthRootsFinset m (1 : ZMod q)).card ≤ S.card := by
      rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
      exact card_nthRootsFinset_le m 1
    have hSeq := Finset.eq_of_subset_of_card_le hsub hcard
    have hmem : (ZMod.cast (ρ₁ ^ E) : ZMod q) ∈ Polynomial.nthRootsFinset m (1 : ZMod q) := by
      rw [Polynomial.mem_nthRootsFinset hm0, ← ZMod.cast_pow hqN, ← pow_mul, ← hm, ← ho₁,
        pow_orderOf_eq_one, ZMod.cast_one hqN]
    rw [← hSeq] at hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
    exact ⟨E * j, eq_of_cast_eq hqp hqN hqsq hj (by rw [hcast2, hcast1])⟩
  · refine ⟨hu₁.pow E, ?_, ?_, sub_one_eq_nn_mul hqN hcast1⟩
    · exact pow_ne_one_of_lt_orderOf hE0.ne' (by rw [ho₁]; exact hlt)
    · intro h
      rw [← pow_mul] at h
      have h1 := orderOf_dvd_of_pow_eq_one h
      rw [ho₁] at h1
      have h2 : d ∣ E := Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_right.2 hd) h1
      exact absurd (Nat.le_of_dvd hE0 h2) (not_le.2 hlt)

end MO503314
