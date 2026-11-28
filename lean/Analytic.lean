import Mathlib

/-!
# Analytic core for MO 503314

For an even primitive Dirichlet character `ψ ≠ 1` modulo `N`,
`∑ w, ψ⁻¹ w * log ‖1 - e(w)‖ ≠ 0` where `e = ZMod.stdAddChar`.
-/

open Complex Filter Topology Finset ZMod

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- Partial sums of a nontrivial Dirichlet character are bounded. -/
lemma norm_sum_range_le (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, ψ (i : ZMod N)‖ ≤ N := by
  have hper : ∀ k, ∑ i ∈ range (k * N), ψ (i : ZMod N) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have : ∑ x ∈ range N, ψ ((k * N + x : ℕ) : ZMod N) = ∑ x ∈ range N, ψ (x : ZMod N) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        push_cast
        simp
      rw [this]
      have h0 : ∑ a : ZMod N, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ
      rw [← h0]
      exact (Finset.sum_bij (fun (x : ℕ) _ => (x : ZMod N))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          simp only [Finset.mem_range] at ha hb
          exact (ZMod.natCast_eq_natCast_iff' a b N).1 hab |> fun h => by
            rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h)
        (fun b _ => ⟨b.val, by simpa using ZMod.val_lt b, by simp⟩)
        (fun _ _ => rfl))
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < N ∧ n = k * N + r :=
    ⟨n / N, n % N, Nat.mod_lt _ hNpos, by rw [mul_comm]; exact (Nat.div_add_mod n N).symm⟩
  rw [Finset.sum_range_add, hper, zero_add]
  calc ‖∑ x ∈ range r, ψ ((k * N + x : ℕ) : ZMod N)‖
      ≤ ∑ x ∈ range r, ‖ψ ((k * N + x : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ range r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact DirichletCharacter.norm_le_one ψ _
    _ = r := by simp
    _ ≤ N := by exact_mod_cast hr.le

/-- A nontrivial Dirichlet character vanishes at `0`. -/
lemma apply_zero_of_ne_one (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) : ψ 0 = 0 := by
  have hN : N ≠ 1 := by
    rintro rfl
    exact hψ (Subsingleton.elim _ _)
  have : ¬ IsUnit (0 : ZMod N) := by
    have : Fact (1 < N) := ⟨by have := NeZero.ne N; omega⟩
    exact not_isUnit_zero
  exact MulChar.map_nonunit ψ this

/-- The partial sums of `ψ n / n` converge. -/
lemma exists_tendsto_sum (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) :
    ∃ S : ℂ, Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S) := by
  set f : ℕ → ℝ := fun n ↦ 1 / (max n 1 : ℕ) with hf
  have hanti : Antitone f := by
    intro a b hab
    simp only [hf]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast max_le_max hab le_rfl)
  have h0 : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hf, max_eq_left hn]
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0
    (z := fun i ↦ ψ (i : ZMod N)) (b := N) (norm_sum_range_le ψ hψ)
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨S, hS.congr fun K ↦ Finset.sum_congr rfl fun n _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [apply_zero_of_ne_one ψ hψ]
  · have hn' : 1 ≤ n := hn
    simp only [hf, max_eq_left hn', smul_eq_mul, Complex.real_smul]
    push_cast
    ring

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

lemma norm_e (w : ZMod N) : ‖e w‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma e_neg (w : ZMod N) : e (-w) = (starRingEnd ℂ) (e w) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Gauss sums of primitive characters do not vanish. -/
lemma gaussSum_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    gaussSum χ e ≠ 0 := by
  intro h
  have hF : 𝓕 (χ : ZMod N → ℂ) = 0 := by
    funext k
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hχ, h, mul_zero]
    rfl
  have h0 : (χ : ZMod N → ℂ) = 0 := by
    have := (ZMod.dft (E := ℂ) (N := N)).injective (a₁ := (χ : ZMod N → ℂ)) (a₂ := 0)
    exact this (by rw [map_zero]; exact hF)
  have := congrFun h0 1
  simp at this

lemma isPrimitive_inv (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive at *
  rw [DirichletCharacter.conductor_inv]; exact hχ

/-- Twisted power-series identity. -/
lemma hasSum_twisted (ψ : DirichletCharacter ℂ N) (hψ : ψ.IsPrimitive) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ gaussSum ψ⁻¹ e * (ψ (n : ZMod N) / n * (r : ℂ) ^ n))
      (∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * e w))) := by
  have hw : ∀ w : ZMod N, HasSum (fun n : ℕ ↦ ψ⁻¹ w * (((r : ℂ) * e w) ^ n / n))
      (ψ⁻¹ w * (-log (1 - r * e w))) := by
    intro w
    refine (hasSum_taylorSeries_neg_log ?_).mul_left _
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have := hasSum_sum (s := Finset.univ) (fun w _ ↦ hw w)
  refine this.congr_fun ?_
  intro n
  have hg : ∑ w : ZMod N, ψ⁻¹ w * e w ^ n = ψ (n : ZMod N) * gaussSum ψ⁻¹ e := by
    have h1 := gaussSum_mulShift_of_isPrimitive e (isPrimitive_inv ψ hψ) (n : ZMod N)
    rw [inv_inv] at h1
    rw [← h1, gaussSum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  symm
  calc ∑ w : ZMod N, ψ⁻¹ w * (((r : ℂ) * e w) ^ n / n)
      = ((r : ℂ) ^ n / n) * ∑ w : ZMod N, ψ⁻¹ w * e w ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [mul_pow]; ring
    _ = _ := by rw [hg]; ring

lemma one_sub_e_mem_slitPlane (w : ZMod N) (hw : w ≠ 0) : 1 - e w ∈ slitPlane := by
  have hre : (e w).re ≤ 1 := by
    have := Complex.re_le_norm (e w); rw [norm_e] at this; exact this
  rcases lt_or_eq_of_le hre with h | h
  · left; simp only [sub_re, one_re]; linarith
  · right
    intro him
    apply hw
    have h1 : e w = 1 := by
      have hn := norm_e w
      have him' : (e w).im = 0 := by simpa using him
      apply Complex.ext <;> simp [h, him']
    have : e w = e 0 := by rw [h1, AddChar.map_zero_eq_one]
    exact ZMod.injective_stdAddChar this

/-- Limit of the twisted logarithm sum as `r → 1⁻`. -/
lemma tendsto_twisted_log (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) :
    Tendsto (fun r : ℝ ↦ ∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * e w))) (𝓝[<] 1)
      (𝓝 (∑ w : ZMod N, ψ⁻¹ w * (-log (1 - e w)))) := by
  refine tendsto_finset_sum _ fun w _ ↦ ?_
  by_cases hw : w = 0
  · subst hw
    have : ψ⁻¹ 0 = 0 := apply_zero_of_ne_one ψ⁻¹ (inv_ne_one.mpr hψ)
    simp [this]
  · refine Tendsto.const_mul _ (Tendsto.neg ?_)
    have hc : ContinuousAt (fun r : ℝ ↦ log (1 - (r : ℂ) * e w)) 1 := by
      refine ContinuousAt.clog ?_ (by simpa using one_sub_e_mem_slitPlane w hw)
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The arguments cancel for even characters. -/
lemma sum_log_eq (ψ : DirichletCharacter ℂ N) (hev : ψ.Even) :
    ∑ w : ZMod N, ψ⁻¹ w * log (1 - e w) = ∑ w : ZMod N, ψ⁻¹ w * (Real.log ‖1 - e w‖ : ℂ) := by
  have hev' : ∀ w, ψ⁻¹ (-w) = ψ⁻¹ w := by
    intro w
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hev.eval_neg]
  have harg : ∀ w : ZMod N, arg (1 - e (-w)) = - arg (1 - e w) := by
    intro w
    rw [e_neg, ← map_one (starRingEnd ℂ), ← map_sub, arg_conj]
    have : arg (1 - e w) ≠ Real.pi := by
      rw [Ne, arg_eq_pi_iff]
      intro h
      have := Complex.re_le_norm (e w); rw [norm_e] at this
      simp only [sub_re, one_re] at h; linarith [h.1]
    simp [this]
  have hsum : ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - e w) : ℂ) = 0 := by
    have h1 : ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - e w) : ℂ)
        = ∑ w : ZMod N, ψ⁻¹ (-w) * (arg (1 - e (-w)) : ℂ) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun w ↦ rfl)).symm
    have h2 : ∑ w : ZMod N, ψ⁻¹ (-w) * (arg (1 - e (-w)) : ℂ)
        = - ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - e w) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hev', harg]; push_cast; ring
    have := h1.trans h2
    linear_combination this / 2
  have hlog : ∀ z : ℂ, log z = (Real.log ‖z‖ : ℂ) + (arg z : ℂ) * I := fun z ↦ rfl
  simp only [hlog, mul_add, Finset.sum_add_distrib]
  rw [show ∑ w : ZMod N, ψ⁻¹ w * ((arg (1 - e w) : ℂ) * I)
      = (∑ w : ZMod N, ψ⁻¹ w * (arg (1 - e w) : ℂ)) * I by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_; ring]
  rw [hsum, zero_mul, add_zero]

/-- Core identity: `τ(ψ⁻¹) · S = - ∑ ψ⁻¹(w) log ‖1 - e w‖`, where `S = ∑ ψ(n)/n`. -/
lemma gauss_mul_S (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    (hev : ψ.Even) {S : ℂ}
    (hS : Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S)) :
    gaussSum ψ⁻¹ e * S = - ∑ w : ZMod N, ψ⁻¹ w * (Real.log ‖1 - e w‖ : ℂ) := by
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hS
  have h1 : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 S) :=
    habel.comp tendsto_map
  have h2 : Tendsto (fun r : ℝ ↦ gaussSum ψ⁻¹ e * ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (gaussSum ψ⁻¹ e * S)) := h1.const_mul _
  have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, gaussSum ψ⁻¹ e * ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n
      = ∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * e w)) := by
    have : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := by
      have : Set.Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [this] with r hr using hr.1
    filter_upwards [this, self_mem_nhdsWithin] with r hr0 hr1
    rw [← tsum_mul_left]
    exact (hasSum_twisted ψ hprim hr0.le hr1).tsum_eq
  have h4 := (h2.congr' h3)
  have h5 := tendsto_nhds_unique h4 (tendsto_twisted_log ψ hψ)
  rw [h5]
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [sum_log_eq ψ hev]

/-- Summation by parts. -/
lemma sum_mul_eq_by_parts (a : ℕ → ℂ) (w : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range K, a n * (w n : ℂ) = (w K : ℂ) * ∑ n ∈ range K, a n
      + ∑ j ∈ range K, ((w j - w (j + 1) : ℝ) : ℂ) * ∑ n ∈ range (j + 1), a n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j ↦ ((w j - w (j + 1) : ℝ) : ℂ) * _),
      Finset.sum_range_succ a K]
    push_cast
    ring

/-- An Abelian theorem for weighted sums. -/
lemma tendsto_tsum_weighted {ι : Type*} {l : Filter ι} (a : ℕ → ℂ) {S : ℂ}
    (hA : Tendsto (fun K ↦ ∑ n ∈ range K, a n) atTop (𝓝 S)) (w : ι → ℕ → ℝ)
    (hanti : ∀ᶠ i in l, Antitone (w i)) (hnn : ∀ᶠ i in l, ∀ n, 0 ≤ w i n)
    (hz : ∀ᶠ i in l, Tendsto (w i) atTop (𝓝 0)) (hpt : ∀ n, Tendsto (fun i ↦ w i n) l (𝓝 1))
    (hsumm : ∀ᶠ i in l, Summable (fun n ↦ a n * (w i n : ℂ))) :
    Tendsto (fun i ↦ ∑' n, a n * (w i n : ℂ)) l (𝓝 S) := by
  set A : ℕ → ℂ := fun K ↦ ∑ n ∈ range K, a n with hAdef
  obtain ⟨C, hC⟩ : ∃ C, ∀ K, ‖A K - S‖ ≤ C := by
    have hb : Bornology.IsBounded (Set.range fun K ↦ A K - S) :=
      Metric.isBounded_range_of_tendsto _ (by simpa using hA.sub_const S)
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact ⟨C, fun K ↦ hC _ ⟨K, rfl⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 8 with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ : ∃ J, ∀ K ≥ J, ‖A K - S‖ ≤ δ := by
    have := (Metric.tendsto_atTop.1 hA) δ hδpos
    obtain ⟨J, hJ⟩ := this
    exact ⟨J, fun K hK ↦ (by simpa [dist_eq_norm] using (hJ K hK).le)⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h0 := hpt 0
  have hJt := hpt J
  -- eventually: w 0 ≤ 2, |w 0 - 1| ‖S‖ ≤ δ, C (w 0 - w J) ≤ δ
  have e1 : ∀ᶠ i in l, w i 0 ≤ 2 := h0.eventually (ge_mem_nhds (by norm_num))
  have e2 : ∀ᶠ i in l, |w i 0 - 1| * ‖S‖ ≤ δ := by
    have : Tendsto (fun i ↦ |w i 0 - 1| * ‖S‖) l (𝓝 (|1 - 1| * ‖S‖)) :=
      ((h0.sub_const 1).abs).mul_const _
    simp only [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (ge_mem_nhds hδpos)
  have e3 : ∀ᶠ i in l, C * (w i 0 - w i J) ≤ δ := by
    have : Tendsto (fun i ↦ C * (w i 0 - w i J)) l (𝓝 (C * (1 - 1))) := (h0.sub hJt).const_mul _
    simp only [sub_self, mul_zero] at this
    exact this.eventually (ge_mem_nhds hδpos)
  filter_upwards [hanti, hnn, hz, hsumm, e1, e2, e3] with i hai hni hzi hsi h1 h2 h3
  -- bound on partial sums
  have hbound : ∀ K ≥ J, ‖∑ n ∈ range K, a n * (w i n : ℂ) - S‖ ≤ 6 * δ := by
    intro K hK
    have hR : ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * A (j + 1)
        = ((w i 0 - w i K : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S) := by
      have ht : ∑ j ∈ range K, (w i j - w i (j + 1)) = w i 0 - w i K := by
        rw [Finset.sum_range_sub' (fun j ↦ w i j)]
      have : ((w i 0 - w i K : ℝ) : ℂ) * S
          = ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * S := by
        rw [← Finset.sum_mul, ← ht]; push_cast; rfl
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [sum_mul_eq_by_parts, hR]
    have hexp : (w i K : ℂ) * A K + (((w i 0 - w i K : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)) - S
        = (w i K : ℂ) * (A K - S) + ((w i 0 - 1 : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S) := by
      push_cast; ring
    rw [hexp]
    have hwK : 0 ≤ w i K := hni K
    have hwK0 : w i K ≤ w i 0 := hai (Nat.zero_le K)
    have t1 : ‖(w i K : ℂ) * (A K - S)‖ ≤ 2 * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwK]
      exact mul_le_mul (hwK0.trans h1) (hJ K hK) (norm_nonneg _) (by norm_num)
    have t2 : ‖((w i 0 - 1 : ℝ) : ℂ) * S‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact h2
    have t3 : ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖ ≤ 3 * δ := by
      have hc : ∀ j, 0 ≤ w i j - w i (j + 1) := fun j ↦ sub_nonneg.2 (hai (Nat.le_succ j))
      calc ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖
          ≤ ∑ j ∈ range K, (w i j - w i (j + 1)) * ‖A (j + 1) - S‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc j)]
        _ ≤ ∑ j ∈ range K, ((w i j - w i (j + 1)) * (if j < J then C else 0)
              + (w i j - w i (j + 1)) * δ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hc j)
            split_ifs with hj
            · linarith [hC (j + 1)]
            · simp only [zero_add]; exact hJ _ (by omega)
        _ = C * (w i 0 - w i J) + δ * (w i 0 - w i K) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · have hsplit : ∑ j ∈ range K, (w i j - w i (j + 1)) * (if j < J then C else 0)
                  = ∑ j ∈ range J, (w i j - w i (j + 1)) * C := by
                rw [← Finset.sum_range_add_sum_Ico _ hK]
                have : ∑ j ∈ Finset.Ico J K, (w i j - w i (j + 1)) * (if j < J then C else 0) = 0 :=
                  Finset.sum_eq_zero fun j hj ↦ by
                    simp only [Finset.mem_Ico] at hj; simp [show ¬ j < J by omega]
                rw [this, add_zero]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                simp only [Finset.mem_range] at hj; simp [hj]
              rw [hsplit, ← Finset.sum_mul, Finset.sum_range_sub' (fun j ↦ w i j), mul_comm]
            · rw [← Finset.sum_mul, Finset.sum_range_sub' (fun j ↦ w i j), mul_comm]
        _ ≤ δ + δ * 2 := by
            have : δ * (w i 0 - w i K) ≤ δ * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hδpos.le
            linarith
        _ = 3 * δ := by ring
    calc _ ≤ ‖(w i K : ℂ) * (A K - S) + ((w i 0 - 1 : ℝ) : ℂ) * S‖
          + ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖ := norm_add_le _ _
      _ ≤ (2 * δ + δ) + 3 * δ := add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
      _ = 6 * δ := by ring
  have hlim := hsi.hasSum.tendsto_sum_nat
  have : ‖∑' n, a n * (w i n : ℂ) - S‖ ≤ 6 * δ := by
    have ht : Tendsto (fun K ↦ ‖∑ n ∈ range K, a n * (w i n : ℂ) - S‖) atTop
        (𝓝 ‖∑' n, a n * (w i n : ℂ) - S‖) := (hlim.sub_const S).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨J, hbound⟩)
  rw [dist_eq_norm]
  calc _ ≤ 6 * δ := this
    _ < ε := by rw [hδ]; linarith

lemma term_succ_eq (ψ : DirichletCharacter ℂ N) {ε : ℝ} (n : ℕ) :
    LSeries.term (fun k ↦ ψ k) (1 + ε) (n + 1)
      = ψ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℕ) : ℂ) * ((((n : ℝ) + 1) ^ (-ε) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  have hx : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [cpow_add _ _ hx, cpow_one]
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hpos, Complex.ofReal_inv, Complex.ofReal_cpow hpos]
  push_cast
  field_simp

/-- The value `L(1, ψ)` is the (conditionally convergent) sum `∑ ψ(n)/n`. -/
lemma LFunction_one_eq (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) {S : ℂ}
    (hS : Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S)) :
    ψ.LFunction 1 = S := by
  set a : ℕ → ℂ := fun n ↦ ψ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℕ) : ℂ) with ha
  have hA : Tendsto (fun K ↦ ∑ n ∈ range K, a n) atTop (𝓝 S) := by
    have := (tendsto_add_atTop_iff_nat 1).2 hS
    refine this.congr fun K ↦ ?_
    rw [Finset.sum_range_succ']
    simp [ha]
  set w : ℝ → ℕ → ℝ := fun ε n ↦ ((n : ℝ) + 1) ^ (-ε) with hw
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hanti : ∀ᶠ ε in 𝓝[>] (0:ℝ), Antitone (w ε) := by
    filter_upwards [hpos] with ε hε
    intro m n hmn
    simp only [hw]
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmn' (by linarith)
  have hnn : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ n, 0 ≤ w ε n :=
    Filter.Eventually.of_forall fun ε n ↦ by simp only [hw]; positivity
  have hz : ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (w ε) atTop (𝓝 0) := by
    filter_upwards [hpos] with ε hε
    have h1 := tendsto_rpow_neg_atTop hε
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact h1.comp h2
  have hpt : ∀ n, Tendsto (fun ε ↦ w ε n) (𝓝[>] 0) (𝓝 1) := by
    intro n
    have hc : ContinuousAt (fun ε : ℝ ↦ ((n : ℝ) + 1) ^ (-ε)) 0 := by
      refine ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by positivity))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa [hw] using this
  have hsumm : ∀ᶠ ε in 𝓝[>] (0:ℝ), Summable (fun n ↦ a n * (w ε n : ℂ)) := by
    filter_upwards [hpos] with ε hε
    have hs : LSeriesSummable (fun k ↦ ψ k) (1 + ε) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re ψ (by simp; linarith)
    have := (summable_nat_add_iff 1).2 hs
    refine this.congr fun n ↦ ?_
    rw [term_succ_eq]
  have hmain := tendsto_tsum_weighted a hA w hanti hnn hz hpt hsumm
  have heq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∑' n, a n * (w ε n : ℂ) = ψ.LFunction (1 + ε) := by
    filter_upwards [hpos] with ε hε
    rw [DirichletCharacter.LFunction_eq_LSeries ψ (by simp; linarith), LSeries,
      (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ (s := 1 + ε) (by simp; linarith)).tsum_eq_zero_add,
      LSeries.term_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [term_succ_eq]
  have hcont : Tendsto (fun ε : ℝ ↦ ψ.LFunction (1 + ε)) (𝓝[>] 0) (𝓝 (ψ.LFunction 1)) := by
    have hc : Continuous ψ.LFunction := (DirichletCharacter.differentiable_LFunction hψ).continuous
    have : Tendsto (fun ε : ℝ ↦ (1 : ℂ) + ε) (𝓝[>] 0) (𝓝 1) := by
      have hc1 : Continuous (fun ε : ℝ ↦ (1 : ℂ) + ε) := by fun_prop
      have h := hc1.tendsto (0 : ℝ)
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    exact (hc.tendsto 1).comp this
  exact tendsto_nhds_unique (hcont.congr' (heq.mono fun ε h ↦ h.symm)) hmain

/-- **Analytic core.** For an even primitive Dirichlet character `ψ ≠ 1`,
`∑_w ψ⁻¹(w) log ‖1 - e(w)‖ ≠ 0`. -/
theorem sum_inv_mul_log_ne_zero (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (hprim : ψ.IsPrimitive) (hev : ψ.Even) :
    ∑ w : ZMod N, ψ⁻¹ w * (Real.log ‖1 - e w‖ : ℂ) ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_tendsto_sum ψ hψ
  have h1 := gauss_mul_S ψ hψ hprim hev hS
  have h2 : S ≠ 0 := by
    rw [← LFunction_one_eq ψ hψ hS]; exact DirichletCharacter.LFunction_apply_one_ne_zero hψ
  have h3 := gaussSum_ne_zero ψ⁻¹ (isPrimitive_inv ψ hprim)
  intro h
  rw [h, neg_zero] at h1
  exact mul_ne_zero h3 h2 h1

end MO503314

