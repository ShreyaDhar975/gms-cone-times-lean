import GMSConeTimes.MissingMeander2Edge

/-!
# Lemma `prop-bm-meander`, existence half: passing to the limit

Abstract limit arguments. `Λ k → M̂` weakly (against every bounded continuous function):
* `gmsm_pos_of_unif`: a boundary estimate for `Λ k`, uniform in `k`, gives condition 1 for `M̂`;
* `gmsm_markov_limit`: if the Markov identity holds for `Λ k` (eventually), the kernel `Q` is
  continuous at paths whose time-`(−ζ)` value is in the open quadrant, and the boundary estimate
  holds at time `−ζ`, then the Markov identity holds for `M̂`. This uses a continuous cutoff
  `χ_δ` that vanishes near the boundary.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- A bounded continuous function from a continuous bounded function. -/
def gmsm_mkB (g : PathT → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * C) fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have := abs_sub (g x) (g y)
    linarith [hC x, hC y]

@[simp] lemma gmsm_mkB_apply (g : PathT → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C)
    (x : PathT) : gmsm_mkB g hg C hC x = g x := rfl

lemma gmsm_int_of_bound {μ : Measure PathT} [IsFiniteMeasure μ] {g : PathT → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma gmsm_integral_ind (μ : Measure PathT) {A : Set PathT} (hA : MeasurableSet A) :
    ∫ γ, A.indicator (fun _ => (1 : ℝ)) γ ∂μ = μ.real A := by
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]

lemma gmsm_clamp_mem (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma gmsm_abs_clamp (x : ℝ) : |max 0 (min 1 x)| ≤ 1 := by
  rw [abs_of_nonneg (gmsm_clamp_mem x).1]; exact (gmsm_clamp_mem x).2

variable {Λ : ℕ → Measure PathT} [hΛ : ∀ k, IsProbabilityMeasure (Λ k)] {Mhat : Measure PathT}
  [IsProbabilityMeasure Mhat]

/-- **Condition 1 in the limit.** -/
lemma gmsm_pos_of_unif
    (hconv : ∀ G : PathT →ᵇ ℝ, Tendsto (fun k => ∫ γ, G γ ∂(Λ k)) atTop (𝓝 (∫ γ, G γ ∂Mhat)))
    (t : Set.Icc (-1 : ℝ) 1) (b : Burger)
    (h : ∀ q : ℝ, 0 < q → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop,
      (Λ k).real {γ : PathT | crd b (γ t) < ε} ≤ q) :
    ∀ᵐ γ ∂Mhat, 0 < crd b (γ t) := by
  have hct : Continuous fun γ : PathT => crd b (γ t) :=
    (crdC b).continuous.comp (continuous_eval_const _)
  set A := {γ : PathT | crd b (γ t) ≤ 0}
  have hAm : MeasurableSet A := (isClosed_le hct continuous_const).measurableSet
  suffices hA : Mhat.real A = 0 by
    rw [ae_iff]
    have : Mhat A = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hA
      exact hA.resolve_right (measure_ne_top _ _)
    refine measure_mono_null (fun γ hγ => ?_) this
    simp only [mem_ofPred_eq, not_lt] at hγ
    exact hγ
  refine le_antisymm (le_of_forall_pos_le_add fun q hq => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨ε, hε, hk⟩ := h q hq
  set ψ := gmsm_mkB (fun γ => max 0 (min 1 (1 - crd b (γ t) / ε)))
    (continuous_const.max (continuous_const.min (continuous_const.sub (hct.div_const _)))) 1
    (fun γ => gmsm_abs_clamp _)
  have hψm : Measurable fun γ => ψ γ := ψ.continuous.measurable
  have hlow : Mhat.real A ≤ ∫ γ, ψ γ ∂Mhat := by
    rw [← gmsm_integral_ind Mhat hAm]
    refine integral_mono (gmsm_int_of_bound (g := A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hAm) 1
      (fun γ => by by_cases h : γ ∈ A <;> simp [h])) (gmsm_int_of_bound hψm 1 (fun γ => gmsm_abs_clamp _))
      fun γ => ?_
    by_cases hγ : γ ∈ A
    · rw [indicator_of_mem hγ]
      simp only [ψ, gmsm_mkB_apply]
      have : 1 ≤ 1 - crd b (γ t) / ε := by
        have : crd b (γ t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hγ hε.le
        linarith
      rw [min_eq_left this, max_eq_right zero_le_one]
    · rw [indicator_of_notMem hγ]; exact (gmsm_clamp_mem _).1
  have hup : ∀ᶠ k in atTop, ∫ γ, ψ γ ∂(Λ k) ≤ q := by
    filter_upwards [hk] with k hk
    refine le_trans ?_ hk
    have hBm : MeasurableSet {γ : PathT | crd b (γ t) < ε} :=
      (isOpen_lt hct continuous_const).measurableSet
    rw [← gmsm_integral_ind (Λ k) hBm]
    refine integral_mono (gmsm_int_of_bound hψm 1 (fun γ => gmsm_abs_clamp _))
      (gmsm_int_of_bound (g := {γ : PathT | crd b (γ t) < ε}.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hBm) 1
        (fun γ => by by_cases h : γ ∈ {γ : PathT | crd b (γ t) < ε} <;> simp [h])) fun γ => ?_
    by_cases hγ : γ ∈ {γ : PathT | crd b (γ t) < ε}
    · rw [indicator_of_mem hγ]; exact (gmsm_clamp_mem _).2
    · rw [indicator_of_notMem hγ]
      simp only [mem_ofPred_eq, not_lt] at hγ
      simp only [ψ, gmsm_mkB_apply]
      have : 1 - crd b (γ t) / ε ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hε]; linarith
      rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
  exact hlow.trans (le_of_tendsto (hconv ψ) hup)

/-- **Condition 2 in the limit.** -/
lemma gmsm_markov_limit
    (hconv : ∀ G : PathT →ᵇ ℝ, Tendsto (fun k => ∫ γ, G γ ∂(Λ k)) atTop (𝓝 (∫ γ, G γ ∂Mhat)))
    (ζ : ℝ) (f F : PathT →ᵇ ℝ) (Qf : PathT → ℝ) (hQm : Measurable Qf) (hQb : ∀ γ, |Qf γ| ≤ ‖F‖)
    (hQc : ∀ γ : PathT, 0 < (γ (gmsm_tm ζ)).1 → 0 < (γ (gmsm_tm ζ)).2 → ContinuousAt Qf γ)
    (hEq : ∀ᶠ k in atTop, ∫ γ, f (gmsm_past ζ γ) * F γ ∂(Λ k) =
      ∫ γ, f (gmsm_past ζ γ) * Qf γ ∂(Λ k))
    (hb : ∀ b : Burger, ∀ q : ℝ, 0 < q → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop,
      (Λ k).real {γ : PathT | crd b (γ (gmsm_tm ζ)) < ε} ≤ q) :
    ∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat = ∫ γ, f (gmsm_past ζ γ) * Qf γ ∂Mhat := by
  set MF := ‖f‖ * ‖F‖ with hMF
  have hMF0 : 0 ≤ MF := by positivity
  have hfp : Continuous fun γ => f (gmsm_past ζ γ) := f.continuous.comp (gmsm_continuous_past ζ)
  have hfb : ∀ γ, |f (gmsm_past ζ γ)| ≤ ‖f‖ := fun γ => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  have hFb : ∀ γ, |F γ| ≤ ‖F‖ := fun γ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _
  have hfQb : ∀ γ, |f (gmsm_past ζ γ) * Qf γ| ≤ MF := fun γ => by
    rw [abs_mul]; exact mul_le_mul (hfb γ) (hQb γ) (abs_nonneg _) (norm_nonneg _)
  have hfFb : ∀ γ, |f (gmsm_past ζ γ) * F γ| ≤ MF := fun γ => by
    rw [abs_mul]; exact mul_le_mul (hfb γ) (hFb γ) (abs_nonneg _) (norm_nonneg _)
  set G1 := gmsm_mkB (fun γ => f (gmsm_past ζ γ) * F γ) (hfp.mul F.continuous) MF hfFb
  suffices hsuff : ∀ q : ℝ, 0 < q →
      |∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat - ∫ γ, f (gmsm_past ζ γ) * Qf γ ∂Mhat| ≤ 4 * MF * q by
    have : |∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat - ∫ γ, f (gmsm_past ζ γ) * Qf γ ∂Mhat| ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      have := hsuff (e / (4 * MF + 1)) (by positivity)
      have h2 : 4 * MF * (e / (4 * MF + 1)) ≤ e := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  intro q hq
  obtain ⟨ε1, hε1, hk1⟩ := hb .H q hq
  obtain ⟨ε2, hε2, hk2⟩ := hb .C q hq
  set ε := min ε1 ε2
  have hε : 0 < ε := lt_min hε1 hε2
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  have hev : Continuous fun γ : PathT => γ (gmsm_tm ζ) := continuous_eval_const _
  set m : PathT → ℝ := fun γ => min (γ (gmsm_tm ζ)).1 (γ (gmsm_tm ζ)).2
  have hm : Continuous m := (continuous_fst.comp hev).min (continuous_snd.comp hev)
  set χ : PathT → ℝ := fun γ => max 0 (min 1 (m γ / δ - 1))
  have hχc : Continuous χ :=
    continuous_const.max (continuous_const.min ((hm.div_const _).sub continuous_const))
  have hχ := fun γ => gmsm_clamp_mem (m γ / δ - 1)
  -- `1 − χ ≤ 1{γ₁ < ε} + 1{γ₂ < ε}`
  set B1 := {γ : PathT | crd .H (γ (gmsm_tm ζ)) < ε1}
  set B2 := {γ : PathT | crd .C (γ (gmsm_tm ζ)) < ε2}
  have hB1 : MeasurableSet B1 :=
    (isOpen_lt ((crdC .H).continuous.comp hev) continuous_const).measurableSet
  have hB2 : MeasurableSet B2 :=
    (isOpen_lt ((crdC .C).continuous.comp hev) continuous_const).measurableSet
  have hone : ∀ γ, 1 - χ γ ≤ B1.indicator (fun _ => (1 : ℝ)) γ + B2.indicator (fun _ => (1 : ℝ)) γ :=
    fun γ => by
      by_cases h1 : γ ∈ B1
      · rw [indicator_of_mem h1]
        have := B2.indicator_nonneg (fun _ _ => zero_le_one (α := ℝ)) γ
        linarith [(hχ γ).1]
      by_cases h2 : γ ∈ B2
      · rw [indicator_of_mem h2]
        have := B1.indicator_nonneg (fun _ _ => zero_le_one (α := ℝ)) γ
        linarith [(hχ γ).1]
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
      simp only [B1, B2, mem_ofPred_eq, not_lt] at h1 h2
      have hm2 : ε ≤ m γ := le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans h2)
      have : 1 ≤ m γ / δ - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hδ]
        have : δ = ε / 2 := rfl
        linarith
      simp only [χ, min_eq_left this, max_eq_right zero_le_one]
      norm_num
  set Cχ := gmsm_mkB (fun γ => 1 - χ γ) (continuous_const.sub hχc) 1
    (fun γ => by rw [abs_of_nonneg (by linarith [(hχ γ).2])]; linarith [(hχ γ).1])
  have hCb : ∀ γ, |Cχ γ| ≤ 1 := fun γ => by
    show |1 - χ γ| ≤ 1
    rw [abs_of_nonneg (by linarith [(hχ γ).2])]
    linarith [(hχ γ).1]
  have hCχk : ∀ᶠ k in atTop, ∫ γ, Cχ γ ∂(Λ k) ≤ 2 * q := by
    filter_upwards [hk1, hk2] with k h1 h2
    have hi1 := gmsm_int_of_bound (μ := Λ k) (g := B1.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hB1) 1
      (fun γ => by by_cases h : γ ∈ B1 <;> simp [h])
    have hi2 := gmsm_int_of_bound (μ := Λ k) (g := B2.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hB2) 1
      (fun γ => by by_cases h : γ ∈ B2 <;> simp [h])
    calc ∫ γ, Cχ γ ∂(Λ k) ≤ ∫ γ, (B1.indicator (fun _ => (1 : ℝ)) γ +
          B2.indicator (fun _ => (1 : ℝ)) γ) ∂(Λ k) :=
          integral_mono (gmsm_int_of_bound (g := fun γ => Cχ γ) Cχ.continuous.measurable 1 hCb) (hi1.add hi2) hone
      _ = (Λ k).real B1 + (Λ k).real B2 := by
          rw [integral_add hi1 hi2, gmsm_integral_ind (Λ k) hB1, gmsm_integral_ind (Λ k) hB2]
      _ ≤ 2 * q := by linarith
  have hCχM : ∫ γ, Cχ γ ∂Mhat ≤ 2 * q := le_of_tendsto (hconv Cχ) hCχk
  -- the cut-off function
  set Φ0 : PathT → ℝ := fun γ => χ γ * (f (gmsm_past ζ γ) * Qf γ)
  have hΦb : ∀ γ, |Φ0 γ| ≤ MF := fun γ => by
    simp only [Φ0]
    rw [abs_mul, abs_of_nonneg (hχ γ).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ γ).2).trans (hfQb γ)
  have hΦc : Continuous Φ0 := by
    refine continuous_iff_continuousAt.2 fun γ => ?_
    by_cases hpos : 0 < m γ
    · have h1 : 0 < (γ (gmsm_tm ζ)).1 := lt_of_lt_of_le hpos (min_le_left _ _)
      have h2 : 0 < (γ (gmsm_tm ζ)).2 := lt_of_lt_of_le hpos (min_le_right _ _)
      exact hχc.continuousAt.mul ((hfp.continuousAt).mul (hQc γ h1 h2))
    · push Not at hpos
      have hnb : {γ' : PathT | m γ' < δ} ∈ 𝓝 γ :=
        (isOpen_lt hm continuous_const).mem_nhds (show m γ < δ by linarith)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hnb] with γ' hγ'
      have : m γ' / δ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hδ]; exact (show m γ' < δ from hγ').le
      simp only [Φ0, χ, min_eq_right (this.trans zero_le_one), max_eq_left this, zero_mul]
  set Φ := gmsm_mkB Φ0 hΦc MF hΦb
  -- the error of the cut-off
  have hcut : ∀ μ : Measure PathT, IsProbabilityMeasure μ →
      |∫ γ, f (gmsm_past ζ γ) * Qf γ ∂μ - ∫ γ, Φ γ ∂μ| ≤ MF * ∫ γ, Cχ γ ∂μ := by
    intro μ hμ
    have hi1 := gmsm_int_of_bound (μ := μ) (g := fun γ => f (gmsm_past ζ γ) * Qf γ) (hfp.measurable.mul hQm) MF hfQb
    have hi2 := gmsm_int_of_bound (μ := μ) (g := fun γ => Φ γ) Φ.continuous.measurable MF (fun γ => hΦb γ)
    have hi3 := gmsm_int_of_bound (μ := μ) (g := fun γ => Cχ γ) Cχ.continuous.measurable 1 hCb
    calc |∫ γ, f (gmsm_past ζ γ) * Qf γ ∂μ - ∫ γ, Φ γ ∂μ| =
          ‖∫ γ, (f (gmsm_past ζ γ) * Qf γ - Φ γ) ∂μ‖ := by
          rw [integral_sub hi1 hi2, Real.norm_eq_abs]
      _ ≤ ∫ γ, MF * Cχ γ ∂μ := norm_integral_le_of_norm_le (hi3.const_mul MF)
          (Eventually.of_forall fun γ => by
            simp only [Φ, Cχ, gmsm_mkB_apply, Φ0, Real.norm_eq_abs]
            rw [show f (gmsm_past ζ γ) * Qf γ - χ γ * (f (gmsm_past ζ γ) * Qf γ) =
              (1 - χ γ) * (f (gmsm_past ζ γ) * Qf γ) by ring, abs_mul,
              abs_of_nonneg (by linarith [(hχ γ).2]), mul_comm MF]
            exact mul_le_mul_of_nonneg_left (hfQb γ) (by linarith [(hχ γ).2]))
      _ = MF * ∫ γ, Cχ γ ∂μ := integral_const_mul _ _
  have hlimk : Tendsto (fun k => |∫ γ, G1 γ ∂(Λ k) - ∫ γ, Φ γ ∂(Λ k)|) atTop
      (𝓝 |∫ γ, G1 γ ∂Mhat - ∫ γ, Φ γ ∂Mhat|) := ((hconv G1).sub (hconv Φ)).abs
  have hbk : ∀ᶠ k in atTop, |∫ γ, G1 γ ∂(Λ k) - ∫ γ, Φ γ ∂(Λ k)| ≤ MF * (2 * q) := by
    filter_upwards [hEq, hCχk] with k hk hc
    have e : ∫ γ, G1 γ ∂(Λ k) = ∫ γ, f (gmsm_past ζ γ) * F γ ∂(Λ k) := rfl
    rw [e, hk]
    exact (hcut (Λ k) inferInstance).trans (mul_le_mul_of_nonneg_left hc hMF0)
  have h1 := le_of_tendsto hlimk hbk
  have h2 := (hcut Mhat inferInstance).trans (mul_le_mul_of_nonneg_left hCχM hMF0)
  have e : ∫ γ, G1 γ ∂Mhat = ∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat := rfl
  rw [e] at h1
  have := abs_sub_le (∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat) (∫ γ, Φ γ ∂Mhat)
    (∫ γ, f (gmsm_past ζ γ) * Qf γ ∂Mhat)
  rw [abs_sub_comm (∫ γ, Φ γ ∂Mhat)] at this
  linarith

end PS
end GMS
