import GMSConeTimes.MissingMeander2Bound

/-!
# Lemma `prop-bm-meander`, existence half: boundary estimates

* `gmsm_bdry`: for fixed `ζ ∈ (0,1)`, coordinate `b` and `q > 0` there is `ε > 0` such that for
  all `z` in the open quadrant and `s ∈ (0, ζ/2]`, the conditioned path `γ_w` has
  `γ_w(−ζ)_b < ε` with conditional probability `≤ q`. Proof: Markov decomposition at `−ζ`;
  the future stay probability from a point with `b`-coordinate `< ε` is at most
  `P(min Z_b ≥ −ε/√(1−ζ))`, which is small by `MinCDFCont`; the denominator is bounded below by
  `MeanderUniform` (the past piece ends at distance `≥ δ` from the boundary with conditional
  probability `≥ 1/2`) and `BMSupport`.
* `gmsm_bdry_end`: the same at reversed time `−1`, directly from `MeanderUniform`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {W : Measure PathT}

lemma gmsm_setIntegral_ind (W : Measure PathT) {S A : Set PathT} (hA : MeasurableSet A) :
    ∫ w in S, A.indicator (fun _ => (1 : ℝ)) w ∂W = W.real (A ∩ S) := by
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_restrict_apply hA]

lemma gmsm_real_map_negHalf (W : Measure PathT) {A : Set PathT} (hA : MeasurableSet A)
    (hAn : negHalf ⁻¹' A = A) : (W.map negHalf).real A = W.real A := by
  rw [measureReal_def, measureReal_def, Measure.map_apply continuous_negHalf.measurable hA, hAn]

lemma gmsm_K2_sub_Kc (g : ℝ × ℝ) (b : Burger) : K2 g ⊆ Kc b (crd b g) := by
  cases b
  · exact inter_subset_right
  · exact inter_subset_left

lemma gmsm_negHalf_tNeg (w : PathT) : negHalf w tNeg = w tNeg := by
  rw [negHalf_apply, rhoN_of_nonpos _ (by simp [tNeg])]

lemma gmsm_isOpen_E (y : ℝ × ℝ) (δ : ℝ) :
    IsOpen {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)} := by
  have : {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)} =
      ⋂ bb : Burger, {w : PathT | δ < crd bb y + crd bb (w tNeg)} := by
    ext w; simp
  rw [this]
  refine isOpen_iInter_of_finite fun bb => isOpen_lt continuous_const
    (continuous_const.add ((crdC bb).continuous.comp (continuous_eval_const _)))

lemma gmsm_E_negHalf (y : ℝ × ℝ) (δ : ℝ) :
    negHalf ⁻¹' {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)} =
      {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)} := by
  ext w; simp only [mem_preimage, mem_ofPred_eq, gmsm_negHalf_tNeg]

lemma gmsm_K2_negHalf (g : ℝ × ℝ) : negHalf ⁻¹' K2 g = K2 g := by
  ext w; exact gmsm_negHalf_mem_K2 g w

/-- **Boundary estimate at reversed time `−ζ`.** -/
lemma gmsm_bdry (hW : gmsm_Good W) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (b : Burger) {q : ℝ}
    (hq : 0 < q) : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → ∀ s : ℝ, 0 < s → s ≤ ζ / 2 →
      ∫ w in stayZ z s, {γ : PathT | crd b (γ (gmsm_tm ζ)) < ε}.indicator (fun _ => (1 : ℝ))
        (negHalf (Gam z s w)) ∂W ≤ q * W.real (stayZ z s) := by
  have := hW.prob
  obtain ⟨δ, hδ, hU⟩ := hW.unif (1 / 2) (by norm_num)
  set d := √(ζ / 2) * δ with hd
  have hd0 : 0 < d := mul_pos (Real.sqrt_pos.2 (by linarith)) hδ
  set m0 := W.real (K2 (d, d)) with hm0
  have hm00 : 0 < m0 := hW.pos _ hd0 hd0
  -- choice of `ε`
  obtain ⟨r, hr, hrG⟩ := Metric.continuousAt_iff.1 ((hW.cont b).continuousAt (x := 0))
    (q * m0 / 2) (by positivity)
  set ε' := r / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hGε : W.real (Kc b ε') ≤ q * m0 / 2 := by
    have := hrG (x := ε') (by rw [Real.dist_eq, sub_zero, abs_of_pos hε'0]; linarith)
    rw [Real.dist_eq, hW.zeroK b, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hq1 : 0 < √(1 - ζ) := Real.sqrt_pos.2 (by linarith)
  refine ⟨ε' * √(1 - ζ), by positivity, fun z hz1 hz2 s hs hsζ2 => ?_⟩
  have hsζ : s < ζ := by linarith
  have hc0 := gmsm_cc_pos hs hsζ hζ1
  have hc1 := gmsm_cc_lt_one hs hsζ hζ1
  have hM := hW.markov _ hc0 hc1
  set c := gmsm_cc s ζ with hc
  have hcζ : ζ / 2 ≤ c := by
    rw [hc, gmsm_cc, le_div_iff₀ (by linarith)]; nlinarith
  have hsq0 : 0 < √c := Real.sqrt_pos.2 hc0
  have hsqs : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith)
  set y : ℝ × ℝ := (√c)⁻¹ • (√(1 - s))⁻¹ • z with hy
  have hy1 : 0 < y.1 := by
    simp only [hy, Prod.smul_fst, smul_eq_mul]; positivity
  have hy2 : 0 < y.2 := by
    simp only [hy, Prod.smul_snd, smul_eq_mul]; positivity
  set Wn := W.map negHalf
  have hK2m : MeasurableSet (K2 y) := (isClosed_K2 _).measurableSet
  set O := {γ : PathT | crd b (γ (gmsm_tm ζ)) < ε' * √(1 - ζ)} with hO
  have hOm : MeasurableSet O :=
    (isOpen_lt ((crdC b).continuous.comp (continuous_eval_const _)) continuous_const).measurableSet
  -- numerator
  have hnum : ∫ w in stayZ z s, O.indicator (fun _ => (1 : ℝ)) (negHalf (Gam z s w)) ∂W ≤
      q * m0 / 2 * W.real (K2 y) := by
    rw [gmsm_decomp hW.zero hs hsζ hζ1 hM z _ (measurable_const.indicator hOm) 1
      (fun γ => by by_cases h : γ ∈ O <;> simp [h])]
    rw [← gmsm_real_map_negHalf W hK2m (gmsm_K2_negHalf y)]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun a _ => ?_
    set γ := gmsm_ga z s c a
    have he : ∀ b', O.indicator (fun _ => (1 : ℝ)) (gmsm_spl ζ γ b') =
        O.indicator (fun _ => (1 : ℝ)) γ := fun b' => by
      simp only [hO, indicator, mem_ofPred_eq, gmsm_spl_tm hζ0.le hζ1]
    simp only [he, setIntegral_const, smul_eq_mul]
    by_cases hγ : γ ∈ O
    · rw [indicator_of_mem hγ, mul_one, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      refine le_trans (measureReal_mono ((gmsm_K2_sub_Kc _ b).trans (Kc_mono b ?_))) hGε
      rw [gmsm_crd_smul]
      have : crd b (γ (gmsm_tm ζ)) < ε' * √(1 - ζ) := hγ
      rw [inv_mul_le_iff₀ hq1]
      linarith
    · rw [indicator_of_notMem hγ, mul_zero, norm_zero]; positivity
  -- denominator
  have hden : m0 * (1 / 2 * W.real (K2 y)) ≤ W.real (stayZ z s) := by
    have e1 : W.real (stayZ z s) = ∫ w in stayZ z s, (fun _ => (1 : ℝ)) (negHalf (Gam z s w)) ∂W := by
      simp
    rw [e1, gmsm_decomp hW.zero hs hsζ hζ1 hM z _ measurable_const 1 (fun _ => by simp)]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    set E := {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)} with hE
    have hEm : MeasurableSet E := (gmsm_isOpen_E y δ).measurableSet
    have hJc : Continuous fun a => W.real (stayZ (gmsm_ga z s c a (gmsm_tm ζ)) ζ) :=
      (gmsm_continuous_K2 hW.cont).comp
        (((continuous_eval_const (gmsm_tm ζ)).comp (gmsm_continuous_ga hs.le z c)).const_smul
          ((√(1 - ζ))⁻¹))
    have hWnp : IsProbabilityMeasure Wn :=
      (Measure.isProbabilityMeasure_map_iff continuous_negHalf.measurable.aemeasurable).2
        inferInstance
    have hint1 : IntegrableOn (fun a => m0 * E.indicator (fun _ => (1 : ℝ)) a) (K2 y) Wn :=
      (Integrable.of_bound ((measurable_const.indicator hEm).const_mul m0).aestronglyMeasurable
        m0 (Eventually.of_forall fun a => by
          by_cases h : a ∈ E <;> simp [h, abs_of_pos hm00, hm00.le])).integrableOn
    have hint2 : IntegrableOn (fun a => W.real (stayZ (gmsm_ga z s c a (gmsm_tm ζ)) ζ)) (K2 y) Wn :=
      (Integrable.of_bound hJc.measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).integrableOn
    refine le_trans ?_ (setIntegral_mono_on hint1 hint2 hK2m fun a ha => ?_)
    · rw [integral_const_mul, gmsm_setIntegral_ind Wn hEm,
        gmsm_real_map_negHalf W (hEm.inter hK2m) (by rw [preimage_inter, gmsm_E_negHalf,
          gmsm_K2_negHalf]), inter_comm]
      refine mul_le_mul_of_nonneg_left ?_ hm00.le
      have := hU y hy1 hy2
      linarith
    · by_cases haE : a ∈ E
      · rw [indicator_of_mem haE, mul_one, stayZ, gmsm_ga_tm hs hsζ hζ1]
        refine measureReal_mono (K2_mono fun bb => ?_)
        have hA : δ < crd bb y + crd bb (a tNeg) := haE bb
        have hz : crd bb z = √(1 - s) * √c * crd bb y := by
          rw [hy, gmsm_crd_smul, gmsm_crd_smul]; field_simp
        rw [gmsm_crd_smul, gmsm_crd_add, gmsm_crd_smul, hz]
        have hdb : crd bb (d, d) = d := by cases bb <;> rfl
        rw [hdb]
        have hss : √(1 - ζ) ≤ √(1 - s) := Real.sqrt_le_sqrt (by linarith)
        have hcc : √(ζ / 2) ≤ √c := Real.sqrt_le_sqrt hcζ
        have e : (√(1 - ζ))⁻¹ * (√(1 - s) * √c * crd bb y + √(1 - s) * √c * crd bb (a tNeg)) =
            (√(1 - s) / √(1 - ζ)) * (√c * (crd bb y + crd bb (a tNeg))) := by
          field_simp
        rw [e, hd]
        have h1 : 1 ≤ √(1 - s) / √(1 - ζ) := by rw [le_div_iff₀ hq1]; linarith
        have h2 : √(ζ / 2) * δ ≤ √c * (crd bb y + crd bb (a tNeg)) :=
          mul_le_mul hcc hA.le hδ.le hsq0.le
        nlinarith [Real.sqrt_nonneg (ζ / 2)]
      · rw [indicator_of_notMem haE, mul_zero]; exact measureReal_nonneg
  calc _ ≤ q * m0 / 2 * W.real (K2 y) := hnum
    _ = q * (m0 * (1 / 2 * W.real (K2 y))) := by ring
    _ ≤ q * W.real (stayZ z s) := mul_le_mul_of_nonneg_left hden hq.le

lemma gmsm_Gam_tNeg {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (z : ℝ × ℝ) (w : PathT) :
    negHalf (Gam z s w) tNeg = z + √(1 - s) • w tNeg := by
  rw [gmsm_negHalf_tNeg, Gam_apply, phiS_of_le hs (by simp [tNeg]; linarith), one_smul]
  congr 3
  apply Subtype.ext
  rw [coe_rhoS hs.le hs1]
  simp only [tNeg]
  rw [min_eq_left (by linarith)]
  field_simp
  ring

/-- **Boundary estimate at reversed time `−1`.** -/
lemma gmsm_bdry_end (hW : gmsm_Good W) (b : Burger) {q : ℝ} (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      ∫ w in stayZ z s, {γ : PathT | crd b (γ tNeg) < ε}.indicator (fun _ => (1 : ℝ))
        (negHalf (Gam z s w)) ∂W ≤ q * W.real (stayZ z s) := by
  have := hW.prob
  obtain ⟨δ, hδ, hU⟩ := hW.unif q hq
  refine ⟨δ / 2, by positivity, fun z hz1 hz2 s hs hs2 => ?_⟩
  have hsqs : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith)
  have hhalf : 1 / 2 ≤ √(1 - s) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set x : ℝ × ℝ := (√(1 - s))⁻¹ • z with hx
  have hx1 : 0 < x.1 := by simp only [hx, Prod.smul_fst, smul_eq_mul]; positivity
  have hx2 : 0 < x.2 := by simp only [hx, Prod.smul_snd, smul_eq_mul]; positivity
  set E := {w : PathT | ∀ bb : Burger, δ < crd bb x + crd bb (w tNeg)} with hE
  have hEm : MeasurableSet E := (gmsm_isOpen_E x δ).measurableSet
  have hSm : MeasurableSet (stayZ z s) := (isClosed_K2 _).measurableSet
  set O := {γ : PathT | crd b (γ tNeg) < δ / 2}
  have hOm : MeasurableSet O :=
    (isOpen_lt ((crdC b).continuous.comp (continuous_eval_const _)) continuous_const).measurableSet
  have hmono : ∫ w in stayZ z s, O.indicator (fun _ => (1 : ℝ)) (negHalf (Gam z s w)) ∂W ≤
      ∫ w in stayZ z s, Eᶜ.indicator (fun _ => (1 : ℝ)) w ∂W := by
    refine setIntegral_mono_on ?_ ?_ hSm fun w _ => ?_
    · exact (Integrable.of_bound ((measurable_const.indicator hOm).comp
        (continuous_negHalf.comp (continuous_Gam hs.le z)).measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun w => by
          by_cases h : negHalf (Gam z s w) ∈ O <;> simp [h])).integrableOn
    · exact (Integrable.of_bound (measurable_const.indicator hEm.compl).aestronglyMeasurable 1
        (Eventually.of_forall fun w => by by_cases h : w ∈ Eᶜ <;> simp [h])).integrableOn
    · by_cases hO' : negHalf (Gam z s w) ∈ O
      · have hnE : w ∈ Eᶜ := by
          intro hwE
          have h1 : crd b (negHalf (Gam z s w) tNeg) < δ / 2 := hO'
          rw [gmsm_Gam_tNeg hs (by linarith), gmsm_crd_add, gmsm_crd_smul] at h1
          have hz : crd b z = √(1 - s) * crd b x := by
            rw [hx, gmsm_crd_smul]; field_simp
          rw [hz] at h1
          have h2 := hwE b
          nlinarith
        rw [indicator_of_mem hO', indicator_of_mem hnE]
      · rw [indicator_of_notMem hO']
        by_cases h : w ∈ Eᶜ <;> simp [h]
  refine hmono.trans ?_
  rw [gmsm_setIntegral_ind W hEm.compl]
  have hU' := hU x hx1 hx2
  have hsplit := measureReal_sdiff_add_inter (μ := W) (s := stayZ z s) hEm
  have e : Eᶜ ∩ stayZ z s = stayZ z s \ E := by
    ext w; simp [and_comm]
  rw [e]
  have : stayZ z s = K2 x := rfl
  rw [this] at hsplit ⊢
  linarith

end PS
end GMS
