import GMSConeTimes.MissingMeander2Split

/-!
# Lemma `prop-bm-meander`, existence half: the Markov decomposition

`gmsm_decomp`: under a law `W` satisfying the Markov/scaling identity of
`Imported.BMMarkovScale` at `c = (ζ − s)/(1 − s)` (and `w(0) = 0` a.s.), for every bounded
measurable `H`,
`∫_{stayZ z s} H(γ_w) dW(w) = ∫_{a ∈ K2(y)} ∫_{b ∈ stayZ (γ_a(−ζ)) ζ} H(spl_ζ(γ_a, b)) dW(b) dW⁻(a)`
with `γ_w = negHalf (Γ_{z,s} w)`, `y = c^{−1/2}(1−s)^{−1/2} z` and `W⁻ = W.map negHalf`. This is
the simple Markov property of the conditioned path at reversed time `−ζ`, in integrated form.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma gmsm_negHalf_mem_K2 (g : ℝ × ℝ) (w : PathT) : negHalf w ∈ K2 g ↔ w ∈ K2 g := by
  rw [mem_K2, mem_K2]
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  rw [negHalf_apply, rhoN_of_nonpos _ ht]

lemma gmsm_Gam_negHalf {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (z : ℝ × ℝ) (w : PathT) :
    Gam z s (negHalf w) = Gam z s w := by
  ext1 t
  rw [Gam_apply, Gam_apply, negHalf_apply, rhoN_of_nonpos _ (rhoS_nonpos hs0 hs1 t)]

lemma gmsm_spl_negHalf {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (γ b : PathT) :
    gmsm_spl ζ γ (negHalf b) = gmsm_spl ζ γ b := by
  ext1 t
  have h0 : rhoN gmsm_t0 = gmsm_t0 := rhoN_of_nonpos _ (by simp [gmsm_t0])
  simp only [gmsm_spl, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.comp_apply, ContinuousMap.const_apply, negHalf_apply, h0,
    rhoN_of_nonpos _ (rhoS_nonpos hζ0 hζ1 t)]

lemma gmsm_ae_negHalf_zero {W : Measure PathT} (hW0 : ∀ᵐ w ∂W, w gmsm_t0 = 0) :
    ∀ᵐ b ∂(W.map negHalf), b gmsm_t0 = 0 := by
  have hmeas : MeasurableSet {w : PathT | w gmsm_t0 = 0} :=
    (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
  rw [ae_map_iff continuous_negHalf.measurable.aemeasurable hmeas]
  filter_upwards [hW0] with w hw
  rw [negHalf_apply, rhoN_of_nonpos _ (by simp [gmsm_t0]), hw]

/-- Integrals of functions of `negHalf` against `W.map negHalf`. -/
lemma gmsm_integral_map_negHalf {W : Measure PathT} {Ψ : PathT → ℝ} (hΨ : Measurable Ψ)
    (hΨn : ∀ w, Ψ (negHalf w) = Ψ w) : ∫ b, Ψ b ∂(W.map negHalf) = ∫ b, Ψ b ∂W := by
  rw [integral_map continuous_negHalf.measurable.aemeasurable hΨ.aestronglyMeasurable]
  simp only [hΨn]

variable {W : Measure PathT} [IsProbabilityMeasure W]

/-- **The Markov decomposition at reversed time `−ζ`.** -/
lemma gmsm_decomp (hW0 : ∀ᵐ w ∂W, w gmsm_t0 = 0) {s ζ : ℝ} (hs : 0 < s) (hsζ : s < ζ)
    (hζ : ζ < 1)
    (hM : W.map (fun w => (gmsm_scD (gmsm_cc s ζ) w, gmsm_inc (gmsm_cc s ζ) w)) =
      (W.map negHalf).prod (W.map negHalf))
    (z : ℝ × ℝ) (H : PathT → ℝ) (hH : Measurable H) (C : ℝ) (hC : ∀ γ, |H γ| ≤ C) :
    ∫ w in stayZ z s, H (negHalf (Gam z s w)) ∂W =
      ∫ a in K2 ((√(gmsm_cc s ζ))⁻¹ • (√(1 - s))⁻¹ • z),
        (∫ b in stayZ (gmsm_ga z s (gmsm_cc s ζ) a (gmsm_tm ζ)) ζ,
          H (gmsm_spl ζ (gmsm_ga z s (gmsm_cc s ζ) a) b) ∂W) ∂(W.map negHalf) := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  have hc1 := gmsm_cc_lt_one hs hsζ hζ
  set c := gmsm_cc s ζ with hc
  set Wn := W.map negHalf with hWn
  have hWnp : IsProbabilityMeasure Wn :=
    (Measure.isProbabilityMeasure_map_iff continuous_negHalf.measurable.aemeasurable).2 inferInstance
  set S := stayZ z s with hS
  have hSm : MeasurableSet S := (isClosed_K2 _).measurableSet
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set Φ : PathT → ℝ := S.indicator fun w => H (negHalf (Gam z s w)) with hΦ
  have hΦm : Measurable Φ :=
    (hH.comp (continuous_negHalf.comp (continuous_Gam hs.le z)).measurable).indicator hSm
  have hΦb : ∀ w, ‖Φ w‖ ≤ C := fun w => by
    rw [Real.norm_eq_abs, hΦ]
    by_cases h : w ∈ S
    · rw [indicator_of_mem h]; exact hC _
    · rw [indicator_of_notMem h, abs_zero]; exact hC0
  have hΦn : ∀ w, Φ (negHalf w) = Φ w := fun w => by
    have h1 : negHalf w ∈ S ↔ w ∈ S := gmsm_negHalf_mem_K2 _ w
    by_cases h : w ∈ S
    · rw [hΦ, indicator_of_mem h, indicator_of_mem (h1.2 h),
        gmsm_Gam_negHalf hs.le (by linarith)]
    · rw [hΦ, indicator_of_notMem h, indicator_of_notMem (fun h' => h (h1.1 h'))]
  have hrec : Measurable fun q : PathT × PathT => Φ (gmsm_recon c q.1 q.2) :=
    hΦm.comp (gmsm_continuous_recon c).measurable
  have hpair : Measurable fun w : PathT => (gmsm_scD c w, gmsm_inc c w) :=
    ((gmsm_continuous_scD c).prodMk (gmsm_continuous_inc c)).measurable
  calc ∫ w in S, H (negHalf (Gam z s w)) ∂W = ∫ w, Φ w ∂W := (integral_indicator hSm).symm
    _ = ∫ w, Φ (negHalf w) ∂W := by simp only [hΦn]
    _ = ∫ w, Φ (gmsm_recon c (gmsm_scD c w) (gmsm_inc c w)) ∂W := by
        simp only [gmsm_recon_scD_inc hc0 hc1]
    _ = ∫ q, Φ (gmsm_recon c q.1 q.2) ∂(W.map fun w => (gmsm_scD c w, gmsm_inc c w)) :=
        (integral_map hpair.aemeasurable hrec.aestronglyMeasurable).symm
    _ = ∫ q, Φ (gmsm_recon c q.1 q.2) ∂(Wn.prod Wn) := by rw [hM]
    _ = ∫ a, ∫ b, Φ (gmsm_recon c a b) ∂Wn ∂Wn := by
        refine integral_prod _ ?_
        exact Integrable.of_bound hrec.aestronglyMeasurable C (Eventually.of_forall fun q => hΦb _)
    _ = ∫ a, (K2 ((√c)⁻¹ • (√(1 - s))⁻¹ • z)).indicator (fun a =>
          ∫ b in stayZ (gmsm_ga z s c a (gmsm_tm ζ)) ζ, H (gmsm_spl ζ (gmsm_ga z s c a) b) ∂W) a
          ∂Wn := by
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        simp only
        set T := stayZ (gmsm_ga z s c a (gmsm_tm ζ)) ζ with hT
        have hTm : MeasurableSet T := (isClosed_K2 _).measurableSet
        set Ψ : PathT → ℝ := T.indicator fun b => H (gmsm_spl ζ (gmsm_ga z s c a) b) with hΨ
        have hΨm : Measurable Ψ := (hH.comp ((gmsm_continuous_spl ζ).comp
          (continuous_const.prodMk continuous_id)).measurable).indicator hTm
        have hΨn : ∀ b, Ψ (negHalf b) = Ψ b := fun b => by
          have h1 : negHalf b ∈ T ↔ b ∈ T := gmsm_negHalf_mem_K2 _ b
          by_cases h : b ∈ T
          · rw [hΨ, indicator_of_mem h, indicator_of_mem (h1.2 h),
              gmsm_spl_negHalf (by linarith) hζ]
          · rw [hΨ, indicator_of_notMem h, indicator_of_notMem (fun h' => h (h1.1 h'))]
        have hpt : ∀ᵐ b ∂Wn, Φ (gmsm_recon c a b) =
            (K2 ((√c)⁻¹ • (√(1 - s))⁻¹ • z)).indicator (fun _ => Ψ b) a := by
          filter_upwards [gmsm_ae_negHalf_zero hW0] with b hb
          have hmem := gmsm_mem_stay_recon hs hsζ hζ z a b hb
          rw [← hc] at hmem
          by_cases ha : a ∈ K2 ((√c)⁻¹ • (√(1 - s))⁻¹ • z)
          · rw [indicator_of_mem ha]
            by_cases hb' : b ∈ T
            · rw [hΦ, indicator_of_mem (hmem.2 ⟨ha, hb'⟩), hΨ, indicator_of_mem hb']
              have := gmsm_ga_recon hs hsζ hζ z a b hb
              rw [← hc] at this
              rw [this]
            · rw [hΦ, indicator_of_notMem (fun h => hb' (hmem.1 h).2), hΨ,
                indicator_of_notMem hb']
          · rw [indicator_of_notMem ha, hΦ, indicator_of_notMem (fun h => ha (hmem.1 h).1)]
        rw [integral_congr_ae hpt]
        by_cases ha : a ∈ K2 ((√c)⁻¹ • (√(1 - s))⁻¹ • z)
        · simp only [indicator_of_mem ha]
          rw [gmsm_integral_map_negHalf hΨm hΨn, hΨ, integral_indicator hTm]
        · simp only [indicator_of_notMem ha, integral_zero]
    _ = _ := integral_indicator (isClosed_K2 _).measurableSet

end PS
end GMS
