import GMSConeTimes.MissingMeander2Cont

/-!
# Lemma `prop-bm-meander`, existence half: Markov identity and boundary estimates

For a law `W` with the properties `gmsm_Good` (all derived from the imported premises in
`MissingMeander2Main.lean`):
* `gmsm_markov_int`: the Markov identity of condition 2 holds for the conditioned path
  `γ_w = negHalf (Γ_{z,s} w)`, `w ~ W(· | stayZ z s)`, at every `ζ ∈ (s, 1)`;
* `gmsm_bdry`: for fixed `ζ ∈ (0,1)`, the conditioned path is near the boundary at reversed time
  `−ζ` with small probability, uniformly in `z` in the open quadrant and `s ≤ ζ/2`;
* `gmsm_bdry_end`: the same at reversed time `−1`, uniformly in `s ≤ 1/2`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- The properties of the Brownian law `W` used in the existence proof. -/
structure gmsm_Good (W : Measure PathT) : Prop where
  prob : IsProbabilityMeasure W
  zero : ∀ᵐ w ∂W, w gmsm_t0 = 0
  markov : ∀ c : ℝ, 0 < c → c < 1 →
    W.map (fun w => (gmsm_scD c w, gmsm_inc c w)) = (W.map negHalf).prod (W.map negHalf)
  cont : ∀ b, Continuous fun c : ℝ => W.real (Kc b c)
  zeroK : ∀ b, W.real (Kc b 0) = 0
  pos : ∀ g : ℝ × ℝ, 0 < g.1 → 0 < g.2 → 0 < W.real (K2 g)
  unif : ∀ q : ℝ, 0 < q → ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ × ℝ, 0 < y.1 → 0 < y.2 →
    (1 - q) * W.real (K2 y) ≤ W.real (K2 y ∩ {w | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)})

/-! ### Invariances of the kernel -/

lemma gmsm_tPast_tPast {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (t : Set.Icc (-1 : ℝ) 1) :
    gmsm_tPast ζ (gmsm_tPast ζ t) = gmsm_tPast ζ t := by
  apply Subtype.ext
  rw [gmsm_coe_tPast h0 h1, gmsm_coe_tPast h0 h1, max_assoc, max_self]

lemma gmsm_rhoS_tPast {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (t : Set.Icc (-1 : ℝ) 1) :
    rhoS ζ (gmsm_tPast ζ t) = gmsm_t0 := by
  apply Subtype.ext
  rw [coe_rhoS h0 h1, gmsm_coe_tPast h0 h1.le, min_eq_right (le_max_right _ _)]
  simp [gmsm_t0]

lemma gmsm_spl_apply_tPast {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (γ w : PathT)
    (t : Set.Icc (-1 : ℝ) 1) : gmsm_spl ζ γ w (gmsm_tPast ζ t) = γ (gmsm_tPast ζ t) := by
  simp only [gmsm_spl, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.comp_apply, ContinuousMap.const_apply, gmsm_tPast_tPast h0 h1.le,
    gmsm_rhoS_tPast h0 h1, sub_self, smul_zero, add_zero]

lemma gmsm_past_spl {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (γ w : PathT) :
    gmsm_past ζ (gmsm_spl ζ γ w) = gmsm_past ζ γ := by
  ext1 t
  simp only [gmsm_past, ContinuousMap.comp_apply]
  exact gmsm_spl_apply_tPast h0 h1 γ w t

lemma gmsm_tPast_tm {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) : gmsm_tPast ζ (gmsm_tm ζ) = gmsm_tm ζ := by
  apply Subtype.ext
  rw [gmsm_coe_tPast h0 h1, gmsm_coe_tm h0 h1, max_self]

lemma gmsm_spl_tm {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (γ w : PathT) :
    gmsm_spl ζ γ w (gmsm_tm ζ) = γ (gmsm_tm ζ) := by
  have := gmsm_spl_apply_tPast h0 h1 γ w (gmsm_tm ζ)
  rwa [gmsm_tPast_tm h0 h1.le] at this

lemma gmsm_past_tm {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (γ : PathT) :
    gmsm_past ζ γ (gmsm_tm ζ) = γ (gmsm_tm ζ) := by
  simp only [gmsm_past, ContinuousMap.comp_apply, gmsm_tPast_tm h0 h1]

lemma gmsm_spl_past {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (γ w : PathT) :
    gmsm_spl ζ (gmsm_past ζ γ) w = gmsm_spl ζ γ w := by
  ext1 t
  simp only [gmsm_spl, gmsm_past, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    gmsm_tPast_tPast h0 h1]

lemma gmsm_Q_past (W : Measure PathT) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (F : PathT →ᵇ ℝ)
    (γ : PathT) : gmsm_Q W ζ F (gmsm_past ζ γ) = gmsm_Q W ζ F γ := by
  simp only [gmsm_Q, gmsm_past_tm h0 h1, gmsm_spl_past h0 h1]

lemma gmsm_Q_spl (W : Measure PathT) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (F : PathT →ᵇ ℝ)
    (γ w : PathT) : gmsm_Q W ζ F (gmsm_spl ζ γ w) = gmsm_Q W ζ F γ := by
  rw [← gmsm_Q_past W h0 h1.le, gmsm_past_spl h0 h1, gmsm_Q_past W h0 h1.le]

lemma gmsm_Q_mul (W : Measure PathT) [IsProbabilityMeasure W] (ζ : ℝ) (F : PathT →ᵇ ℝ)
    (γ : PathT) : gmsm_Q W ζ F γ * W.real (stayZ (γ (gmsm_tm ζ)) ζ) =
      ∫ w in stayZ (γ (gmsm_tm ζ)) ζ, F (gmsm_spl ζ γ w) ∂W := by
  rcases eq_or_ne (W.real (stayZ (γ (gmsm_tm ζ)) ζ)) 0 with h | h
  · rw [h, mul_zero]
    have h' : W (stayZ (γ (gmsm_tm ζ)) ζ) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right (measure_ne_top _ _)
    rw [setIntegral_measure_zero _ h']
  · rw [gmsm_Q, ← measureReal_def, div_mul_cancel₀ _ h]

/-! ### The Markov identity -/

variable {W : Measure PathT}

lemma gmsm_markov_int (hW : gmsm_Good W) {s ζ : ℝ} (hs : 0 < s) (hsζ : s < ζ) (hζ : ζ < 1)
    (z : ℝ × ℝ) (f F : PathT →ᵇ ℝ) :
    ∫ w in stayZ z s, f (gmsm_past ζ (negHalf (Gam z s w))) * F (negHalf (Gam z s w)) ∂W =
      ∫ w in stayZ z s, f (gmsm_past ζ (negHalf (Gam z s w))) *
        gmsm_Q W ζ F (negHalf (Gam z s w)) ∂W := by
  have := hW.prob
  have hc0 := gmsm_cc_pos hs hsζ hζ
  have hc1 := gmsm_cc_lt_one hs hsζ hζ
  have hM := hW.markov _ hc0 hc1
  have hf : Measurable fun γ => f (gmsm_past ζ γ) :=
    (f.continuous.comp (gmsm_continuous_past ζ)).measurable
  have hb1 : ∀ γ, |f (gmsm_past ζ γ) * F γ| ≤ ‖f‖ * ‖F‖ := fun γ => by
    rw [abs_mul]
    exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
      (by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have hb2 : ∀ γ, |f (gmsm_past ζ γ) * gmsm_Q W ζ F γ| ≤ ‖f‖ * ‖F‖ := fun γ => by
    rw [abs_mul]
    exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
      (gmsm_abs_Q_le W ζ F γ) (abs_nonneg _) (norm_nonneg _)
  rw [gmsm_decomp hW.zero hs hsζ hζ hM z (fun γ => f (gmsm_past ζ γ) * F γ)
      (hf.mul F.continuous.measurable) _ hb1,
    gmsm_decomp hW.zero hs hsζ hζ hM z (fun γ => f (gmsm_past ζ γ) * gmsm_Q W ζ F γ)
      (hf.mul (gmsm_measurable_Q W ζ F)) _ hb2]
  congr 1
  funext a
  set γ := gmsm_ga z s (gmsm_cc s ζ) a
  simp only [gmsm_past_spl (by linarith) hζ, gmsm_Q_spl W (by linarith) hζ]
  rw [integral_const_mul, setIntegral_const, smul_eq_mul, ← gmsm_Q_mul]
  ring

end PS
end GMS
