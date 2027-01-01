import GMSConeTimes.MissingMeander2Decomp

/-!
# Lemma `prop-bm-meander`, existence half: continuity of the kernel `Q`

If the running-minimum distribution functions `c ↦ W(Kc b c)` are continuous
(`Imported.MinCDFCont`), then `g ↦ W(K2 g)` is continuous, and so is the numerator of
`gmsm_Q W ζ F`. Hence `γ ↦ gmsm_Q W ζ F γ` is continuous at every `γ` with
`W(stayZ (γ(−ζ)) ζ) > 0`, in particular whenever `γ(−ζ)` is in the open quadrant
(`Imported.BMSupport`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {W : Measure PathT} [IsProbabilityMeasure W]

/-- The modulus `Σ_b (G_b(max) − G_b(min))` controlling `W(K2 g △ K2 g₀)`. -/
def gmsm_u (W : Measure PathT) (g0 g : ℝ × ℝ) : ℝ :=
  (W.real (Kc .H (max g.1 g0.1)) - W.real (Kc .H (min g.1 g0.1))) +
    (W.real (Kc .C (max g.2 g0.2)) - W.real (Kc .C (min g.2 g0.2)))

lemma gmsm_K2_eq (g : ℝ × ℝ) : K2 g = Kc .H g.1 ∩ Kc .C g.2 := rfl

lemma gmsm_lo_sub (g g0 : ℝ × ℝ) : K2 (min g.1 g0.1, min g.2 g0.2) ⊆ K2 g :=
  K2_mono fun b => by cases b <;> [exact min_le_left _ _; exact min_le_left _ _]

lemma gmsm_lo_sub' (g g0 : ℝ × ℝ) : K2 (min g.1 g0.1, min g.2 g0.2) ⊆ K2 g0 :=
  K2_mono fun b => by cases b <;> [exact min_le_right _ _; exact min_le_right _ _]

lemma gmsm_sub_hi (g g0 : ℝ × ℝ) : K2 g ⊆ K2 (max g.1 g0.1, max g.2 g0.2) :=
  K2_mono fun b => by cases b <;> [exact le_max_left _ _; exact le_max_left _ _]

lemma gmsm_sub_hi' (g g0 : ℝ × ℝ) : K2 g0 ⊆ K2 (max g.1 g0.1, max g.2 g0.2) :=
  K2_mono fun b => by cases b <;> [exact le_max_right _ _; exact le_max_right _ _]

lemma gmsm_real_diff_le_u (g g0 : ℝ × ℝ) :
    W.real (K2 (max g.1 g0.1, max g.2 g0.2) \ K2 (min g.1 g0.1, min g.2 g0.2)) ≤ gmsm_u W g0 g := by
  have hsub : K2 (max g.1 g0.1, max g.2 g0.2) \ K2 (min g.1 g0.1, min g.2 g0.2) ⊆
      (Kc .H (max g.1 g0.1) \ Kc .H (min g.1 g0.1)) ∪
        (Kc .C (max g.2 g0.2) \ Kc .C (min g.2 g0.2)) := by
    rintro γ ⟨⟨h1, h2⟩, h3⟩
    by_cases hH : γ ∈ Kc .H (min g.1 g0.1)
    · exact Or.inr ⟨h2, fun hC => h3 ⟨hH, hC⟩⟩
    · exact Or.inl ⟨h1, hH⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (le_of_eq ?_))
  rw [gmsm_u, measureReal_sdiff (Kc_mono _ (min_le_max)) (isClosed_Kc _ _).measurableSet,
    measureReal_sdiff (Kc_mono _ (min_le_max)) (isClosed_Kc _ _).measurableSet]

lemma gmsm_u_self (g0 : ℝ × ℝ) : gmsm_u W g0 g0 = 0 := by
  simp [gmsm_u]

lemma gmsm_continuous_u (hG : ∀ b, Continuous fun c : ℝ => W.real (Kc b c)) (g0 : ℝ × ℝ) :
    Continuous (gmsm_u W g0) := by
  unfold gmsm_u
  have h1 : Continuous fun g : ℝ × ℝ => g.1 := continuous_fst
  have h2 : Continuous fun g : ℝ × ℝ => g.2 := continuous_snd
  exact (((hG .H).comp (h1.max continuous_const)).sub ((hG .H).comp (h1.min continuous_const))).add
    (((hG .C).comp (h2.max continuous_const)).sub ((hG .C).comp (h2.min continuous_const)))

/-- Set integrals over `K2 g` and `K2 g₀` differ by at most `2 M u(g)`. -/
lemma gmsm_setIntegral_K2_sub {f : PathT → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ w, |f w| ≤ M) (g g0 : ℝ × ℝ) :
    |∫ w in K2 g, f w ∂W - ∫ w in K2 g0, f w ∂W| ≤ 2 * M * gmsm_u W g0 g := by
  set lo : ℝ × ℝ := (min g.1 g0.1, min g.2 g0.2)
  set hi : ℝ × ℝ := (max g.1 g0.1, max g.2 g0.2)
  have hlo : MeasurableSet (K2 lo) := (isClosed_K2 _).measurableSet
  have hint : ∀ A : Set PathT, IntegrableOn f A W := fun A =>
    (Integrable.of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hM w)).integrableOn
  have hbound : ∀ A : Set PathT, A ⊆ K2 hi \ K2 lo → |∫ w in A, f w ∂W| ≤ M * gmsm_u W g0 g :=
    fun A hA => by
      have := norm_setIntegral_le_of_norm_le_const (μ := W) (s := A) (C := M) (f := f)
        (measure_lt_top _ _) (fun w _ => by rw [Real.norm_eq_abs]; exact hM w)
      rw [Real.norm_eq_abs] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hM 0)))
      exact (measureReal_mono hA).trans (gmsm_real_diff_le_u g g0)
  have e1 := setIntegral_sdiff hlo (hint (K2 g)) (gmsm_lo_sub g g0)
  have e2 := setIntegral_sdiff hlo (hint (K2 g0)) (gmsm_lo_sub' g g0)
  have b1 := hbound (K2 g \ K2 lo) (sdiff_subset_sdiff_left (gmsm_sub_hi g g0))
  have b2 := hbound (K2 g0 \ K2 lo) (sdiff_subset_sdiff_left (gmsm_sub_hi' g g0))
  rw [e1] at b1
  rw [e2] at b2
  have := abs_sub_le (∫ w in K2 g, f w ∂W - ∫ w in K2 lo, f w ∂W) 0
    (∫ w in K2 g0, f w ∂W - ∫ w in K2 lo, f w ∂W)
  rw [sub_zero, zero_sub, abs_neg] at this
  have e : ∫ w in K2 g, f w ∂W - ∫ w in K2 g0, f w ∂W =
      (∫ w in K2 g, f w ∂W - ∫ w in K2 lo, f w ∂W) -
        (∫ w in K2 g0, f w ∂W - ∫ w in K2 lo, f w ∂W) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

lemma gmsm_continuous_K2 (hG : ∀ b, Continuous fun c : ℝ => W.real (Kc b c)) :
    Continuous fun g : ℝ × ℝ => W.real (K2 g) := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  have hu : Tendsto (fun g => 2 * 1 * gmsm_u W g0 g) (𝓝 g0) (𝓝 0) := by
    have := ((gmsm_continuous_u hG g0).tendsto g0).const_mul (2 * 1)
    rwa [gmsm_u_self, mul_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) hu)
  have := gmsm_setIntegral_K2_sub (W := W) (f := fun _ => (1 : ℝ)) measurable_const
    (M := 1) (fun _ => by simp) g g0
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
  rw [Real.norm_eq_abs, mul_one]
  exact this

/-- The numerator of `Q`. -/
def gmsm_N (W : Measure PathT) (ζ : ℝ) (F : PathT →ᵇ ℝ) (γ : PathT) : ℝ :=
  ∫ w in stayZ (γ (gmsm_tm ζ)) ζ, F (gmsm_spl ζ γ w) ∂W

lemma gmsm_continuous_N (hG : ∀ b, Continuous fun c : ℝ => W.real (Kc b c)) (ζ : ℝ)
    (F : PathT →ᵇ ℝ) : Continuous (gmsm_N W ζ F) := by
  refine continuous_iff_continuousAt.2 fun γ0 => ?_
  set g : PathT → ℝ × ℝ := fun γ => (√(1 - ζ))⁻¹ • γ (gmsm_tm ζ) with hg
  have hgc : Continuous g :=
    (continuous_eval_const (gmsm_tm ζ) : Continuous fun γ : PathT => γ (gmsm_tm ζ)).const_smul ((√(1 - ζ))⁻¹)
  set S0 := stayZ (γ0 (gmsm_tm ζ)) ζ
  -- the fixed-set part
  set N0 : PathT → ℝ := fun γ => ∫ w in S0, F (gmsm_spl ζ γ w) ∂W
  have hN0 : Continuous N0 := by
    refine continuous_of_dominated (bound := fun _ => ‖F‖) (fun γ => ?_) (fun γ => ?_)
      (integrable_const _) (Eventually.of_forall fun w => ?_)
    · exact (F.continuous.comp ((gmsm_continuous_spl ζ).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun w => F.norm_coe_le_norm _
    · exact F.continuous.comp ((gmsm_continuous_spl ζ).comp (continuous_id.prodMk continuous_const))
  have hu : Tendsto (fun γ => 2 * ‖F‖ * gmsm_u W (g γ0) (g γ) + |N0 γ - N0 γ0|) (𝓝 γ0) (𝓝 0) := by
    have h1 : Tendsto (fun γ => 2 * ‖F‖ * gmsm_u W (g γ0) (g γ)) (𝓝 γ0) (𝓝 0) := by
      have := (((gmsm_continuous_u hG (g γ0)).comp hgc).tendsto γ0).const_mul (2 * ‖F‖)
      simp only [Function.comp_apply, gmsm_u_self, mul_zero] at this
      exact this
    have h2 : Tendsto (fun γ => |N0 γ - N0 γ0|) (𝓝 γ0) (𝓝 0) := by
      have := ((hN0.tendsto γ0).sub_const (N0 γ0)).abs
      simpa using this
    simpa using h1.add h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hu)
  rw [Real.norm_eq_abs]
  have hsplit : gmsm_N W ζ F γ - gmsm_N W ζ F γ0 =
      (∫ w in K2 (g γ), F (gmsm_spl ζ γ w) ∂W - ∫ w in K2 (g γ0), F (gmsm_spl ζ γ w) ∂W) +
        (N0 γ - N0 γ0) := by
    simp only [gmsm_N, stayZ, N0, S0, g]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact gmsm_setIntegral_K2_sub (F.continuous.comp ((gmsm_continuous_spl ζ).comp
      (continuous_const.prodMk continuous_id))).measurable
    (fun w => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _) (g γ) (g γ0)

/-- **Continuity of the kernel.** -/
lemma gmsm_continuousAt_Q (hG : ∀ b, Continuous fun c : ℝ => W.real (Kc b c)) (ζ : ℝ)
    (F : PathT →ᵇ ℝ) {γ0 : PathT} (hD : W.real (stayZ (γ0 (gmsm_tm ζ)) ζ) ≠ 0) :
    ContinuousAt (gmsm_Q W ζ F) γ0 := by
  have hD' : Continuous fun γ : PathT => W.real (stayZ (γ (gmsm_tm ζ)) ζ) :=
    (gmsm_continuous_K2 hG).comp
      ((continuous_eval_const (gmsm_tm ζ) : Continuous fun γ : PathT => γ (gmsm_tm ζ)).const_smul ((√(1 - ζ))⁻¹))
  have : gmsm_Q W ζ F = fun γ => gmsm_N W ζ F γ / W.real (stayZ (γ (gmsm_tm ζ)) ζ) := by
    funext γ; rfl
  rw [this]
  exact ((gmsm_continuous_N hG ζ F).continuousAt).div hD'.continuousAt hD

end PS
end GMS
