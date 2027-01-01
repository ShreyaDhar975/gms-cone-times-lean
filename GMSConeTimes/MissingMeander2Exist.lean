import GMSConeTimes.MissingMeander2Limit

/-!
# Lemma `prop-bm-meander`, existence half: the meander satisfies the characterization

Let `W` satisfy `gmsm_Good` and let `M̂` satisfy the uniform meander-limit estimate of
`Imported.MeanderLimit` for `W`. With `a_k = 1/(k+4)`, `z_k = (a_k, a_k)`, `s_k = a_k`, let
`Λ_k` be the law of `negHalf (Γ_{z_k,s_k} w)` under `W(· | stayZ z_k s_k)`.
1. `Λ_k → M̂` against all bounded continuous functions (`gmsm_Lam_tendsto`).
2. (S) and (0) pass to the limit (`gmsm_exist_S0`).
3. Condition 1 follows from the uniform boundary estimates (`gmsm_exist_pos`).
4. Condition 2 follows from the Markov identity for `Λ_k`, continuity of `Q` and the boundary
   estimate (`gmsm_exist_markov`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- `a_k = 1/(k+4)`. -/
def gmsm_ak (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)

/-- `z_k = (a_k, a_k)`. -/
def gmsm_zk (k : ℕ) : ℝ × ℝ := (gmsm_ak k, gmsm_ak k)

lemma gmsm_ak_pos (k : ℕ) : 0 < gmsm_ak k := by unfold gmsm_ak; positivity

lemma gmsm_ak_le (k : ℕ) : gmsm_ak k ≤ 1 / 4 := by
  unfold gmsm_ak
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])

lemma gmsm_ak_tendsto : Tendsto gmsm_ak atTop (𝓝 0) := by
  have : Tendsto (fun k : ℕ => (k : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := this.inv_tendsto_atTop
  refine h.congr fun k => ?_
  simp [gmsm_ak]

lemma gmsm_ak_eventually_le {r : ℝ} (hr : 0 < r) : ∀ᶠ k in atTop, gmsm_ak k ≤ r :=
  (gmsm_ak_tendsto.eventually (gt_mem_nhds hr)).mono fun _ h => h.le

/-- The map `w ↦ negHalf (Γ_{z_k, s_k} w)`. -/
def gmsm_gk (k : ℕ) (w : PathT) : PathT := negHalf (Gam (gmsm_zk k) (gmsm_ak k) w)

lemma gmsm_continuous_gk (k : ℕ) : Continuous (gmsm_gk k) :=
  continuous_negHalf.comp (continuous_Gam (gmsm_ak_pos k).le _)

/-- The conditioned law `Λ_k`. -/
def gmsm_Lam (W : Measure PathT) (k : ℕ) : Measure PathT :=
  (W[|stayZ (gmsm_zk k) (gmsm_ak k)]).map (gmsm_gk k)

variable {W : Measure PathT}

lemma gmsm_stay_pos (hW : gmsm_Good W) (k : ℕ) : 0 < W.real (stayZ (gmsm_zk k) (gmsm_ak k)) := by
  have hs : 0 < √(1 - gmsm_ak k) := Real.sqrt_pos.2 (by linarith [gmsm_ak_le k])
  refine hW.pos _ ?_ ?_ <;>
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, gmsm_zk]
    exact mul_pos (inv_pos.2 hs) (gmsm_ak_pos k)

lemma gmsm_Lam_prob (hW : gmsm_Good W) (k : ℕ) : IsProbabilityMeasure (gmsm_Lam W k) := by
  have := hW.prob
  have h : W (stayZ (gmsm_zk k) (gmsm_ak k)) ≠ 0 := fun h0 => by
    have := gmsm_stay_pos hW k
    rw [measureReal_def, h0] at this
    simp at this
  have := cond_isProbabilityMeasure (μ := W) h
  exact (Measure.isProbabilityMeasure_map_iff (gmsm_continuous_gk k).measurable.aemeasurable).2
    inferInstance

lemma gmsm_integral_Lam (W : Measure PathT) (k : ℕ) {G : PathT → ℝ} (hG : Measurable G) :
    ∫ γ, G γ ∂(gmsm_Lam W k) = (W.real (stayZ (gmsm_zk k) (gmsm_ak k)))⁻¹ *
      ∫ w in stayZ (gmsm_zk k) (gmsm_ak k), G (gmsm_gk k w) ∂W := by
  rw [gmsm_Lam, integral_map (gmsm_continuous_gk k).measurable.aemeasurable hG.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

lemma gmsm_real_Lam_le (hW : gmsm_Good W) (k : ℕ) {A : Set PathT} (hA : MeasurableSet A) {q : ℝ}
    (h : ∫ w in stayZ (gmsm_zk k) (gmsm_ak k), A.indicator (fun _ => (1 : ℝ)) (gmsm_gk k w) ∂W ≤
      q * W.real (stayZ (gmsm_zk k) (gmsm_ak k))) : (gmsm_Lam W k).real A ≤ q := by
  rw [← gmsm_integral_ind _ hA, gmsm_integral_Lam W k (measurable_const.indicator hA)]
  have hp := gmsm_stay_pos hW k
  rw [inv_mul_le_iff₀ hp]
  linarith

/-- The uniform meander-limit estimate of `Imported.MeanderLimit`, for `W` and `M̂`. -/
def gmsm_MLest (W Mhat : Measure PathT) : Prop :=
  ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F → ∀ η : ℝ, 0 < η → ∃ ζ0 : ℝ, 0 < ζ0 ∧
    ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → z.1 ≤ ζ0 → z.2 ≤ ζ0 → ∀ s : ℝ, 0 < s → s ≤ ζ0 →
      |∫ γ in stayZ z s, F (negHalf (Gam z s γ)) ∂W - (∫ γ, F γ ∂Mhat) * (W (stayZ z s)).toReal| ≤
        η * (W (stayZ z s)).toReal

variable {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]

lemma gmsm_Lam_tendsto_lip (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) (F : PathT →ᵇ ℝ)
    (hF : LipschitzWith 1 F) :
    Tendsto (fun k => ∫ γ, F γ ∂(gmsm_Lam W k)) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨ζ0, hζ0, hest⟩ := hML F hF (η / 2) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (gmsm_ak_eventually_le hζ0)
  refine ⟨K, fun k hk => ?_⟩
  have hak := hK k hk
  have h := hest (gmsm_zk k) (gmsm_ak_pos k) (gmsm_ak_pos k) hak hak (gmsm_ak k) (gmsm_ak_pos k) hak
  have hp := gmsm_stay_pos hW k
  rw [← measureReal_def] at h
  rw [Real.dist_eq, gmsm_integral_Lam W k F.continuous.measurable]
  have e : (W.real (stayZ (gmsm_zk k) (gmsm_ak k)))⁻¹ *
      ∫ w in stayZ (gmsm_zk k) (gmsm_ak k), F (gmsm_gk k w) ∂W - ∫ γ, F γ ∂Mhat =
      (W.real (stayZ (gmsm_zk k) (gmsm_ak k)))⁻¹ *
        (∫ w in stayZ (gmsm_zk k) (gmsm_ak k), F (gmsm_gk k w) ∂W -
          (∫ γ, F γ ∂Mhat) * W.real (stayZ (gmsm_zk k) (gmsm_ak k))) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_lt_iff₀ hp]
  exact lt_of_le_of_lt h (by nlinarith)

/-- **Step 1: `Λ_k → M̂` weakly.** -/
lemma gmsm_Lam_tendsto (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) (G : PathT →ᵇ ℝ) :
    Tendsto (fun k => ∫ γ, G γ ∂(gmsm_Lam W k)) atTop (𝓝 (∫ γ, G γ ∂Mhat)) := by
  have hP := gmsm_Lam_prob hW
  set μs : ℕ → ProbabilityMeasure PathT := fun k => ⟨gmsm_Lam W k, hP k⟩
  set M0 : ProbabilityMeasure PathT := ⟨Mhat, inferInstance⟩
  have hT : Tendsto μs atTop (𝓝 M0) := by
    refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 ?_
    intro f ⟨C, hC⟩ ⟨K, hK⟩
    set F : PathT →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hK.continuous⟩ C hC
    set k : ℝ := (K : ℝ) + 1
    have hk : 0 < k := by positivity
    set G' : PathT →ᵇ ℝ := k⁻¹ • F
    have hG : LipschitzWith 1 G' := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [G', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, NNReal.coe_one, one_mul]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk)]
      have h1 := hK.dist_le_mul x y
      rw [Real.dist_eq] at h1
      rw [inv_mul_le_iff₀ hk]
      nlinarith [dist_nonneg (x := x) (y := y)]
    have hGint : ∀ ρ : Measure PathT, ∫ γ, G' γ ∂ρ = k⁻¹ * ∫ γ, f γ ∂ρ := fun ρ => by
      simp only [G', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact integral_const_mul _ _
    have hlim := (gmsm_Lam_tendsto_lip hW hML G' hG).const_mul k
    simp only [hGint, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hlim
    exact hlim
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hT) G

/-! ### Step 2: (S) and (0) -/

lemma gmsm_negHalf_negHalf (γ : PathT) : negHalf (negHalf γ) = negHalf γ := by
  ext1 t
  rw [negHalf_apply, negHalf_apply, negHalf_apply, rhoN_of_nonpos _ (min_le_right (t : ℝ) 0)]

lemma gmsm_gk_t0 (k : ℕ) (w : PathT) : gmsm_gk k w gmsm_t0 = √(1 - gmsm_ak k) • w gmsm_t0 := by
  have hs := gmsm_ak_pos k
  have hs1 : gmsm_ak k < 1 := by linarith [gmsm_ak_le k]
  rw [gmsm_gk, negHalf_apply, rhoN_of_nonpos _ (by simp [gmsm_t0]), Gam_apply]
  have h1 : phiS (gmsm_ak k) gmsm_t0 = 0 := by simp [phiS, gmsm_t0]
  have h2 : rhoS (gmsm_ak k) gmsm_t0 = gmsm_t0 := by
    apply Subtype.ext
    rw [coe_rhoS hs.le hs1]
    simp only [gmsm_t0]
    rw [min_eq_right (by linarith), neg_add_cancel, zero_div]
  rw [h1, h2, zero_smul, zero_add]

lemma gmsm_exist_S0 (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) :
    (∀ᵐ γ ∂Mhat, negHalf γ = γ) ∧ (∀ᵐ γ ∂Mhat, γ gmsm_t0 = 0) := by
  have := hW.prob
  have hψc : Continuous fun γ : PathT => min 1 (dist (negHalf γ) γ + ‖γ gmsm_t0‖) :=
    continuous_const.min ((continuous_negHalf.dist continuous_id).add
      (continuous_norm.comp (continuous_eval_const _)))
  have hψb : ∀ γ : PathT, |min 1 (dist (negHalf γ) γ + ‖γ gmsm_t0‖)| ≤ 1 := fun γ => by
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]; exact min_le_left _ _
  set ψ := gmsm_mkB _ hψc 1 hψb
  have hk : ∀ k, ∫ γ, ψ γ ∂(gmsm_Lam W k) = 0 := fun k => by
    rw [gmsm_integral_Lam W k ψ.continuous.measurable]
    have : ∫ w in stayZ (gmsm_zk k) (gmsm_ak k), ψ (gmsm_gk k w) ∂W = 0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [hW.zero] with w hw
      simp only [ψ, gmsm_mkB_apply, Pi.zero_apply]
      rw [gmsm_gk_t0, hw, smul_zero, norm_zero, add_zero, gmsm_gk, gmsm_negHalf_negHalf,
        dist_self, min_eq_right zero_le_one]
    rw [this, mul_zero]
  have hlim := gmsm_Lam_tendsto hW hML ψ
  simp only [hk] at hlim
  have h0 : ∫ γ, ψ γ ∂Mhat = 0 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun γ => le_min zero_le_one (by positivity))
    (gmsm_int_of_bound ψ.continuous.measurable 1 hψb)).1 h0
  have hae' : ∀ᵐ γ ∂Mhat, dist (negHalf γ) γ + ‖γ gmsm_t0‖ = 0 := by
    filter_upwards [hae] with γ hγ
    simp only [ψ, gmsm_mkB_apply, Pi.zero_apply] at hγ
    rcases min_choice 1 (dist (negHalf γ) γ + ‖γ gmsm_t0‖) with h | h
    · rw [h] at hγ; norm_num at hγ
    · rwa [h] at hγ
  constructor
  · filter_upwards [hae'] with γ hγ
    exact dist_eq_zero.1 (by linarith [dist_nonneg (x := negHalf γ) (y := γ), norm_nonneg (γ gmsm_t0)])
  · filter_upwards [hae'] with γ hγ
    exact norm_eq_zero.1 (by linarith [dist_nonneg (x := negHalf γ) (y := γ), norm_nonneg (γ gmsm_t0)])

/-! ### Steps 3–4: conditions 1 and 2 -/

lemma gmsm_tm_neg (t : Set.Icc (-1 : ℝ) 1) : gmsm_tm (-(t : ℝ)) = t := by
  apply Subtype.ext
  simp only [gmsm_tm]
  rw [neg_neg, Set.projIcc_of_mem _ t.2]

lemma gmsm_unif_tm (hW : gmsm_Good W) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (b : Burger) :
    ∀ q : ℝ, 0 < q → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop,
      (gmsm_Lam W k).real {γ : PathT | crd b (γ (gmsm_tm ζ)) < ε} ≤ q := by
  intro q hq
  obtain ⟨ε, hε, h⟩ := gmsm_bdry hW hζ0 hζ1 b hq
  refine ⟨ε, hε, ?_⟩
  filter_upwards [gmsm_ak_eventually_le (show 0 < ζ / 2 by linarith)] with k hk
  exact gmsm_real_Lam_le hW k
    (isOpen_lt ((crdC b).continuous.comp (continuous_eval_const _)) continuous_const).measurableSet
    (h _ (gmsm_ak_pos k) (gmsm_ak_pos k) _ (gmsm_ak_pos k) hk)

lemma gmsm_exist_pos (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) (t : Set.Icc (-1 : ℝ) 1)
    (ht : (t : ℝ) < 0) : ∀ᵐ γ ∂Mhat, 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  have hP := gmsm_Lam_prob hW
  have hconv := gmsm_Lam_tendsto hW hML
  have key : ∀ b : Burger, ∀ᵐ γ ∂Mhat, 0 < crd b (γ t) := fun b => by
    refine gmsm_pos_of_unif hconv t b ?_
    rcases eq_or_lt_of_le t.2.1 with h1 | h1
    · have htN : t = tNeg := Subtype.ext h1.symm
      subst htN
      intro q hq
      obtain ⟨ε, hε, h⟩ := gmsm_bdry_end hW b hq
      refine ⟨ε, hε, Eventually.of_forall fun k => ?_⟩
      exact gmsm_real_Lam_le hW k
        (isOpen_lt ((crdC b).continuous.comp (continuous_eval_const _)) continuous_const).measurableSet
        (h _ (gmsm_ak_pos k) (gmsm_ak_pos k) _ (gmsm_ak_pos k) ((gmsm_ak_le k).trans (by norm_num)))
    · have := gmsm_unif_tm hW (ζ := -(t : ℝ)) (by linarith) (by linarith) b
      rwa [gmsm_tm_neg] at this
  filter_upwards [key .H, key .C] with γ h1 h2
  exact ⟨h1, h2⟩

lemma gmsm_exist_markov (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) {ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) (f F : PathT →ᵇ ℝ) :
    ∫ γ, f (gmsm_past ζ γ) * F γ ∂Mhat = ∫ γ, f (gmsm_past ζ γ) * gmsm_Q W ζ F γ ∂Mhat := by
  have := hW.prob
  have hP := gmsm_Lam_prob hW
  have hfm : Measurable fun γ => f (gmsm_past ζ γ) :=
    (f.continuous.comp (gmsm_continuous_past ζ)).measurable
  refine gmsm_markov_limit (gmsm_Lam_tendsto hW hML) ζ f F (gmsm_Q W ζ F)
    (gmsm_measurable_Q W ζ F) (gmsm_abs_Q_le W ζ F) (fun γ h1 h2 => ?_) ?_
    (fun b => gmsm_unif_tm hW hζ0 hζ1 b)
  · refine gmsm_continuousAt_Q hW.cont ζ F (ne_of_gt (hW.pos _ ?_ ?_))
    all_goals
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith))) (by assumption)
  · filter_upwards [gmsm_ak_eventually_le (show 0 < ζ / 2 by linarith)] with k hk
    rw [gmsm_integral_Lam W k (G := fun γ => f (gmsm_past ζ γ) * F γ)
        (hfm.mul F.continuous.measurable),
      gmsm_integral_Lam W k (G := fun γ => f (gmsm_past ζ γ) * gmsm_Q W ζ F γ)
        (hfm.mul (gmsm_measurable_Q W ζ F))]
    congr 1
    exact gmsm_markov_int hW (gmsm_ak_pos k) (by linarith) hζ1 (gmsm_zk k) f F

/-- **Existence (abstract form).** -/
theorem gmsm_exist (hW : gmsm_Good W) (hML : gmsm_MLest W Mhat) :
    gmsm_IsQuadrantMeander W Mhat := by
  obtain ⟨hS, h0⟩ := gmsm_exist_S0 hW hML
  exact ⟨inferInstance, hS, h0, fun t ht => gmsm_exist_pos hW hML t ht,
    fun ζ hζ0 hζ1 f F => gmsm_exist_markov hW hML hζ0 hζ1 f F⟩

end PS
end GMS
