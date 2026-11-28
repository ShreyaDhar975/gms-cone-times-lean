import GMSConeTimes.Walk

/-!
# The limit `Z = (U, V)` is the correlated Brownian motion of eq. `eqn-bm-cov`

For `p ∈ [0, 1/2]` and each time `t`:
`Var U(t) = Var V(t) = (1−p)/2 · |t|` and `Cov(U(t), V(t)) = p/2 · |t|`.
-/

open Sheffield MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace GMS

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

lemma covariance_congr_ae {X X' Y Y' : Ω' → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  apply integral_congr_ae
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- Covariances of `(Y + X)/2` and `(Y − X)/2` for uncorrelated `X`, `Y`. -/
lemma cov_half_sum_diff {X Y : Ω' → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (h0 : cov[X, Y; P] = 0) :
    cov[fun ω => (Y ω + X ω) / 2, fun ω => (Y ω + X ω) / 2; P] =
        (cov[X, X; P] + cov[Y, Y; P]) / 4 ∧
      cov[fun ω => (Y ω - X ω) / 2, fun ω => (Y ω - X ω) / 2; P] =
        (cov[X, X; P] + cov[Y, Y; P]) / 4 ∧
      cov[fun ω => (Y ω + X ω) / 2, fun ω => (Y ω - X ω) / 2; P] =
        (cov[Y, Y; P] - cov[X, X; P]) / 4 := by
  have h0' : cov[Y, X; P] = 0 := by rw [covariance_comm]; exact h0
  have hs : (fun ω => Y ω + X ω) = Y + X := rfl
  have hd : (fun ω => Y ω - X ω) = Y - X := rfl
  simp only [covariance_fun_div_left, covariance_fun_div_right, hs, hd]
  rw [covariance_add_left hY hX (hY.add hX), covariance_add_right hY hY hX,
    covariance_add_right hX hY hX, covariance_sub_left hY hX (hY.sub hX),
    covariance_sub_right hY hY hX, covariance_sub_right hX hY hX,
    covariance_add_left hY hX (hY.sub hX), covariance_sub_right hY hY hX,
    covariance_sub_right hX hY hX, h0, h0']
  refine ⟨by ring, by ring, by ring⟩

/-- `cov[B s, B' t] = 0` for two independent Brownian motions. -/
lemma cov_indep_bm (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) {i j : Fin 4} (hij : i ≠ j)
    (s t : ℝ≥0) : cov[B i s, B j t; P] = 0 := by
  have hpair := hind.indepFun hij
  have hcomp := hpair.comp (measurable_pi_apply s) (measurable_pi_apply t)
  exact hcomp.covariance_eq_zero ((hB i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    ((hB j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

lemma cov_bm_self (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B P) (t : ℝ≥0) :
    cov[B t, B t; P] = t := by
  rw [hB.covariance_eval]; simp

/-- **Eq. `eqn-bm-cov`**: for `p ∈ [0, 1/2]` and `t ∈ [−T, T]`, the limit path
`Z = (U, V) = Zlimit B p T` satisfies `Var U(t) = Var V(t) = (1−p)/2 · |t|` and
`Cov(U(t), V(t)) = p/2 · |t|`. -/
theorem Zlimit_cov (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) {T : ℝ}
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (t : Set.Icc (-T) T) :
    cov[fun ω => (Zlimit B p T ω t).1, fun ω => (Zlimit B p T ω t).1; P] =
        (1 - p) / 2 * |(t : ℝ)| ∧
      cov[fun ω => (Zlimit B p T ω t).2, fun ω => (Zlimit B p T ω t).2; P] =
        (1 - p) / 2 * |(t : ℝ)| ∧
      cov[fun ω => (Zlimit B p T ω t).1, fun ω => (Zlimit B p T ω t).2; P] =
        p / 2 * |(t : ℝ)| := by
  have hα : alpha p = 1 - 2 * p := by unfold alpha; rw [max_eq_left]; linarith
  have hae := Sheffield.Proved.BM.ae_bmRaw_continuous P B hB (alpha p) T
  -- a.e., `Z(t) = Lmap (bmRaw …)`
  have hZ : ∀ᵐ ω ∂P, Zlimit B p T ω t = Lmap (Sheffield.Proved.BM.bmRaw B (alpha p) T ω t) := by
    filter_upwards [hae] with ω hω
    simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw B (alpha p) T ω hω t]
  -- the two Brownian coordinates used at time `t`, with their indices and times
  obtain ⟨i, j, hij, s₁, s₂, hs₁, hs₂, hraw⟩ : ∃ (i j : Fin 4), i ≠ j ∧ ∃ s₁ s₂ : ℝ≥0,
      (s₁ : ℝ) = (1 - 2 * p) * |(t : ℝ)| ∧ (s₂ : ℝ) = |(t : ℝ)| ∧
      ∀ ω, Sheffield.Proved.BM.bmRaw B (alpha p) T ω t = (B i s₁ ω, B j s₂ ω) := by
    have h12 : 0 ≤ 1 - 2 * (p : ℝ) := by linarith
    by_cases ht : 0 ≤ (t : ℝ)
    · refine ⟨0, 1, by decide, Real.toNNReal (alpha p * t), Real.toNNReal t, ?_, ?_, ?_⟩
      · rw [hα, Real.coe_toNNReal _ (mul_nonneg h12 ht), abs_of_nonneg ht]
      · rw [Real.coe_toNNReal _ ht, abs_of_nonneg ht]
      · intro ω; simp [Sheffield.Proved.BM.bmRaw, ht]
    · push Not at ht
      refine ⟨2, 3, by decide, Real.toNNReal (alpha p * -t), Real.toNNReal (-t), ?_, ?_, ?_⟩
      · rw [hα, Real.coe_toNNReal _ (mul_nonneg h12 (by linarith)), abs_of_neg ht]
      · rw [Real.coe_toNNReal _ (by linarith), abs_of_neg ht]
      · intro ω; simp [Sheffield.Proved.BM.bmRaw, not_le.mpr ht]
  set X : Ω' → ℝ := B i s₁
  set Y : Ω' → ℝ := B j s₂
  have hU : (fun ω => (Zlimit B p T ω t).1) =ᵐ[P] fun ω => (Y ω + X ω) / 2 := by
    filter_upwards [hZ] with ω hω; rw [hω, hraw]; rfl
  have hV : (fun ω => (Zlimit B p T ω t).2) =ᵐ[P] fun ω => (Y ω - X ω) / 2 := by
    filter_upwards [hZ] with ω hω; rw [hω, hraw]; rfl
  rw [covariance_congr_ae hU hU, covariance_congr_ae hV hV, covariance_congr_ae hU hV]
  have hX2 : MemLp X 2 P := ((hB i).isGaussianProcess.hasGaussianLaw_eval s₁).memLp_two
  have hY2 : MemLp Y 2 P := ((hB j).isGaussianProcess.hasGaussianLaw_eval s₂).memLp_two
  obtain ⟨h1, h2, h3⟩ := cov_half_sum_diff hX2 hY2 (cov_indep_bm B hB hind hij s₁ s₂)
  rw [h1, h2, h3, cov_bm_self _ (hB i), cov_bm_self _ (hB j), hs₁, hs₂]
  refine ⟨by ring, by ring, by ring⟩

end GMS
