import GMSConeTimes.NBCell

/-!
# §5.4: the estimate on one cell

`cell_estimate`: for a cell `Goodc` of good pasts (with lower corner `g` of the threshold
`w = h/√L`), `|∫_{J'∩Goodc} F(Zⁿ) − (∫F dM̂) P(J'∩Goodc)| ≤ (3η + Err) P(J'∩Goodc)`, given the path
comparison (`Err`), the weighted transfers at this `L`, the continuity modulus `σ` of `u` and the
imported meander limit at `(√(1−s₀) g, s₀)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

lemma setInt_mono_bound (ν : Measure PathT) [IsFiniteMeasure ν] {Φ : PathT →ᵇ ℝ} {K : ℝ}
    (hΦ0 : ∀ γ, 0 ≤ Φ γ) (hΦK : ∀ γ, Φ γ ≤ K) {A B : Set PathT} (hAB : A ⊆ B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ γ in A, Φ γ ∂ν ≤ ∫ γ in B, Φ γ ∂ν ∧
      ∫ γ in B, Φ γ ∂ν ≤ ∫ γ in A, Φ γ ∂ν + K * ((ν B).toReal - (ν A).toReal) := by
  have hU : B = A ∪ (B \ A) := (Set.union_diff_cancel hAB).symm
  have hint : ∀ S, IntegrableOn Φ S ν := fun S => (Φ.integrable ν).integrableOn
  have e : ∫ γ in B, Φ γ ∂ν = ∫ γ in A, Φ γ ∂ν + ∫ γ in B \ A, Φ γ ∂ν := by
    conv_lhs => rw [hU]
    exact setIntegral_union Set.disjoint_sdiff_right (hB.diff hA) (hint _) (hint _)
  have h0 : 0 ≤ ∫ γ in B \ A, Φ γ ∂ν := setIntegral_nonneg (hB.diff hA) fun γ _ => hΦ0 γ
  have hK0 : 0 ≤ K := (hΦ0 (0 : PathT)).trans (hΦK 0)
  have h1 : ∫ γ in B \ A, Φ γ ∂ν ≤ K * ν.real (B \ A) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := B \ A) (f := fun γ => Φ γ)
      (C := K) (measure_lt_top _ _) fun γ _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 γ)]; exact hΦK γ
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)
  rw [measureReal_diff hAB hA] at h1
  simp only [measureReal_def] at h1
  constructor <;> linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The functional `γ ↦ F(negHalf (Γ_{z,s}(γ)))`. -/
def ThetaF (F : PathT →ᵇ ℝ) (z : ℝ × ℝ) {s : ℝ} (hs0 : 0 ≤ s) : PathT →ᵇ ℝ :=
  F.compContinuous ⟨fun γ => negHalf (Gam z s γ), continuous_negHalf.comp (continuous_Gam hs0 z)⟩

lemma ThetaF_apply (F : PathT →ᵇ ℝ) (z : ℝ × ℝ) {s : ℝ} (hs0 : 0 ≤ s) (γ : PathT) :
    ThetaF F z hs0 γ = F (negHalf (Gam z s γ)) := rfl

theorem cell_estimate (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    {n m L : ℕ} (hmn : m ≤ n) (hL : L = n - m) (hL1 : 1 ≤ L)
    {Goodc : Set Seq} (hGm : MeasurableSet Goodc)
    (hGdep : DepOn (Finset.Icc (1 - (m : ℤ)) 0) Goodc)
    {g : ℝ × ℝ} {d s0 Err M Mh η ηT σ r : ℝ} (hs0 : 0 < s0) (hs01 : s0 < 1)
    (hlo : ∀ X ∈ Goodc, (window X (1 - m) 0).burgers = [] ∧
      ∀ b, crd b g * √(L : ℝ) ≤ cO (window X (1 - m) 0) b)
    (hhi : ∀ X ∈ Goodc, ∀ b, (cO (window X (1 - m) 0) b : ℝ) + cF (window X (1 - m) 0) ≤
      crd b (g + kk (2 * d)) * √(L : ℝ))
    (F : PathT →ᵇ ℝ) (hF : LipschitzWith 1 F) (hM : 0 ≤ M) (hFM : ∀ γ, |F γ| ≤ M)
    (hpath : ∀ X ∈ Goodc, (∀ k, Y X k ≠ .flex) →
      dist (negHalf (ZnPath n X 1))
        (negHalf (Gam (√(1 - s0) • g) s0 (ZnPath L (tr (-(m : ℤ)) X) 1))) ≤ Err)
    (hMh : |Mh| ≤ M) (hr : 0 < r) (hη : 0 ≤ η) (hηT : 0 ≤ ηT) (hσ0 : 0 ≤ σ)
    (hsmall1 : σ + ηT ≤ r / 2) (hsmall2 : 4 * M * σ + (2 * M + 1) * ηT ≤ η * r / 2)
    (hur : r ≤ (nuZ P' B p (K2 g)).toReal)
    (hσ : (nuZ P' B p (K2 (g + kk (3 * d)))).toReal - (nuZ P' B p (K2 (g - kk d))).toReal ≤ σ)
    (hmono1 : K2 (g - kk d) ⊆ K2 g) (hmono2 : K2 g ⊆ K2 (g + kk (3 * d)))
    (hI : |∫ γ in K2 g, ThetaF F (√(1 - s0) • g) hs0.le γ ∂(nuZ P' B p) -
      Mh * (nuZ P' B p (K2 g)).toReal| ≤ η * (nuZ P' B p (K2 g)).toReal)
    (hWl1 : (∫ γ in K2 (g - kk d), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) γ ∂(nuZ P' B p)) - ηT ≤
      ∫ X in UpW L g, (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) (ZnPath L X 1) ∂(mu p))
    (hWu1 : ∫ X in UpW L (g + kk (2 * d)), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) (ZnPath L X 1) ∂(mu p) ≤
      (∫ γ in K2 (g + kk (3 * d)), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) γ ∂(nuZ P' B p)) + ηT)
    (hWl0 : (nuZ P' B p (K2 (g - kk d))).toReal - ηT ≤ (mu p (UpW L g)).toReal)
    (hWu0 : (mu p (UpW L (g + kk (2 * d)))).toReal ≤ (nuZ P' B p (K2 (g + kk (3 * d)))).toReal + ηT) :
    |∫ X in {X | (wL X n).burgers = []} ∩ Goodc, F (negHalf (ZnPath n X 1)) ∂(mu p) -
        Mh * (mu p ({X | (wL X n).burgers = []} ∩ Goodc)).toReal| ≤
      (3 * η + Err) * (mu p ({X | (wL X n).burgers = []} ∩ Goodc)).toReal := by
  have hν := nuZ_prob (p := p) B hB
  set ν := nuZ P' B p
  set Θc := ThetaF F (√(1 - s0) • g) hs0.le
  set Θ1 := Θc + BoundedContinuousFunction.const PathT M
  set J' : Set Seq := {X | (wL X n).burgers = []}
  have hJ' : MeasurableSet J' :=
    (depOn_window (a := 1 - n) (b := 0) (fun r => r.burgers = [])).measurableSet
  set S := J' ∩ Goodc
  have hS : MeasurableSet S := hJ'.inter hGm
  set Tm : Seq → Seq := tr (-(m : ℤ))
  set Zf : Seq → PathT := fun X => ZnPath L (Tm X) 1
  have hZf : Measurable Zf := (measurable_ZnPath L).comp (measurable_tr _)
  have hΘ1_0 : ∀ γ, 0 ≤ Θ1 γ := fun γ => by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    have := hFM (negHalf (Gam (√(1 - s0) • g) s0 γ))
    rw [ThetaF_apply]; linarith [(abs_le.1 this).1]
  have hΘ1_K : ∀ γ, Θ1 γ ≤ 2 * M := fun γ => by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    have := hFM (negHalf (Gam (√(1 - s0) • g) s0 γ))
    rw [ThetaF_apply]; linarith [(abs_le.1 this).2]
  set A := ∫ X in S, F (negHalf (ZnPath n X 1)) ∂(mu p)
  set Bv := ∫ X in S, Θc (Zf X) ∂(mu p)
  set Q := (mu p S).toReal
  set Pc := (mu p Goodc).toReal
  set u := (ν (K2 g)).toReal
  set I1 := ∫ γ in K2 g, Θc γ ∂ν
  have hPc : 0 ≤ Pc := ENNReal.toReal_nonneg
  -- integrability
  have hintF : Integrable (fun X => F (negHalf (ZnPath n X 1))) (mu p) := by
    refine Integrable.of_bound (C := ‖F‖) ?_ (Eventually.of_forall fun X => F.norm_coe_le_norm _)
    exact (F.continuous.measurable.comp (continuous_negHalf.measurable.comp
      (measurable_ZnPath n))).aestronglyMeasurable
  have hintΘ : ∀ Θ : PathT →ᵇ ℝ, Integrable (fun X => Θ (Zf X)) (mu p) := fun Θ =>
    Integrable.of_bound (C := ‖Θ‖) (Θ.continuous.measurable.comp hZf).aestronglyMeasurable
      (Eventually.of_forall fun X => Θ.norm_coe_le_norm _)
  -- `|A − B| ≤ Err Q`
  have hAB : |A - Bv| ≤ Err * Q := by
    rw [← integral_sub hintF.integrableOn (hintΘ Θc).integrableOn]
    have := norm_setIntegral_le_of_norm_le_const_ae (μ := mu p) (s := S)
      (f := fun X => F (negHalf (ZnPath n X 1)) - Θc (Zf X)) (C := Err) (measure_lt_top _ _) (by
        rw [ae_restrict_iff' hS]
        filter_upwards [ae_noflex p] with X hX hXS
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hlip := hF.dist_le_mul (negHalf (ZnPath n X 1)) (negHalf (Gam (√(1 - s0) • g) s0 (Zf X)))
        rw [NNReal.coe_one, one_mul] at hlip
        exact hlip.trans (hpath X hXS.2 hX))
    rwa [Real.norm_eq_abs, measureReal_def] at this
  -- `B + M Q = ∫_S Θ1`
  have hBM : Bv + M * Q = ∫ X in S, Θ1 (Zf X) ∂(mu p) := by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (hintΘ Θc).integrableOn (integrable_const M).integrableOn, setIntegral_const,
      smul_eq_mul, measureReal_def, mul_comm M]
  -- the sandwich
  set Slo := Goodc ∩ {X | Tm X ∈ UpW L g}
  set Shi := Goodc ∩ {X | Tm X ∈ UpW L (g + kk (2 * d))}
  have hLnm : L = n - m := hL
  have hlo' : Slo ⊆ S := by
    rintro X ⟨hXG, hXU⟩
    refine ⟨?_, hXG⟩
    obtain ⟨h0, ha⟩ := hlo X hXG
    rw [hLnm] at hXU ha
    exact J_of_future hmn h0 ha hXU
  have hhi' : S ⊆ Shi := by
    rintro X ⟨hXJ, hXG⟩
    refine ⟨hXG, ?_⟩
    have ha := hhi X hXG
    rw [hLnm] at ha ⊢
    exact future_of_J hmn ha hXJ
  have hSlo : MeasurableSet Slo := hGm.inter (measurable_tr _ (measurableSet_UpW L g))
  have hShi : MeasurableSet Shi := hGm.inter (measurable_tr _ (measurableSet_UpW L _))
  have hcongΘ1 : ∀ X X' : Seq, (∀ i ≤ 0, X i = X' i) → Θ1 (ZnPath L X 1) = Θ1 (ZnPath L X' 1) :=
    fun X X' h => by
      simp only [Θ1, Θc, BoundedContinuousFunction.coe_add, Pi.add_apply, ThetaF_apply]
      rw [Gam_Zn_congr h hL1 _ hs0.le hs01]
      rfl
  have hcong1 : ∀ X X' : Seq, (∀ i ≤ 0, X i = X' i) →
      (BoundedContinuousFunction.const PathT (1 : ℝ)) (ZnPath L X 1) =
        (BoundedContinuousFunction.const PathT (1 : ℝ)) (ZnPath L X' 1) := fun _ _ _ => rfl
  have hfut1lo := integral_future (p := p) (m := m) hL1 hGdep Θ1 hcongΘ1 g
  have hfut1hi := integral_future (p := p) (m := m) hL1 hGdep Θ1 hcongΘ1 (g + kk (2 * d))
  have hfut0lo := integral_future (p := p) (m := m) hL1 hGdep _ hcong1 g
  have hfut0hi := integral_future (p := p) (m := m) hL1 hGdep _ hcong1 (g + kk (2 * d))
  simp only [BoundedContinuousFunction.const_apply, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def] at hfut0lo hfut0hi
  have hS1lo : ∫ X in Slo, Θ1 (Zf X) ∂(mu p) ≤ ∫ X in S, Θ1 (Zf X) ∂(mu p) :=
    setIntegral_mono_set (hintΘ Θ1).integrableOn
      (Eventually.of_forall fun X => hΘ1_0 _) (Eventually.of_forall hlo')
  have hS1hi : ∫ X in S, Θ1 (Zf X) ∂(mu p) ≤ ∫ X in Shi, Θ1 (Zf X) ∂(mu p) :=
    setIntegral_mono_set (hintΘ Θ1).integrableOn
      (Eventually.of_forall fun X => hΘ1_0 _) (Eventually.of_forall hhi')
  have hQlo : (mu p Slo).toReal ≤ Q := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hlo')
  have hQhi : Q ≤ (mu p Shi).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hhi')
  -- continuum comparisons
  have hc1 := setInt_mono_bound ν hΘ1_0 hΘ1_K hmono1 (isClosed_K2 _).measurableSet
    (isClosed_K2 _).measurableSet
  have hc2 := setInt_mono_bound ν hΘ1_0 hΘ1_K hmono2 (isClosed_K2 _).measurableSet
    (isClosed_K2 _).measurableSet
  have hu1 : (ν (K2 (g - kk d))).toReal ≤ u := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono hmono1)
  have hu2 : u ≤ (ν (K2 (g + kk (3 * d)))).toReal := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono hmono2)
  have hΘ1g : ∫ γ in K2 g, Θ1 γ ∂ν = I1 + M * u := by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (Θc.integrable ν).integrableOn (integrable_const M).integrableOn,
      setIntegral_const, smul_eq_mul, measureReal_def, mul_comm M]
  -- the numbers
  have hB1 : Pc * (I1 + M * u - 2 * M * σ - ηT) ≤ Bv + M * Q := by
    rw [hBM]
    refine le_trans ?_ hS1lo
    show Pc * _ ≤ ∫ X in Goodc ∩ {X | tr (-(m : ℤ)) X ∈ UpW L g}, Θ1 (ZnPath L (tr (-(m : ℤ)) X) 1) ∂(mu p)
    rw [hfut1lo]
    refine mul_le_mul_of_nonneg_left ?_ hPc
    have : ∫ γ in K2 g, Θ1 γ ∂ν - 2 * M * σ ≤ ∫ γ in K2 (g - kk d), Θ1 γ ∂ν := by
      have := hc1.2
      have h2 : 2 * M * (u - (ν (K2 (g - kk d))).toReal) ≤ 2 * M * σ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hB2 : Bv + M * Q ≤ Pc * (I1 + M * u + 2 * M * σ + ηT) := by
    rw [hBM]
    refine le_trans hS1hi ?_
    show ∫ X in Goodc ∩ {X | tr (-(m : ℤ)) X ∈ UpW L (g + kk (2 * d))},
      Θ1 (ZnPath L (tr (-(m : ℤ)) X) 1) ∂(mu p) ≤ _
    rw [hfut1hi]
    refine mul_le_mul_of_nonneg_left ?_ hPc
    have : ∫ γ in K2 (g + kk (3 * d)), Θ1 γ ∂ν ≤ ∫ γ in K2 g, Θ1 γ ∂ν + 2 * M * σ := by
      have := hc2.2
      have h2 : 2 * M * ((ν (K2 (g + kk (3 * d)))).toReal - u) ≤ 2 * M * σ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hQ1 : Pc * (u - σ - ηT) ≤ Q := by
    refine le_trans ?_ hQlo
    have e : (mu p Slo).toReal = Pc * (mu p (UpW L g)).toReal := hfut0lo
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hPc
  have hQ2 : Q ≤ Pc * (u + σ + ηT) := by
    refine hQhi.trans ?_
    have e : (mu p Shi).toReal = Pc * (mu p (UpW L (g + kk (2 * d)))).toReal := hfut0hi
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hPc
  exact cell_arith hPc hM hMh hr hur hη hAB hB1 hB2 hQ1 hQ2 hI hsmall1 hsmall2 hσ0 hηT

end PS
end GMS
