import GMSConeTimes.AppNBIPath

/-!
# Appendix A: weighted forward transfers for the intrinsic path

For a bounded continuous `Φ ≥ 0` depending only on negative times and `1`-Lipschitz there
(as `ThetaF F z s + M` is, `ThetaF_close`):
* `WT_lowerB`: `E[Φ(IPath L); LowWB L (w + 2κ) 0] ≥ E[Φ(Z(Bs B)); K2 w] − η` eventually;
* `WT_upperB`: `E[Φ(IPath L); UpWB L w] ≤ E[Φ(Z(Bs B)); K2 (w + 2κ)] + η` eventually.
Proof: the weighted versions of `T1B`, `T2B` (via `burger_limit` for `reflT (Φ χ)`), then
`IPath_close` off the bad events `BadF` (`tendsto_BadF`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### The two inclusions (from the proofs of `T1B`, `T2B`) -/

lemma incl_lowB {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {w : ℝ × ℝ} {δ κ : ℝ}
    (hκ : 0 < κ) (hΦ : 0 < PhiLow w δ κ (refl (ZnPath L X 1)))
    (hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ)) : X ∈ LowWB L (w + kk (2 * κ)) δ := by
  obtain ⟨hN, he⟩ := PhiLow_pos hκ hΦ
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  intro b
  rw [crd_add_kk]
  have hj : ∀ j : ℤ, 0 ≤ j → j ≤ L → -(dB X b j : ℝ) ≤ (crd b w + κ) * √(L : ℝ) := by
    intro j hj1 hj2
    obtain ⟨t, ht, hdt⟩ := refl_Zn_pos hL hX b hj1 hj2
    have := N2_lt hN b t ht
    rw [hdt]
    nlinarith
  have hc : 0 ≤ (crd b w + κ) * √(L : ℝ) := by
    have := hj 0 le_rfl (by omega)
    simpa [dB_zero] using this
  have hO := cO_le_of_walk hX b L _ hc hj
  refine ⟨by nlinarith, ?_⟩
  have h1 := cB_sub_cO_ge hX b L
  rw [refl_Zn_tNeg hL hX b] at h1
  have h2 := eN_gt he b
  have h3 : √(L : ℝ) * (δ + κ) < √(L : ℝ) * (crd b w + crd b (refl (ZnPath L X 1) tNeg)) :=
    mul_lt_mul_of_pos_left h2 hsL
  nlinarith

lemma incl_upB {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {w : ℝ × ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hXU : X ∈ UpWB L w) (hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ)) :
    PhiUp (w + kk κ) κ (refl (ZnPath L X 1)) = 1 := by
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  refine PhiUp_one hκ (N2_le_zero fun t ht b => ?_)
  rw [crd_add_kk, refl_apply]
  have ht' : (0 : ℝ) ≤ -(t : ℝ) := by linarith
  have hwalk : ∀ j : ℤ, 0 ≤ j → j ≤ L → -((crd b w + κ) * √(L : ℝ)) ≤ dB X b j := by
    intro j hj0 hjL
    have h1 := neg_dB_le hX b hj0 hjL (m := L)
    have h2 := hXU b
    nlinarith
  have := crd_Zn_ge hL hX b hwalk ⟨-(t : ℝ), neg_mem⟩ ht'
  rw [show -((crd b w + κ) * √(L : ℝ)) / √(L : ℝ) = -(crd b w + κ) by field_simp] at this
  linarith

/-! ### Weighted transfers -/

variable {p : unitInterval}
variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Lipschitz on negative times. -/
def NegLip (Φ : PathT →ᵇ ℝ) : Prop :=
  ∀ γ γ' : PathT, ∀ e : ℝ, 0 ≤ e → (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ‖γ t - γ' t‖ ≤ e) →
    |Φ γ - Φ γ'| ≤ e

lemma le_norm_bcf (Φ : PathT →ᵇ ℝ) (γ : PathT) : Φ γ ≤ ‖Φ‖ :=
  (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (Φ.norm_coe_le_norm γ))

lemma integrable_IPath (Φ : PathT →ᵇ ℝ) (L : ℕ) :
    Integrable (fun X => Φ (IPath L X)) (mu p) :=
  Integrable.of_bound (C := ‖Φ‖) (Φ.continuous.measurable.comp (measurable_IPath L)).aestronglyMeasurable
    (Eventually.of_forall fun X => Φ.norm_coe_le_norm _)

lemma integrable_reflZn (Φ : PathT →ᵇ ℝ) (L : ℕ) :
    Integrable (fun X => reflT Φ (ZnPath L X 1)) (mu p) :=
  Integrable.of_bound (C := ‖reflT Φ‖)
    ((reflT Φ).continuous.measurable.comp (measurable_ZnPath1 L)).aestronglyMeasurable
    (Eventually.of_forall fun X => (reflT Φ).norm_coe_le_norm _)

lemma mul_negOnly {Φ χ : PathT →ᵇ ℝ} (hΦ : NegOnly Φ) (hχ : NegOnly χ) : NegOnly (Φ * χ) :=
  fun γ γ' h => by
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply]; rw [hΦ γ γ' h, hχ γ γ' h]

lemma ind_le_one {A : Set Seq} (X : Seq) : 0 ≤ A.indicator (1 : Seq → ℝ) X :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) X

set_option maxHeartbeats 800000 in
theorem WT_lowerB (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ) (hΦn : NegOnly Φ) (hΦl : NegLip Φ)
    (w : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (∫ γ in K2 w, Φ γ ∂(nuZ P' (Bs B) p)) - η ≤
      ∫ X in LowWB L (w + kk (2 * κ)) 0, Φ (IPath L X) ∂(mu p) := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  set M := ‖Φ‖
  have hM : 0 ≤ M := norm_nonneg _
  set χ := PhiLow w (-2 * κ) κ
  set Ψ : PathT →ᵇ ℝ := Φ * χ
  have hlim := burger_limit p 1 one_pos P' B hB hind (reflT Ψ)
  rw [integral_reflT B hB p (mul_negOnly hΦn (negOnly_PhiLow w _ κ)),
    integral_nuZ (Bs B) (hB_s hB)] at hlim
  have hc : ∫ γ in K2 w, Φ γ ∂ν ≤ ∫ γ, Ψ γ ∂ν := by
    have e : ∫ γ in K2 w, Φ γ ∂ν = ∫ γ in K2 w, Ψ γ ∂ν := by
      refine setIntegral_congr_fun (isClosed_K2 w).measurableSet fun γ hγ => ?_
      have hγ' := K2_sub_Klow (κ := κ) w hγ
      simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply, χ]
      rw [PhiLow_one hκ hγ'.1 hγ'.2, mul_one]
    rw [e]
    refine setIntegral_le_integral (Ψ.integrable _) (Eventually.of_forall fun γ => ?_)
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    exact mul_nonneg (hΦ0 γ) (mkT_nonneg _ _ γ)
  set κ' := η / 4
  have hκ' : 0 < κ' := by positivity
  set S := fun L : ℕ => LowWB L (w + kk (2 * κ)) 0
  -- the pointwise bound
  have hpt : ∀ L : ℕ, 1 ≤ L → ∀ᵐ X ∂(mu p), reflT Ψ (ZnPath L X 1) ≤
      (S L).indicator (fun X => Φ (IPath L X)) X + κ' +
        2 * M * ((BadF L κ).indicator 1 X + (BadF L κ').indicator 1 X) := by
    intro L hL
    filter_upwards [ae_noflex p] with X hX
    rw [reflT_apply]
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    have hχ0 : 0 ≤ χ (refl (ZnPath L X 1)) := mkT_nonneg _ _ _
    have hχ1 : χ (refl (ZnPath L X 1)) ≤ 1 := mkT_le_one _ _ _
    have hΦr0 := hΦ0 (refl (ZnPath L X 1))
    have hΦM := le_norm_bcf Φ (refl (ZnPath L X 1))
    have hI0 : 0 ≤ (S L).indicator (fun X => Φ (IPath L X)) X :=
      Set.indicator_nonneg (fun _ _ => hΦ0 _) X
    have hb1 := ind_le_one (A := BadF L κ) X
    have hb2 := ind_le_one (A := BadF L κ') X
    by_cases hbad : X ∈ BadF L κ ∨ X ∈ BadF L κ'
    · have h1 : 1 ≤ (BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X := by
        rcases hbad with h | h
        · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith
        · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith
      have h2 : Φ (refl (ZnPath L X 1)) * χ (refl (ZnPath L X 1)) ≤ M :=
        (mul_le_of_le_one_right hΦr0 hχ1).trans hΦM
      nlinarith
    · push Not at hbad
      obtain ⟨hn1, hn2⟩ := hbad
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, add_zero, mul_zero, add_zero]
      by_cases hpos : 0 < χ (refl (ZnPath L X 1))
      · have hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ) := by
          simp only [BadF, Set.mem_ofPred_eq, not_le] at hn1; exact hn1
        have hS : X ∈ S L := LowWB_sub_zero _ _ _ (incl_lowB hL hX hκ hpos hF)
        rw [Set.indicator_of_mem hS]
        have hcl := hΦl _ _ κ' hκ'.le fun t ht =>
          IPath_close hL hX hκ'.le (cF_le_of_not_BadF hn2) t ht
        have := (abs_le.1 hcl).2
        nlinarith [mul_le_of_le_one_right hΦr0 hχ1]
      · push Not at hpos
        have h0 : χ (refl (ZnPath L X 1)) = 0 := le_antisymm hpos hχ0
        rw [h0, mul_zero]; linarith
  -- integrate
  have hint : ∀ L : ℕ, 1 ≤ L → ∫ X, reflT Ψ (ZnPath L X 1) ∂(mu p) ≤
      (∫ X in S L, Φ (IPath L X) ∂(mu p)) + κ' +
        2 * M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) := by
    intro L hL
    have hS : MeasurableSet (S L) := measurableSet_LowWB L _ 0
    have i1 : Integrable ((S L).indicator fun X => Φ (IPath L X)) (mu p) :=
      (integrable_IPath Φ L).indicator hS
    have i2 : Integrable ((BadF L κ).indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (measurableSet_BadF L κ)
    have i3 : Integrable ((BadF L κ').indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (measurableSet_BadF L κ')
    have hmono : ∫ X, reflT Ψ (ZnPath L X 1) ∂(mu p) ≤ ∫ X, ((S L).indicator
        (fun X => Φ (IPath L X)) X + κ' + 2 * M * ((BadF L κ).indicator 1 X +
          (BadF L κ').indicator 1 X)) ∂(mu p) :=
      integral_mono_ae (integrable_reflZn Ψ L)
        (by exact (i1.add (integrable_const κ')).add ((i2.add i3).const_mul (2 * M))) (hpt L hL)
    have e1 : ∫ X, ((S L).indicator (fun X => Φ (IPath L X)) X + κ' + 2 * M *
        ((BadF L κ).indicator 1 X + (BadF L κ').indicator 1 X)) ∂(mu p) =
        ∫ X, ((S L).indicator (fun X => Φ (IPath L X)) X + κ') ∂(mu p) +
          ∫ X, 2 * M * ((BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X) ∂(mu p) :=
      integral_add (by exact i1.add (integrable_const κ')) (by exact (i2.add i3).const_mul (2 * M))
    have e2 : ∫ X, ((S L).indicator (fun X => Φ (IPath L X)) X + κ') ∂(mu p) =
        ∫ X in S L, Φ (IPath L X) ∂(mu p) + κ' := by
      rw [integral_add i1 (integrable_const κ'), integral_const, integral_indicator hS]
      simp
    have e3 : ∫ X, 2 * M * ((BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X) ∂(mu p) =
        2 * M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) := by
      rw [integral_const_mul, integral_add i2 i3, integral_indicator_one (measurableSet_BadF L κ),
        integral_indicator_one (measurableSet_BadF L κ')]
      simp [measureReal_def]
    linarith
  have hB1 := tendsto_BadF (p := p) hp hκ
  have hB2 := tendsto_BadF (p := p) hp hκ'
  have hε : 0 < η / (8 * (M + 1)) := by positivity
  filter_upwards [hlim.eventually (lt_mem_nhds (show ∫ γ, Ψ γ ∂ν - η / 4 < ∫ γ, Ψ γ ∂ν by linarith)),
    hB1.eventually (gt_mem_nhds hε), hB2.eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
    with L hL h1 h2 hL1
  have hi := hint L hL1
  have hP0 : 0 ≤ (mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal := by positivity
  have hbd : 2 * M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) ≤ η / 2 := by
    have h3 : (mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal ≤ η / (4 * (M + 1)) := by
      have : η / (8 * (M + 1)) + η / (8 * (M + 1)) = η / (4 * (M + 1)) := by field_simp; ring
      linarith
    have h4 : 2 * M * (η / (4 * (M + 1))) ≤ η / 2 := by
      rw [show 2 * M * (η / (4 * (M + 1))) = η / 2 * (M / (M + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  simp only [κ'] at hi
  linarith

set_option maxHeartbeats 800000 in
theorem WT_upperB (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ) (hΦn : NegOnly Φ) (hΦl : NegLip Φ)
    (w : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∫ X in UpWB L w, Φ (IPath L X) ∂(mu p) ≤
      (∫ γ in K2 (w + kk (2 * κ)), Φ γ ∂(nuZ P' (Bs B) p)) + η := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  set M := ‖Φ‖
  have hM : 0 ≤ M := norm_nonneg _
  set χ := PhiUp (w + kk κ) κ
  set Ψ : PathT →ᵇ ℝ := Φ * χ
  have hlim := burger_limit p 1 one_pos P' B hB hind (reflT Ψ)
  rw [integral_reflT B hB p (mul_negOnly hΦn (negOnly_PhiUp _ κ)),
    integral_nuZ (Bs B) (hB_s hB)] at hlim
  have hc : ∫ γ, Ψ γ ∂ν ≤ ∫ γ in K2 (w + kk (2 * κ)), Φ γ ∂ν := by
    rw [← integral_indicator (isClosed_K2 _).measurableSet]
    refine integral_mono (Ψ.integrable _) ((Φ.integrable _).indicator (isClosed_K2 _).measurableSet)
      fun γ => ?_
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    by_cases hpos : 0 < χ γ
    · have hN := PhiUp_pos hκ hpos
      have hK : γ ∈ K2 (w + kk (2 * κ)) := mem_K2.2 fun t ht b => by
        have := N2_lt hN b t ht
        rw [crd_add_kk] at this ⊢; linarith
      rw [Set.indicator_of_mem hK]
      exact mul_le_of_le_one_right (hΦ0 _) (mkT_le_one _ _ _)
    · push Not at hpos
      have h0 : χ γ = 0 := le_antisymm hpos (mkT_nonneg _ _ _)
      rw [h0, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => hΦ0 _) _
  set κ' := η / 4
  have hκ' : 0 < κ' := by positivity
  have hpt : ∀ L : ℕ, 1 ≤ L → ∀ᵐ X ∂(mu p), (UpWB L w).indicator (fun X => Φ (IPath L X)) X ≤
      reflT Ψ (ZnPath L X 1) + κ' +
        M * ((BadF L κ).indicator 1 X + (BadF L κ').indicator 1 X) := by
    intro L hL
    filter_upwards [ae_noflex p] with X hX
    rw [reflT_apply]
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    have hχ0 : 0 ≤ χ (refl (ZnPath L X 1)) := mkT_nonneg _ _ _
    have hΦr0 := hΦ0 (refl (ZnPath L X 1))
    have hb1 := ind_le_one (A := BadF L κ) X
    have hb2 := ind_le_one (A := BadF L κ') X
    have hR0 : 0 ≤ Φ (refl (ZnPath L X 1)) * χ (refl (ZnPath L X 1)) := mul_nonneg hΦr0 hχ0
    by_cases hXU : X ∈ UpWB L w
    · rw [Set.indicator_of_mem hXU]
      have hΦM := le_norm_bcf Φ (IPath L X)
      by_cases hbad : X ∈ BadF L κ ∨ X ∈ BadF L κ'
      · have h1 : 1 ≤ (BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X := by
          rcases hbad with h | h
          · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith
          · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith
        nlinarith
      · push Not at hbad
        obtain ⟨hn1, hn2⟩ := hbad
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, add_zero, mul_zero, add_zero]
        have hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ) := by
          simp only [BadF, Set.mem_ofPred_eq, not_le] at hn1; exact hn1
        rw [show χ (refl (ZnPath L X 1)) = 1 from incl_upB hL hX hκ hXU hF, mul_one]
        have hcl := hΦl _ _ κ' hκ'.le fun t ht =>
          IPath_close hL hX hκ'.le (cF_le_of_not_BadF hn2) t ht
        have := (abs_le.1 hcl).1
        linarith
    · rw [Set.indicator_of_notMem hXU]
      have : 0 ≤ M * ((BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X) := by
        positivity
      linarith
  have hint : ∀ L : ℕ, 1 ≤ L → ∫ X in UpWB L w, Φ (IPath L X) ∂(mu p) ≤
      ∫ X, reflT Ψ (ZnPath L X 1) ∂(mu p) + κ' +
        M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) := by
    intro L hL
    have hS : MeasurableSet (UpWB L w) := measurableSet_UpWB L w
    have i1 : Integrable ((UpWB L w).indicator fun X => Φ (IPath L X)) (mu p) :=
      (integrable_IPath Φ L).indicator hS
    have i2 : Integrable ((BadF L κ).indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (measurableSet_BadF L κ)
    have i3 : Integrable ((BadF L κ').indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (measurableSet_BadF L κ')
    have hmono : ∫ X, (UpWB L w).indicator (fun X => Φ (IPath L X)) X ∂(mu p) ≤
        ∫ X, (reflT Ψ (ZnPath L X 1) + κ' + M * ((BadF L κ).indicator 1 X +
          (BadF L κ').indicator 1 X)) ∂(mu p) :=
      integral_mono_ae i1
        (by exact ((integrable_reflZn Ψ L).add (integrable_const κ')).add ((i2.add i3).const_mul M))
        (hpt L hL)
    have e1 : ∫ X, (reflT Ψ (ZnPath L X 1) + κ' + M * ((BadF L κ).indicator 1 X +
          (BadF L κ').indicator 1 X)) ∂(mu p) =
        ∫ X, (reflT Ψ (ZnPath L X 1) + κ') ∂(mu p) +
          ∫ X, M * ((BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X) ∂(mu p) :=
      integral_add (by exact (integrable_reflZn Ψ L).add (integrable_const κ'))
        (by exact (i2.add i3).const_mul M)
    have e2 : ∫ X, (reflT Ψ (ZnPath L X 1) + κ') ∂(mu p) =
        ∫ X, reflT Ψ (ZnPath L X 1) ∂(mu p) + κ' := by
      rw [integral_add (integrable_reflZn Ψ L) (integrable_const κ'), integral_const]
      simp
    have e3 : ∫ X, M * ((BadF L κ).indicator (1 : Seq → ℝ) X + (BadF L κ').indicator 1 X) ∂(mu p) =
        M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) := by
      rw [integral_const_mul, integral_add i2 i3, integral_indicator_one (measurableSet_BadF L κ),
        integral_indicator_one (measurableSet_BadF L κ')]
      simp [measureReal_def]
    rw [integral_indicator hS] at hmono
    linarith
  have hB1 := tendsto_BadF (p := p) hp hκ
  have hB2 := tendsto_BadF (p := p) hp hκ'
  have hε : 0 < η / (8 * (M + 1)) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (show ∫ γ, Ψ γ ∂ν < ∫ γ, Ψ γ ∂ν + η / 4 by linarith)),
    hB1.eventually (gt_mem_nhds hε), hB2.eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
    with L hL h1 h2 hL1
  have hi := hint L hL1
  have hbd : M * ((mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal) ≤ η / 2 := by
    have h3 : (mu p (BadF L κ)).toReal + (mu p (BadF L κ')).toReal ≤ η / (4 * (M + 1)) := by
      have : η / (8 * (M + 1)) + η / (8 * (M + 1)) = η / (4 * (M + 1)) := by field_simp; ring
      linarith
    have h4 : M * (η / (4 * (M + 1))) ≤ η / 2 := by
      rw [show M * (η / (4 * (M + 1))) = η / 4 * (M / (M + 1)) by field_simp]
      have := mul_le_of_le_one_right (show 0 ≤ η / 4 by positivity)
        ((div_le_one (by positivity : (0 : ℝ) < M + 1)).2 (by linarith : M ≤ M + 1))
      linarith
    exact (mul_le_mul_of_nonneg_left h3 hM).trans h4
  simp only [κ'] at hi
  linarith

end AO
end GMS
