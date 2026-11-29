import GMSConeTimes.NBIndep

/-!
# §5.4: weighted transfers and dependence on the past

* `ZnPath_congr`: `Zᴸ` at times `t ≤ 0` depends only on `X_i, i ≤ 0`; hence so does
  `Gam z s Zᴸ` (`Gam_Zn_congr`).
* `WT_lower`, `WT_upper`: for a bounded continuous `Φ ≥ 0`,
  `E[Φ(Zᴸ); UpW L (w + κ)] ≥ E[Φ(Z); K2 w] − η` and `E[Φ(Zᴸ); UpW L w] ≤ E[Φ(Z); K2(w+κ)] + η`
  for all large `L` (weighted versions of `T1_up` and `T2`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Dependence on the past -/

lemma walk_congr_nonpos {f g : ℤ → ℤ} {k : ℤ} (hk : k ≤ 0) (h : ∀ j, k < j → j ≤ 0 → f j = g j) :
    walk f k = walk g k := by
  unfold walk
  split_ifs with h0
  · have : k = 0 := by omega
    subst this; simp
  · congr 1
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioc] at hj; exact h j hj.1 hj.2

lemma Aint_congr {X X' : Seq} (h : ∀ i ≤ 0, X i = X' i) {k : ℤ} (hk : k ≤ 0) :
    Aint X k = Aint X' k := by
  have hY : ∀ j, k < j → j ≤ 0 → Y X j = Y X' j := fun j _ hj =>
    Sheffield.Proved.VC.Y_congr_le h hj
  have h1 : Dwalk X k = Dwalk X' k :=
    walk_congr_nonpos hk fun j h1 h2 => by rw [hY j h1 h2]
  have h2 : Cwalk X k = Cwalk X' k :=
    walk_congr_nonpos hk fun j h1 h2 => by rw [hY j h1 h2]
  simp only [Aint, h1, h2]

lemma linInterp_congr {a a' : ℤ → ℝ × ℝ} (h : ∀ k ≤ 0, a k = a' k) {x : ℝ} (hx : x ≤ 0) :
    linInterp a x = linInterp a' x := by
  unfold linInterp
  have hf : ⌊x⌋ ≤ 0 := Int.floor_nonpos hx
  rw [h ⌊x⌋ hf]
  rcases (Int.fract_nonneg x).lt_or_eq with hfp | hf0
  · have : ⌊x⌋ + 1 ≤ 0 := by
      by_contra hc; push Not at hc
      have h0 : ⌊x⌋ = 0 := by omega
      have : Int.fract x = x := by rw [Int.fract, h0]; simp
      linarith
    rw [h _ this]
  · rw [← hf0]; simp

lemma ZnPath_congr {X X' : Seq} (h : ∀ i ≤ 0, X i = X' i) {L : ℕ} (hL : 1 ≤ L)
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) : ZnPath L X 1 t = ZnPath L X' 1 t := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : (√(L : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hL0).ne'
  simp only [ZnPath, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.rescaledPath_apply X hs, Sheffield.rescaledPath_apply X' hs]
  congr 2
  simp only [Apath]
  refine linInterp_congr (fun k hk => Aint_congr h hk) ?_
  exact div_nonpos_of_nonpos_of_nonneg ht (by positivity)

lemma Gam_Zn_congr {X X' : Seq} (h : ∀ i ≤ 0, X i = X' i) {L : ℕ} (hL : 1 ≤ L) (z : ℝ × ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Gam z s (ZnPath L X 1) = Gam z s (ZnPath L X' 1) := by
  ext1 t
  rw [Gam_apply, Gam_apply, ZnPath_congr h hL _ (rhoS_nonpos hs0 hs1 t)]

/-! ### The two path inclusions -/

lemma incl_low {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {w : ℝ × ℝ} {κ : ℝ}
    (hN : N2 w (ZnPath L X 1) < κ) : X ∈ UpW L (w + kk κ) := by
  intro b
  rw [crd_add_kk]
  have hj : ∀ j : ℤ, -(L : ℤ) ≤ j → j ≤ 0 → -(dB X b j : ℝ) ≤ (crd b w + κ) * √(L : ℝ) := by
    intro j hj1 hj2
    obtain ⟨t, ht, hdt⟩ := dB_grid hL hX b hj1 hj2
    have := N2_lt hN b t ht
    rw [hdt]
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hc : 0 ≤ (crd b w + κ) * √(L : ℝ) := by
    have := hj 0 (by omega) le_rfl
    simpa [dB_zero] using this
  exact cB_le_neg hX b L _ hc hj

lemma incl_up {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {w : ℝ × ℝ}
    (hU : X ∈ UpW L w) : ZnPath L X 1 ∈ K2 w := by
  refine mem_K2.2 fun t ht b => ?_
  have := grid_neg hL hX b (c := crd b w) (fun j hj1 hj2 => by
    have := neg_le_cB hX b L j hj1 hj2
    have := hU b
    linarith) t ht
  linarith

/-! ### Weighted transfers -/

variable {p : unitInterval}
variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma integrable_ind_Zn (Φ : PathT →ᵇ ℝ) (L : ℕ) (A : Set Seq) (hA : MeasurableSet A) :
    Integrable (A.indicator fun X => Φ (ZnPath L X 1)) (mu p) :=
  (integrable_Zn Φ L).indicator hA

theorem WT_lower (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ)
    (w : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (∫ γ in K2 w, Φ γ ∂(nuZ P' B p)) - η ≤
      ∫ X in UpW L (w + kk κ), Φ (ZnPath L X 1) ∂(mu p) := by
  have := nuZ_prob (p := p) B hB
  set χ := PhiUp w κ
  set Ψ : PathT →ᵇ ℝ := Φ * χ
  have hlim := burger_limit p 1 one_pos P' B hB hind Ψ
  rw [integral_nuZ B hB] at hlim
  have hc : ∫ γ in K2 w, Φ γ ∂(nuZ P' B p) ≤ ∫ γ, Ψ γ ∂(nuZ P' B p) := by
    have e : ∫ γ in K2 w, Φ γ ∂(nuZ P' B p) = ∫ γ in K2 w, Ψ γ ∂(nuZ P' B p) := by
      refine setIntegral_congr_fun (isClosed_K2 w).measurableSet fun γ hγ => ?_
      simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply, χ]
      rw [PhiUp_one hκ (N2_le_zero (mem_K2.1 hγ)), mul_one]
    rw [e]
    refine setIntegral_le_integral (Ψ.integrable _) (Eventually.of_forall fun γ => ?_)
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    exact mul_nonneg (hΦ0 γ) (mkT_nonneg _ _ γ)
  filter_upwards [hlim.eventually (lt_mem_nhds (show ∫ γ, Ψ γ ∂(nuZ P' B p) - η <
    ∫ γ, Ψ γ ∂(nuZ P' B p) by linarith)), eventually_ge_atTop 1] with L hL hL1
  refine le_trans (by linarith) (hL.le.trans ?_)
  rw [← integral_indicator (measurableSet_UpW L _)]
  refine integral_mono_ae (integrable_Zn Ψ L) (integrable_ind_Zn Φ L _ (measurableSet_UpW L _)) ?_
  filter_upwards [ae_noflex p] with X hX
  simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
  by_cases hpos : 0 < χ (ZnPath L X 1)
  · have hU := incl_low hL1 hX (PhiUp_pos hκ hpos)
    rw [Set.indicator_of_mem hU]
    exact mul_le_of_le_one_right (hΦ0 _) (mkT_le_one _ _ _)
  · push Not at hpos
    have h0 : χ (ZnPath L X 1) = 0 := le_antisymm hpos (mkT_nonneg _ _ _)
    rw [h0, mul_zero]
    exact Set.indicator_nonneg (fun _ _ => hΦ0 _) _

theorem WT_upper (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ)
    (w : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∫ X in UpW L w, Φ (ZnPath L X 1) ∂(mu p) ≤
      (∫ γ in K2 (w + kk κ), Φ γ ∂(nuZ P' B p)) + η := by
  have := nuZ_prob (p := p) B hB
  set χ := PhiUp w κ
  set Ψ : PathT →ᵇ ℝ := Φ * χ
  have hlim := burger_limit p 1 one_pos P' B hB hind Ψ
  rw [integral_nuZ B hB] at hlim
  have hc : ∫ γ, Ψ γ ∂(nuZ P' B p) ≤ ∫ γ in K2 (w + kk κ), Φ γ ∂(nuZ P' B p) := by
    rw [← integral_indicator (isClosed_K2 _).measurableSet]
    refine integral_mono (Ψ.integrable _) ((Φ.integrable _).indicator (isClosed_K2 _).measurableSet)
      fun γ => ?_
    simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    by_cases hpos : 0 < χ γ
    · have hN := PhiUp_pos hκ hpos
      have hK : γ ∈ K2 (w + kk κ) := mem_K2.2 fun t ht b => by
        have := N2_lt hN b t ht
        rw [crd_add_kk]; linarith
      rw [Set.indicator_of_mem hK]
      exact mul_le_of_le_one_right (hΦ0 _) (mkT_le_one _ _ _)
    · push Not at hpos
      have h0 : χ γ = 0 := le_antisymm hpos (mkT_nonneg _ _ _)
      rw [h0, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => hΦ0 _) _
  filter_upwards [hlim.eventually (gt_mem_nhds (show ∫ γ, Ψ γ ∂(nuZ P' B p) <
    ∫ γ, Ψ γ ∂(nuZ P' B p) + η by linarith)), eventually_ge_atTop 1] with L hL hL1
  refine le_trans ?_ (hL.le.trans (by linarith))
  rw [← integral_indicator (measurableSet_UpW L _)]
  refine integral_mono_ae (integrable_ind_Zn Φ L _ (measurableSet_UpW L _)) (integrable_Zn Ψ L) ?_
  filter_upwards [ae_noflex p] with X hX
  simp only [Ψ, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
  by_cases hU : X ∈ UpW L w
  · rw [Set.indicator_of_mem hU, PhiUp_one hκ (N2_le_zero (mem_K2.1 (incl_up hL1 hX hU))),
      mul_one]
  · rw [Set.indicator_of_notMem hU]
    exact mul_nonneg (hΦ0 _) (mkT_nonneg _ _ _)

end PS
end GMS
