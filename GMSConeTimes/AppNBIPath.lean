import GMSConeTimes.AppNBPath

/-!
# Appendix A: the intrinsic forward path of a word

In the forward direction the path `Zᴸ[τ_m X]` of the far word depends on the near word through
the flexible orders of the far word that are not matched inside it. We therefore compare with the
**intrinsic path** `IPath L X`, built from the net counts `cB − cO` of the windows `X(1, k)`,
`k ≤ L`: it depends only on `X_1, …, X_L` (`IPath_congr`), and on `[−1, 0]` it is within
`max_{k ≤ L} cF(X(1,k))/√L ≤ cF(X(1,L))/√L` of `refl Zᴸ` (`IPath_close`, `cF_window_mono`), which
is small in probability (`tendsto_BadF`, from `tendsto_bad`).

Also: finite-coordinate independence for integrals (`integral_indep_fin`) and the Lipschitz and
negative-time properties of `ThetaF`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### Monotonicity of the `F` count -/

lemma cF_fill_mono (r : Reduced) (o : Demand) : cF r ≤ cF (r.fill o) := by
  unfold Reduced.fill
  split <;> simp [cF, List.count_append]

lemma cF_fold_mono : ∀ (os : List Demand) (r : Reduced), cF r ≤ cF (os.foldl Reduced.fill r)
  | [], _ => le_rfl
  | o :: os, r => (cF_fill_mono r o).trans (cF_fold_mono os _)

lemma cF_window_mono (X : Seq) {k L : ℕ} (hkL : k ≤ L) :
    cF (window X 1 (k : ℤ)) ≤ cF (window X 1 (L : ℤ)) := by
  rw [window_splitO X hkL, reduce_uv]
  exact cF_fold_mono _ _

/-! ### The intrinsic path -/

/-- Net counts `cB − cO` of a reduced word. -/
def Vr (r : Reduced) : ℝ × ℝ :=
  ((cB r .H : ℝ) - cO r .H, (cB r .C : ℝ) - cO r .C)

lemma crd_Vr (b : Burger) (r : Reduced) : crd b (Vr r) = (cB r b : ℝ) - cO r b := by
  cases b <;> rfl

/-- The intrinsic walk of `X_1, …, X_L`. -/
def Wint (L : ℕ) (X : Seq) (k : ℤ) : ℝ × ℝ :=
  if 0 ≤ k then Vr (window X 1 (min k L)) else 0

/-- The intrinsic forward path, reflected to negative times. -/
def IPath (L : ℕ) (X : Seq) : PathT :=
  ⟨fun t => (√(L : ℝ))⁻¹ • linInterp (Wint L X) (L * -(t : ℝ)),
    by have := Sheffield.Proved.GR1.continuous_linInterp (Wint L X); fun_prop⟩

lemma IPath_apply (L : ℕ) (X : Seq) (t : Set.Icc (-1 : ℝ) 1) :
    IPath L X t = (√(L : ℝ))⁻¹ • linInterp (Wint L X) (L * -(t : ℝ)) := rfl

lemma Wint_congr {L : ℕ} {X X' : Seq} (h : ∀ i ∈ Finset.Icc (1 : ℤ) L, X i = X' i) :
    Wint L X = Wint L X' := by
  funext k
  unfold Wint
  split_ifs with hk
  · rw [window_eq_of_agree fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; exact ⟨hi.1, hi.2.trans (min_le_right _ _)⟩)]
  · rfl

lemma IPath_congr {L : ℕ} {X X' : Seq} (h : ∀ i ∈ Finset.Icc (1 : ℤ) L, X i = X' i) :
    IPath L X = IPath L X' := by
  ext1 t; rw [IPath_apply, IPath_apply, Wint_congr h]

/-- A function of finitely many coordinates is measurable. -/
lemma measurable_of_depFin {β : Type*} [MeasurableSpace β] {T : Finset ℤ} (f : Seq → β)
    (hf : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → f X = f X') : Measurable f := by
  have e : f = (fun v => f (extT T v)) ∘ proj T :=
    funext fun X => hf _ _ (fun i hi => (proj_extT T X i hi).symm)
  rw [e]
  exact (measurable_of_countable _).comp (measurable_proj T)

lemma measurable_IPath (L : ℕ) : Measurable (IPath L) :=
  measurable_of_depFin (T := Finset.Icc (1 : ℤ) L) _ fun _ _ h => IPath_congr h

lemma linInterp_sub' (a a' : ℤ → ℝ × ℝ) (x : ℝ) :
    linInterp a x - linInterp a' x = linInterp (a - a') x := by
  unfold linInterp; simp only [Pi.sub_apply, smul_sub]; abel

lemma Dint_sub_Wint {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {L : ℕ} (k : ℤ) (hk0 : 0 ≤ k)
    (hkL : k ≤ L) : ‖(Dint X - Wint L X) k‖ ≤ cF (window X 1 k) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
  have hm : min (j : ℤ) L = j := min_eq_left hkL
  refine norm_le_of_crd fun b => ?_
  simp only [Pi.sub_apply, Wint, if_pos hk0, hm]
  rw [crd_sub, crd_Dint, crd_Vr]
  obtain ⟨h1, h2⟩ := dB_win_bounds hX b j
  rw [abs_le]; constructor <;> linarith

/-- On `[−1, 0]`, the intrinsic path is within `κ` of `refl Zᴸ` when the windows `X(1,k)`,
`k ≤ L`, have at most `κ√L` flexible orders. -/
theorem IPath_close {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {κ : ℝ}
    (hκ : 0 ≤ κ) (hF : ∀ k : ℕ, k ≤ L → (cF (window X 1 (k : ℤ)) : ℝ) ≤ κ * √(L : ℝ))
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) :
    ‖refl (ZnPath L X 1) t - IPath L X t‖ ≤ κ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  rw [refl_apply, ZnPath_apply L hL X hX, IPath_apply]
  show ‖(√(L : ℝ))⁻¹ • linInterp (Dint X) (L * -(t : ℝ)) -
    (√(L : ℝ))⁻¹ • linInterp (Wint L X) (L * -(t : ℝ))‖ ≤ κ
  rw [← smul_sub, linInterp_sub', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    inv_mul_le_iff₀ hs]
  have hgrid : ∀ k : ℤ, 0 ≤ k → k ≤ L → ‖(Dint X - Wint L X) k‖ ≤ √(L : ℝ) * κ := by
    intro k hk1 hk2
    refine (Dint_sub_Wint hX k hk1 hk2).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
    rw [mul_comm]; exact hF j (by exact_mod_cast hk2)
  set x := (L : ℝ) * -(t : ℝ)
  have hx1 : x ≤ L := by
    have : -(t : ℝ) ≤ 1 := by linarith [t.2.1]
    simp only [x]; nlinarith
  have hx2 : 0 ≤ x := mul_nonneg hL0.le (by linarith)
  have hf1 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 hx2
  have hf2 : ⌊x⌋ ≤ L := by
    have := Int.floor_le x
    have : (⌊x⌋ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  rcases (Int.fract_nonneg x).lt_or_eq with hfp | hf0
  · have hk1 : ⌊x⌋ + 1 ≤ L := by
      by_contra hcon; push Not at hcon
      have h0 : ⌊x⌋ = L := by omega
      have hfx : Int.fract x = x - L := by rw [Int.fract, h0]; simp
      linarith
    have := Sheffield.Proved.BM.norm_linInterp_sub_le (Dint X - Wint L X) x 0
      (D := √(L : ℝ) * κ)
      (by rw [sub_zero]; exact hgrid _ hf1 hf2)
      (by rw [sub_zero]; exact hgrid _ (by omega) hk1)
    simpa using this
  · have hlin : linInterp (Dint X - Wint L X) x = (Dint X - Wint L X) ⌊x⌋ := by
      unfold linInterp; rw [← hf0]; simp
    rw [hlin]
    exact hgrid _ hf1 hf2

/-! ### The bad event for the far word -/

variable {p : unitInterval}

/-- Many flexible orders in `X(1, L)`. -/
def BadF (L : ℕ) (κ : ℝ) : Set Seq := {X | κ * √(L : ℝ) ≤ (cF (window X 1 (L : ℤ)) : ℝ)}

lemma depOn_BadF (L : ℕ) (κ : ℝ) : DepOn (Finset.Icc (1 : ℤ) L) (BadF L κ) :=
  depOn_window (a := 1) (b := (L : ℤ)) (fun r => κ * √(L : ℝ) ≤ (cF r : ℝ))

lemma measurableSet_BadF (L : ℕ) (κ : ℝ) : MeasurableSet (BadF L κ) :=
  (depOn_BadF L κ).measurableSet

lemma tendsto_BadF (hp : (p : ℝ) < 1 / 2) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun L => (mu p (BadF L κ)).toReal) atTop (𝓝 0) := by
  have := tendsto_bad hp hκ (fun _ : ℕ => (1 : ℤ))
  refine this.congr fun L => ?_
  simp only [BadF, show (1 : ℤ) + L - 1 = L by ring]

lemma cF_le_of_not_BadF {L : ℕ} {κ : ℝ} {X : Seq} (h : X ∉ BadF L κ) :
    ∀ k : ℕ, k ≤ L → (cF (window X 1 (k : ℤ)) : ℝ) ≤ κ * √(L : ℝ) := by
  intro k hk
  have h1 : (cF (window X 1 (L : ℤ)) : ℝ) < κ * √(L : ℝ) := by
    simp only [BadF, Set.mem_ofPred_eq, not_le] at h; exact h
  have h2 : (cF (window X 1 (k : ℤ)) : ℝ) ≤ cF (window X 1 (L : ℤ)) := by
    exact_mod_cast cF_window_mono X hk
  linarith

/-! ### `ThetaF`: Lipschitz and negative times only -/

lemma dist_negHalf_Gam_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (z : ℝ × ℝ) {γ γ' : PathT} {e : ℝ}
    (he : 0 ≤ e) (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ‖γ t - γ' t‖ ≤ e) :
    dist (negHalf (Gam z s γ)) (negHalf (Gam z s γ')) ≤ e := by
  refine (ContinuousMap.dist_le he).2 fun t => ?_
  rw [negHalf_apply, negHalf_apply, Gam_apply, Gam_apply, dist_eq_norm,
    show phiS s (rhoN t) • z + √(1 - s) • γ (rhoS s (rhoN t)) -
      (phiS s (rhoN t) • z + √(1 - s) • γ' (rhoS s (rhoN t))) =
      √(1 - s) • (γ (rhoS s (rhoN t)) - γ' (rhoS s (rhoN t))) by rw [smul_sub]; abel]
  exact (norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0) _).trans
    (h _ (rhoS_nonpos hs0 hs1 _))

lemma ThetaF_close (F : PathT →ᵇ ℝ) (hF : LipschitzWith 1 F) (z : ℝ × ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) {γ γ' : PathT} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ‖γ t - γ' t‖ ≤ e) :
    |ThetaF F z hs0 γ - ThetaF F z hs0 γ'| ≤ e := by
  rw [ThetaF_apply, ThetaF_apply, ← Real.dist_eq]
  have := hF.dist_le_mul (negHalf (Gam z s γ)) (negHalf (Gam z s γ'))
  rw [NNReal.coe_one, one_mul] at this
  exact this.trans (dist_negHalf_Gam_le hs0 hs1 z he h)

lemma negOnly_ThetaF (F : PathT →ᵇ ℝ) (z : ℝ × ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    NegOnly (ThetaF F z hs0) := fun γ γ' h => by
  rw [ThetaF_apply, ThetaF_apply]
  congr 2
  ext1 t
  rw [Gam_apply, Gam_apply, h _ (rhoS_nonpos hs0 hs1 t)]

/-! ### Finite-coordinate independence for integrals -/

theorem integral_indep_fin (p : unitInterval) {T T' : Finset ℤ} (hTT : Disjoint T T')
    {C : Set Seq} (hC : DepOn T C) {Ψ : Seq → ℝ}
    (hdep : ∀ X X' : Seq, (∀ i ∈ T', X i = X' i) → Ψ X = Ψ X') :
    ∫ X in C, Ψ X ∂(mu p) = (∫ X, Ψ X ∂(mu p)) * (mu p C).toReal := by
  have hΨ : Measurable Ψ := measurable_of_depFin Ψ hdep
  have hdisj : Disjoint (T' : Set ℤ) (T : Set ℤ) := by
    rw [Finset.disjoint_coe]; exact hTT.symm
  have hind : Indep (mFin T') (mFin T) (mu p) :=
    indep_iSup_of_disjoint mcoord_le (iIndep_coord p) hdisj
  have hΨS : Measurable[mFin T'] Ψ := by
    set R : Seq → Seq := fun X i => if i ∈ T' then X i else .flex
    have hR : Measurable[mFin T'] R := by
      refine (@measurable_pi_iff Seq ℤ (fun _ => Sym) (mFin T') _ R).2 fun i => ?_
      by_cases hi : i ∈ T'
      · simp only [R, hi, ite_true]
        exact (comap_measurable (fun X : Seq => X i)).mono
          (le_iSup₂ (f := fun j (_ : j ∈ (T' : Set ℤ)) => mcoord j) i hi : mcoord i ≤ mFin T') le_rfl
      · simp only [R, hi, ite_false]; exact measurable_const
    have e : Ψ = Ψ ∘ R := funext fun X => hdep X (R X) fun i hi => by simp [R, hi]
    rw [e]; exact hΨ.comp hR
  have hCT : MeasurableSet[mFin T] C := by
    rw [hC.eq_preimage]
    have hproj : Measurable[mFin T] (proj T) := by
      refine (@measurable_pi_iff Seq T (fun _ => Sym) (mFin T) _ (proj T)).2 fun i => ?_
      exact (comap_measurable (fun X : Seq => X (i : ℤ))).mono
        (le_iSup₂ (f := fun j (_ : j ∈ (T : Set ℤ)) => mcoord j) (i : ℤ) i.2 : mcoord i ≤ mFin T) le_rfl
    exact hproj (Set.to_countable _).measurableSet
  have hfun : IndepFun Ψ (C.indicator (1 : Seq → ℝ)) (mu p) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hΨS.comap_le) ?_
    exact (@Measurable.indicator Seq ℝ C 1 (mFin T) _ _ (@measurable_one ℝ Seq _ (mFin T) _) hCT).comap_le
  have h := hfun.integral_mul_eq_mul_integral hΨ.aestronglyMeasurable
    (measurable_one.indicator hC.measurableSet).aestronglyMeasurable
  have e : C.indicator Ψ = Ψ * C.indicator (1 : Seq → ℝ) := by
    funext X; by_cases hX : X ∈ C <;> simp [hX]
  rw [← integral_indicator hC.measurableSet, e, h, integral_indicator_one hC.measurableSet]
  rfl

end AO
end GMS
