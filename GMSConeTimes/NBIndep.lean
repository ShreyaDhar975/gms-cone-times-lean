import GMSConeTimes.NBShift

/-!
# §5.4: independence of the infinite past and a later finite window

`integral_indep_past`: if `Ψ` is measurable and depends only on `X_i, i ≤ c`, and `C` depends only
on coordinates in a finite set `T ⊆ (c, ∞)`, then `∫_C Ψ = (∫ Ψ) P(C)`. (Needed because the walk
`D` on a window depends on `Y`, i.e. on the whole past, not on finitely many coordinates.)
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- The σ-algebra of the coordinate `i`. -/
abbrev mcoord (i : ℤ) : MeasurableSpace Seq :=
  MeasurableSpace.comap (fun X : Seq => X i) inferInstance

lemma iIndep_coord (p : unitInterval) : iIndep mcoord (mu p) := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).1 hi

lemma mcoord_le (i : ℤ) : mcoord i ≤ (inferInstance : MeasurableSpace Seq) :=
  (measurable_pi_apply i).comap_le

/-- The σ-algebra of the coordinates `≤ c`. -/
def mPast (c : ℤ) : MeasurableSpace Seq := ⨆ i ∈ Set.Iic c, mcoord i

/-- The σ-algebra of the coordinates in `T`. -/
def mFin (T : Finset ℤ) : MeasurableSpace Seq := ⨆ i ∈ (T : Set ℤ), mcoord i

theorem integral_indep_past (p : unitInterval) (c : ℤ) {T : Finset ℤ} (hT : ∀ i ∈ T, c < i)
    {C : Set Seq} (hC : DepOn T C) {Ψ : Seq → ℝ} (hΨ : Measurable Ψ)
    (hdep : ∀ X X' : Seq, (∀ i ≤ c, X i = X' i) → Ψ X = Ψ X') :
    ∫ X in C, Ψ X ∂(mu p) = (∫ X, Ψ X ∂(mu p)) * (mu p C).toReal := by
  have hdisj : Disjoint (Set.Iic c) (T : Set ℤ) := by
    refine Set.disjoint_left.2 fun i hi hiT => ?_
    have := hT i hiT
    simp only [Set.mem_Iic] at hi
    omega
  have hind : Indep (mPast c) (mFin T) (mu p) := indep_iSup_of_disjoint mcoord_le (iIndep_coord p) hdisj
  -- `Ψ` is `mS`-measurable
  have hΨS : Measurable[mPast c] Ψ := by
    set R : Seq → Seq := fun X i => if i ≤ c then X i else .flex
    have hR : Measurable[mPast c] R := by
      refine (@measurable_pi_iff Seq ℤ (fun _ => Sym) (mPast c) _ R).2 fun i => ?_
      by_cases hi : i ≤ c
      · simp only [R, hi, ite_true]
        exact (comap_measurable (fun X : Seq => X i)).mono
          (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic c) => mcoord j) i hi : mcoord i ≤ mPast c) le_rfl
      · simp only [R, hi, ite_false]; exact measurable_const
    have e : Ψ = Ψ ∘ R := funext fun X => hdep X (R X) fun i hi => by simp [R, hi]
    rw [e]; exact hΨ.comp hR
  -- `C` is `mT`-measurable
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

end PS
end GMS
