import GMSConeTimes.CondDefs

/-!
# Corollary `prop-cone-limit-no-burger`: the conditioned limit path on `[−T, T]`

* `glueC hT (γ, w)`: the continuous map `PathT × C([−T,T]) → C([−T,T])` with
  `glueC (γ, w) = Zhat γ (w ∘ projIcc)` on `[−T, T]`; hence `ZhT C hT ω = glueC (M ω, Zlimit B p T ω)`
  is an a.e.-measurable version of `Ẑ|_{[−T,T]}` (`ZhT_eq`, `aemeasurable_ZhT`).
* `RcT hT γ = γ ∘ (t ↦ min t 0)`: restriction to negative times; `dist (RcT γ) (RcT γ')` is the sup
  distance on `[−T, 0]` (`norm_le_of_dist_RcT`, `dist_RcT_le`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {T : ℝ}

lemma negT_le (hT : 0 ≤ T) : -T ≤ T := by linarith

/-- `t ↦ min t 0` on `[−T, T]`. -/
def negClamp (hT : 0 ≤ T) : C(Icc (-T) T, Icc (-T) T) :=
  ⟨fun t => ⟨min (t : ℝ) 0, le_min t.2.1 (by linarith), (min_le_right _ _).trans hT⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

/-- Restriction of a path on `[−T, T]` to `[−T, 0]` (clamped). -/
def RcT (hT : 0 ≤ T) (γ : C(Icc (-T) T, ℝ × ℝ)) : C(Icc (-T) T, ℝ × ℝ) := γ.comp (negClamp hT)

lemma RcT_apply_of_nonpos (hT : 0 ≤ T) (γ : C(Icc (-T) T, ℝ × ℝ)) (t : Icc (-T) T) (ht : (t : ℝ) ≤ 0) :
    RcT hT γ t = γ t := by
  simp only [RcT, ContinuousMap.comp_apply]
  congr 1
  exact Subtype.ext (min_eq_left ht)

/-- The first clamp `t ↦ projIcc (-1) 1 (min t 0)`. -/
def cl1 (T : ℝ) : C(Icc (-T) T, Icc (-1 : ℝ) 1) :=
  ⟨fun t => Set.projIcc (-1) 1 neg_one_le_one (min (t : ℝ) 0),
    continuous_projIcc.comp (continuous_subtype_val.min continuous_const)⟩

/-- The second clamp `t ↦ projIcc (-T) T (min (t+1) 0)`. -/
def cl2 (hT : 0 ≤ T) : C(Icc (-T) T, Icc (-T) T) :=
  ⟨fun t => Set.projIcc (-T) T (negT_le hT) (min ((t : ℝ) + 1) 0),
    continuous_projIcc.comp ((continuous_subtype_val.add continuous_const).min continuous_const)⟩

/-- The glueing map. -/
def glueC (hT : 0 ≤ T) (q : PathT × C(Icc (-T) T, ℝ × ℝ)) : C(Icc (-T) T, ℝ × ℝ) :=
  q.1.comp (cl1 T) + q.2.comp (cl2 hT)

lemma continuous_glueC (hT : 0 ≤ T) : Continuous (glueC hT) :=
  ((ContinuousMap.continuous_precomp (cl1 T)).comp continuous_fst).add
    ((ContinuousMap.continuous_precomp (cl2 hT)).comp continuous_snd)

lemma glueC_apply (hT : 0 ≤ T) (γ : PathT) (w : C(Icc (-T) T, ℝ × ℝ)) (t : Icc (-T) T) :
    glueC hT (γ, w) t = Zhat γ (PS.ext (negT_le hT) w) t := rfl

end PS

namespace CondCoupling

open PS

variable {p : unitInterval} (C : CondCoupling p) {T : ℝ} (hT : 0 ≤ T)

/-- An a.e.-measurable version of `Ẑ|_{[−T,T]}`. -/
def ZhT (ω : C.Ω) : C(Icc (-T) T, ℝ × ℝ) := glueC hT (C.M ω, Zlimit C.B p T ω)

lemma ZhT_eq : ∀ᵐ ω ∂C.P, ∀ t : Icc (-T) T, C.ZhT hT ω t = C.Zh ω t := by
  filter_upwards [ae_Zlimit_eq_ZB C.B C.hB p] with ω hω t
  rw [ZhT, glueC_apply]
  simp only [Zhat, CondCoupling.Zh]
  congr 1
  have hmem : min ((t : ℝ) + 1) 0 ∈ Icc (-T) T :=
    ⟨le_min (by linarith [t.2.1]) (by linarith), (min_le_right _ _).trans hT⟩
  simp only [PS.ext, Set.projIcc_of_mem _ hmem]
  exact hω T ⟨_, hmem⟩

lemma aemeasurable_ZhT : AEMeasurable (C.ZhT hT) C.P :=
  (continuous_glueC hT).measurable.comp_aemeasurable
    (C.hMm.aemeasurable.prodMk (FS.aemeasurable_ZlimitT C.B C.hB p T))

lemma ae_continuous_Zh : ∀ᵐ ω ∂C.P, Continuous (C.Zh ω) := by
  filter_upwards [ae_continuous_ZB C.B C.hB p] with ω hω
  exact continuous_Zhat _ hω

end CondCoupling
end GMS
