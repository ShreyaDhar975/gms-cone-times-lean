import GMSConeTimes.RevCond

/-!
# §5.4: paths for Theorem `thm-no-burger-conv`, and the imported meander limit

* `negHalf γ = γ ∘ ρ⁻`: the restriction of `γ` to `[−1, 0]`, extended to be constant on `[0,1]`.
* For `s ∈ (0,1)` and `z ∈ ℝ²`, `Gam z s γ` is the path equal to `z + √(1−s) γ((t+s)/(1−s))` for
  `t ≤ −s` and to `(−t/s) z` for `t ∈ [−s, 0]` (it is `0` at `t = 0` when `γ(0) = 0`). It is Brownian
  motion `γ` started from `z`, run for time `1 − s` and preceded by a straight segment from `0`.

**Imported hypothesis `Imported.MeanderLimit`** (a uniform form of [Shi, Theorem 2]). There is a
probability measure `M̂` on paths (the law of `Ẑ(−·)`, `Ẑ` the Brownian motion of
eq. `eqn-bm-cov` conditioned to stay in the quadrant up to time `1`) such that for every bounded
`1`-Lipschitz `F` and `η > 0` there is `ζ₀ > 0` with: for `z` in the open quadrant with
coordinates `≤ ζ₀` and `s ∈ (0, ζ₀]`,
`|E[F(Γ_{z,s}(Z)); z + √(1−s) Z stays in the quadrant] − (∫F dM̂) · P(stays)| ≤ η · P(stays)`.
This is the paper's use of [Shi, Theorem 2] in the proof of Lemma `prop-bm-meander` ("the
Prokhorov distance between the conditional law … given any realization with `|Z̃(ζ)| ≤ ε` is at
most `α/2`"), stated for the paths used below.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- `γ` on `[−1,0]`, constant on `[0,1]`. -/
def negHalf (γ : PathT) : PathT := γ.comp rhoN

lemma continuous_negHalf : Continuous negHalf := ContinuousMap.continuous_precomp rhoN

lemma negHalf_apply (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) : negHalf γ t = γ (rhoN t) := rfl

/-- `φ_s(t) = clamp(−t/s, 0, 1)`. -/
def phiS (s : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t => max 0 (min 1 (-(t : ℝ) / s)),
    continuous_const.max (continuous_const.min (continuous_subtype_val.neg.div_const s))⟩

lemma phiS_mem (s : ℝ) (t : Set.Icc (-1 : ℝ) 1) : 0 ≤ phiS s t ∧ phiS s t ≤ 1 := by
  simp only [phiS, ContinuousMap.coe_mk]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma phiS_of_le {s : ℝ} (hs : 0 < s) {t : Set.Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≤ -s) :
    phiS s t = 1 := by
  simp only [phiS, ContinuousMap.coe_mk]
  have : 1 ≤ -(t : ℝ) / s := by rw [le_div_iff₀ hs]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

/-- `ρ_s(t) = (min(t, −s) + s)/(1 − s)`, projected into `[−1, 1]`. -/
lemma neg_one_le_one' : (-1 : ℝ) ≤ 1 := by norm_num

def rhoS (s : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t => Set.projIcc (-1) 1 neg_one_le_one' ((min (t : ℝ) (-s) + s) / (1 - s)),
    (continuous_projIcc (h := neg_one_le_one')).comp (((continuous_subtype_val.min
      continuous_const).add continuous_const).div_const _)⟩

lemma coe_rhoS {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (t : Set.Icc (-1 : ℝ) 1) :
    ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) = (min (t : ℝ) (-s) + s) / (1 - s) := by
  simp only [rhoS, ContinuousMap.coe_mk]
  have h1 : 0 < 1 - s := by linarith
  have ht1 : (-1 : ℝ) ≤ t := t.2.1
  have hv1 : (-1 : ℝ) ≤ (min (t : ℝ) (-s) + s) / (1 - s) := by
    rw [le_div_iff₀ h1]
    have := le_min ht1 (show (-1 : ℝ) ≤ -s by linarith)
    linarith
  have hv2 : (min (t : ℝ) (-s) + s) / (1 - s) ≤ 1 := by
    rw [div_le_one h1]; linarith [min_le_right (t : ℝ) (-s)]
  rw [Set.projIcc_of_mem _ ⟨hv1, hv2⟩]

lemma rhoS_nonpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (t : Set.Icc (-1 : ℝ) 1) :
    ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := by
  rw [coe_rhoS hs0 hs1]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (t : ℝ) (-s)]) (by linarith)

/-- The path `Γ_{z,s}(γ)`. -/
def Gam (z : ℝ × ℝ) (s : ℝ) (γ : PathT) : PathT :=
  ⟨fun t => phiS s t • z + √(1 - s) • γ (rhoS s t),
    ((phiS s).continuous.smul continuous_const).add
      ((γ.comp (rhoS s)).continuous.const_smul (√(1 - s)))⟩

lemma Gam_apply (z : ℝ × ℝ) (s : ℝ) (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) :
    Gam z s γ t = phiS s t • z + √(1 - s) • γ (rhoS s t) := rfl

lemma norm_smul_le_of_mem {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v : ℝ × ℝ) : ‖a • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
  exact mul_le_of_le_one_left (norm_nonneg _) ha1

lemma sqrt_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) : √(1 - s) ≤ 1 := by
  rw [Real.sqrt_le_one]; linarith

/-- `Γ` is `1`-Lipschitz in `(z, γ)`. -/
lemma dist_Gam {s : ℝ} (hs0 : 0 ≤ s) (z z' : ℝ × ℝ) (γ γ' : PathT) :
    dist (Gam z s γ) (Gam z' s γ') ≤ ‖z - z'‖ + dist γ γ' := by
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  rw [Gam_apply, Gam_apply, dist_eq_norm]
  have e : phiS s t • z + √(1 - s) • γ (rhoS s t) - (phiS s t • z' + √(1 - s) • γ' (rhoS s t)) =
      phiS s t • (z - z') + √(1 - s) • (γ (rhoS s t) - γ' (rhoS s t)) := by
    simp only [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_smul_le_of_mem (phiS_mem s t).1 (phiS_mem s t).2 _
  · refine (norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0) _).trans ?_
    rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _

lemma continuous_Gam {s : ℝ} (hs0 : 0 ≤ s) (z : ℝ × ℝ) : Continuous (Gam z s) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun γ γ' => by
    have := dist_Gam hs0 z z γ γ'
    simp only [sub_self, norm_zero, zero_add] at this
    simpa using this)

/-- The stay set for `Γ_{z,s}`: `z + √(1−s) γ` stays in the closed quadrant on `[−1, 0]`. -/
def stayZ (z : ℝ × ℝ) (s : ℝ) : Set PathT := K2 ((√(1 - s))⁻¹ • z)

end PS

namespace Imported

open XA

/-- **Uniform meander limit** (imported; see the module docstring). -/
def MeanderLimit : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 →
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F → ∀ η : ℝ, 0 < η → ∃ ζ0 : ℝ, 0 < ζ0 ∧
        ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → z.1 ≤ ζ0 → z.2 ≤ ζ0 → ∀ s : ℝ, 0 < s → s ≤ ζ0 →
          |∫ γ in GMS.PS.stayZ z s, F (GMS.PS.negHalf (GMS.PS.Gam z s γ)) ∂(P'.map (Zlimit B p 1))
            - (∫ γ, F γ ∂Mhat) * ((P'.map (Zlimit B p 1)) (GMS.PS.stayZ z s)).toReal| ≤
            η * ((P'.map (Zlimit B p 1)) (GMS.PS.stayZ z s)).toReal

end Imported

end GMS
