import GMSConeTimes.NBThm
import GMSConeTimes.AppStack

/-!
# Lemma `prop-no-burger-tight`

**Lemma `prop-no-burger-tight`.** The conditional laws of `Zⁿ|_{[−1,0]}` given `{J > n}`,
`n ∈ ℕ`, form a tight family of probability measures on continuous paths (uniform topology).

FAITHFULNESS NOTES.
* As in `no_burger_conv` (`NBMain.lean`), the conditioning event is `Jp n = {X(1−n,0)` has no
  burgers`}`, the one-site translate of the paper's `{J > n} = {X(−n,−1)` has no burgers`}`,
  matching the indexing of `Zⁿ`. `Zⁿ|_{[−1,0]}` is represented as `negHalf (ZnPath n X 1)`, an
  element of `PathT = C([−1,1], ℝ²)` that is constant on `[0,1]`. This is the convention of the
  whole library (`IsMeanderLaw`, `no_burger_conv`). Restriction to `[−1,0]` is continuous, so
  tightness in `PathT` implies tightness in `C([−1,0], ℝ²)`.
* Tightness is Mathlib's `IsTightMeasureSet` (for every `ε > 0` there is a compact `K` with
  `ν(Kᶜ) ≤ ε` for all members `ν`).
* For every `n ≥ 1`, `μ_p(Jp n) > 0`, so each member is a probability measure. The statement
  does not depend on this: a conditional measure on a null event is `0`, and `0` is in every
  tight family.

ROUTE (differs from the paper). The paper proves tightness directly, by Arzelà–Ascoli, from
Lemmas `prop-initial-reg`, `prop-reverse-cond-regularity` and `prop-Z-cond-limit`, and then uses it
(with Prokhorov) to prove Theorem `thm-no-burger-conv`. The library proves `thm-no-burger-conv`
directly (`no_burger_conv`). Here tightness is derived from it. A convergent sequence of
probability measures, together with its limit, is a compact subset of `ProbabilityMeasure PathT`.
`PathT` is Polish, so a set with compact closure is tight (Mathlib
`isTightMeasureSet_of_isCompact_closure`, the converse half of Prokhorov's theorem). The premises
are those of `no_burger_conv`; no new premise is used.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma gmsm_measurable_negZn (n : ℕ) : Measurable fun X : Seq => negHalf (ZnPath n X 1) :=
  continuous_negHalf.measurable.comp (AO.measurable_ZnPath1 n)

/-- The conditional law of `Zⁿ|_{[−1,0]}` given `Jp n` (`X(1−n,0)` has no burgers). -/
def gmsm_condLawN (p : unitInterval) (n : ℕ) : Measure PathT :=
  ((mu p)[|Jp n]).map fun X => negHalf (ZnPath n X 1)

lemma gmsm_integral_condLawN (p : unitInterval) (n : ℕ) (f : PathT →ᵇ ℝ) :
    ∫ γ, f γ ∂(gmsm_condLawN p n) =
      (∫ X in Jp n, f (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal := by
  rw [gmsm_condLawN, integral_map (gmsm_measurable_negZn n).aemeasurable
      f.continuous.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]

lemma gmsm_condLawN_of_null {p : unitInterval} {n : ℕ} (h : mu p (Jp n) = 0) :
    gmsm_condLawN p n = 0 := by
  rw [gmsm_condLawN, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h, smul_zero,
    Measure.map_zero]

/-- **Lemma `prop-no-burger-tight`** (conditional on the premises of `no_burger_conv`): the
conditional laws of `Zⁿ|_{[−1,0]}` given `X(1−n,0)` has no burgers, `n ∈ ℕ`, are tight. -/
theorem no_burger_tight (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      ((mu p)[|{X | (window X (1 - n) 0).burgers = []}]).map
        fun X => negHalf (ZnPath n X 1)) := by
  obtain ⟨Mhat, hMp, hconv'⟩ := no_burger_conv Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  change IsTightMeasureSet (Set.range fun n : ℕ => gmsm_condLawN p n)
  -- the sequence of probability measures
  set νn : ℕ → Measure PathT := fun n => if mu p (Jp n) ≠ 0 then gmsm_condLawN p n else Mhat
  have hνn : ∀ n, IsProbabilityMeasure (νn n) := fun n => by
    by_cases h : mu p (Jp n) ≠ 0
    · rw [show νn n = gmsm_condLawN p n from if_pos h]
      have := cond_isProbabilityMeasure (μ := mu p) h
      exact (Measure.isProbabilityMeasure_map_iff (gmsm_measurable_negZn n).aemeasurable).2
        inferInstance
    · rw [show νn n = Mhat from if_neg h]; exact hMp
  set μs : ℕ → ProbabilityMeasure PathT := fun n => (⟨νn n, hνn n⟩ : ProbabilityMeasure PathT)
  have hμs : ∀ n, mu p (Jp n) ≠ 0 → (μs n : Measure PathT) = gmsm_condLawN p n := fun n h => by
    show νn n = gmsm_condLawN p n
    rw [show νn n = gmsm_condLawN p n from if_pos h]
  -- eventually `P(Jp n) ≠ 0`
  have hone := hconv' (BoundedContinuousFunction.const PathT 1) (LipschitzWith.const' 1)
  have hpos : ∀ᶠ n : ℕ in atTop, mu p (Jp n) ≠ 0 := by
    have h1 : (1 / 2 : ℝ) < ∫ γ, (BoundedContinuousFunction.const PathT (1 : ℝ)) γ ∂Mhat := by
      simp; norm_num
    filter_upwards [hone.eventually (lt_mem_nhds h1)] with n hn h0
    change (1 / 2 : ℝ) < (∫ X in Jp n, (1 : ℝ) ∂(mu p)) / (mu p (Jp n)).toReal at hn
    simp [h0] at hn
    norm_num at hn
  set M0 : ProbabilityMeasure PathT := ⟨Mhat, hMp⟩
  have hT : Tendsto μs atTop (𝓝 M0) := by
    refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 ?_
    intro f ⟨C, hC⟩ ⟨K, hK⟩
    set F : PathT →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hK.continuous⟩ C hC
    set k : ℝ := (K : ℝ) + 1
    have hk : 0 < k := by positivity
    set G : PathT →ᵇ ℝ := k⁻¹ • F
    have hG : LipschitzWith 1 G := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, NNReal.coe_one, one_mul]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk)]
      have h1 := hK.dist_le_mul x y
      rw [Real.dist_eq] at h1
      rw [inv_mul_le_iff₀ hk]
      nlinarith [dist_nonneg (x := x) (y := y)]
    have hlim := (hconv' G hG).const_mul k
    have hGint : ∀ ρ : Measure PathT, ∫ γ, G γ ∂ρ = k⁻¹ * ∫ γ, f γ ∂ρ := fun ρ => by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact integral_const_mul _ _
    rw [hGint, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hpos] with n hn
    have : ∫ X in Jp n, G (negHalf (ZnPath n X 1)) ∂(mu p) =
        k⁻¹ * ∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p) := by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _
    change k * ((∫ X in Jp n, G (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal) = _
    rw [hμs n hn, show (∫ ω, f ω ∂(gmsm_condLawN p n)) = ∫ ω, F ω ∂(gmsm_condLawN p n) from rfl,
      gmsm_integral_condLawN p n F, this, mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne',
      one_mul]
  -- compactness of the closure of the range
  have hcl : IsCompact (closure (Set.range μs)) := by
    have hK := hT.isCompact_insert_range
    exact hK.closure_of_subset (Set.subset_insert _ _)
  have htight := isTightMeasureSet_of_isCompact_closure hcl
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hKc, hKμ⟩ := htight ε hε
  refine ⟨K, hKc, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases h : mu p (Jp n) = 0
  · simp [gmsm_condLawN_of_null h]
  · show gmsm_condLawN p n Kᶜ ≤ ε
    rw [← hμs n h]
    exact hKμ _ ⟨μs n, Set.mem_range_self n, rfl⟩

end PS
end GMS
