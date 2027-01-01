import GMSConeTimes.MissingTight
import GMSConeTimes.CondDefs

/-!
# Lemma `prop-bm-meander`: the characterization of the quadrant meander (uniqueness half)

**Lemma `prop-bm-meander`.** Let `Ẑ` be `Z|_{[0,1]}` conditioned to stay in the first quadrant.
Then `Ẑ` is a.s. continuous and:
1. for each `t ∈ (0,1]`, a.s. `Û(t) > 0` and `V̂(t) > 0`;
2. for each `ζ ∈ (0,1)`, the regular conditional law of `Ẑ|_{[ζ,1]}` given `Ẑ|_{[0,ζ]}` is that of
   a Brownian motion with covariances (`eqn-bm-cov`) started from `Ẑ(ζ)`, run on `[ζ,1]` and
   conditioned to stay in the quadrant.

Any a.s. continuous `Z̃` satisfying 1–2 has `Z̃ =ᵈ Ẑ`.

## Encoding

The library works with `M̂ = ` the law of `t ↦ Ẑ(−t)` on `PathT = C([−1,1], ℝ²)`, constant on
`[0,1]` (`IsMeanderLaw`, the limit law of `no_burger_conv`). The characterization is stated in
the same reversed time: `γ(t) = Z̃(−t)`. `gmsm_IsQuadrantMeander W ν` says:
* (S) `ν`-a.s. `γ` is constant on `[0,1]` (`negHalf γ = γ`, the `PathT` convention);
* (0) `ν`-a.s. `γ(0) = 0` (**added**, see the finding below);
* (1) for each `t ∈ [−1, 0)`, a.s. both coordinates of `γ(t)` are `> 0`;
* (2) for each `ζ ∈ (0,1)` and bounded continuous `f, F`,
  `∫ f(γ|_{[−ζ,0]}) F(γ) dν = ∫ f(γ|_{[−ζ,0]}) Q_ζ(γ, F) dν`, with
  `Q_ζ(γ, F) = E[F(γ|_{[−ζ,0]} ⊕ (γ(−ζ) + √(1−ζ) w(·))) ; stay] / P(stay)`. Here `w ~ W` is the
  Brownian motion `Zlimit` (law `nuZ`), time-changed to run on `[−1, −ζ]`, and
  `stay = stayZ (γ(−ζ)) ζ`: `γ(−ζ) + √(1−ζ) w` stays in the closed quadrant. This is the Markov
  property of condition 2 in test-function form. Testing the joint law of past and path
  against products `f ⊗ F` of bounded continuous functions determines it, so this is equivalent
  to "the regular conditional law is `Q_ζ(γ, ·)`". `γ ↦ Q_ζ(γ, F)` is measurable
  (`gmsm_measurable_Q`).

## What is proved

`bm_meander_unique`: every `ν` with (S), (0), (1), (2) equals `M̂`. The premises are those of
`no_burger_conv`. The key one is `Imported.MeanderLimit`, the uniform form of [Shi, Theorem 2]
that the paper uses at exactly this point of its proof. No new premise. The proof follows the
paper: condition on `γ|_{[−ζ,0]}`, use `MeanderLimit` when `|γ(−ζ)|` and `ζ` are small, and let
`ζ → 0` using continuity and `γ(0) = 0`. The paper's auxiliary path `Z̃^ζ` is replaced by the
path `Γ_{z,ζ}` of `MeanderLimit`, which is within `2 sup_{[−ζ,0]} |γ|` of the spliced path.

## Finding (statement gap)

The uniqueness claim as printed omits `Z̃(0) = 0`, and without it the claim is false. Brownian
motion started from `(1,1)` and conditioned to stay in the quadrant up to time `1` also satisfies
1 and 2 (Markov property of a positive-probability conditioning), but it is not `Ẑ`. The proof
uses `|Z̃(ζ)| ≤ ε` for small `ζ` "by continuity", i.e. `Z̃(0) = 0`. The formal statement adds (0).
The counterexample is not formalized: it needs the Markov property of Brownian motion at the
path level, which is not in Mathlib or the library.

## Not formalized: the existence half

The existence half says that `M̂` itself satisfies (1) and (2). The paper proves it from
[Shi, Thm 2] and the Markov property of Brownian motion, passing to the limit `δ → 0`. It is not
formalized here. It needs the path-level simple Markov property of `Zlimit` (not available), a
weak continuity of `z ↦ Q(z, ·)` on the open quadrant, and a boundary estimate for the time-`ζ`
marginal.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Paths -/

/-- The time `0`. -/
def gmsm_t0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The time `−ζ`. -/
def gmsm_tm (ζ : ℝ) : Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 neg_one_le_one' (-ζ)

lemma gmsm_coe_tm {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) : ((gmsm_tm ζ : Set.Icc (-1 : ℝ) 1) : ℝ) = -ζ := by
  simp only [gmsm_tm]
  rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- `t ↦ max(t, −ζ)`. -/
def gmsm_tPast (ζ : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t => Set.projIcc (-1) 1 neg_one_le_one' (max (t : ℝ) (-ζ)),
    (continuous_projIcc (h := neg_one_le_one')).comp (continuous_subtype_val.max continuous_const)⟩

lemma gmsm_coe_tPast {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (t : Set.Icc (-1 : ℝ) 1) :
    ((gmsm_tPast ζ t : Set.Icc (-1 : ℝ) 1) : ℝ) = max (t : ℝ) (-ζ) := by
  simp only [gmsm_tPast, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_mem _ ⟨le_trans t.2.1 (le_max_left _ _),
    max_le t.2.2 (by linarith)⟩]

/-- The past `γ|_{[−ζ,0]}` (extended to be constant on `[−1,−ζ]`; it keeps `γ` on `[0,1]`). -/
def gmsm_past (ζ : ℝ) (γ : PathT) : PathT := γ.comp (gmsm_tPast ζ)

lemma gmsm_continuous_past (ζ : ℝ) : Continuous (gmsm_past ζ) :=
  ContinuousMap.continuous_precomp _

/-- The spliced path: `γ` on `[−ζ,1]`, and `γ(−ζ) + √(1−ζ)(w(ρ_ζ t) − w(0))` on `[−1,−ζ]`. -/
def gmsm_spl (ζ : ℝ) (γ w : PathT) : PathT :=
  γ.comp (gmsm_tPast ζ) + √(1 - ζ) • (w.comp (rhoS ζ) - w.comp (ContinuousMap.const _ gmsm_t0))

lemma gmsm_continuous_spl (ζ : ℝ) : Continuous fun q : PathT × PathT => gmsm_spl ζ q.1 q.2 := by
  unfold gmsm_spl
  have a : Continuous fun q : PathT × PathT => q.1.comp (gmsm_tPast ζ) :=
    (ContinuousMap.continuous_precomp _).comp continuous_fst
  have b : Continuous fun q : PathT × PathT => q.2.comp (rhoS ζ) :=
    (ContinuousMap.continuous_precomp _).comp continuous_snd
  have c : Continuous fun q : PathT × PathT =>
      q.2.comp (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) gmsm_t0) :=
    (ContinuousMap.continuous_precomp _).comp continuous_snd
  have d : Continuous fun q : PathT × PathT =>
      q.2.comp (rhoS ζ) - q.2.comp (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) gmsm_t0) := b.sub c
  exact Continuous.add a (Continuous.const_smul d (√(1 - ζ)))

/-- The conditional expectation `Q_ζ(γ, F)` of condition 2. -/
def gmsm_Q (W : Measure PathT) (ζ : ℝ) (F : PathT →ᵇ ℝ) (γ : PathT) : ℝ :=
  (∫ w in stayZ (γ (gmsm_tm ζ)) ζ, F (gmsm_spl ζ γ w) ∂W) / (W (stayZ (γ (gmsm_tm ζ)) ζ)).toReal

/-- **The characterization of Lemma `prop-bm-meander`** (reversed time `γ(t) = Z̃(−t)`; see the
module docstring): (S), (0), (1), (2). -/
def gmsm_IsQuadrantMeander (W : Measure PathT) (ν : Measure PathT) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ γ ∂ν, negHalf γ = γ) ∧ (∀ᵐ γ ∂ν, γ gmsm_t0 = 0) ∧
  (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) < 0 → ∀ᵐ γ ∂ν, 0 < (γ t).1 ∧ 0 < (γ t).2) ∧
  (∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ f F : PathT →ᵇ ℝ,
    ∫ γ, f (gmsm_past ζ γ) * F γ ∂ν = ∫ γ, f (gmsm_past ζ γ) * gmsm_Q W ζ F γ ∂ν)

/-! ### Measurability of `Q` -/

/-- `{(γ, w) : w ∈ stayZ (γ(−ζ)) ζ}` is closed. -/
lemma gmsm_isClosed_staySet (ζ : ℝ) :
    IsClosed {q : PathT × PathT | q.2 ∈ stayZ (q.1 (gmsm_tm ζ)) ζ} := by
  have hcrd : ∀ b : Burger, Continuous (crd b) := fun b => by
    cases b <;> first | exact continuous_fst | exact continuous_snd
  have e : {q : PathT × PathT | q.2 ∈ stayZ (q.1 (gmsm_tm ζ)) ζ} =
      ⋂ b : Burger, ⋂ t : Set.Icc (-1 : ℝ) 1, {q : PathT × PathT | (t : ℝ) ≤ 0 →
        0 ≤ crd b ((√(1 - ζ))⁻¹ • q.1 (gmsm_tm ζ)) + crd b (q.2 t)} := by
    ext q
    simp only [stayZ, K2, Kc, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ b t ht
      cases b <;> first | exact h1 t ht | exact h2 t ht
    · intro h
      exact ⟨fun t ht => h .H t ht, fun t ht => h .C t ht⟩
  rw [e]
  refine isClosed_iInter fun b => isClosed_iInter fun t => ?_
  by_cases ht : (t : ℝ) ≤ 0
  · simp only [ht, forall_const]
    have e1 : Continuous fun q : PathT × PathT => (√(1 - ζ))⁻¹ • q.1 (gmsm_tm ζ) :=
      have e0 : Continuous fun q : PathT × PathT => q.1 (gmsm_tm ζ) :=
        (continuous_eval_const _).comp continuous_fst
      (continuous_const (y := (√(1 - ζ))⁻¹)).smul e0
    have e2 : Continuous fun q : PathT × PathT => q.2 t :=
      (continuous_eval_const _).comp continuous_snd
    exact isClosed_le continuous_const (((hcrd b).comp e1).add ((hcrd b).comp e2))
  · simp only [ht, false_imp_iff, setOf_true, isClosed_univ]

lemma gmsm_measurable_Q (W : Measure PathT) [IsProbabilityMeasure W] (ζ : ℝ) (F : PathT →ᵇ ℝ) :
    Measurable (gmsm_Q W ζ F) := by
  set S := {q : PathT × PathT | q.2 ∈ stayZ (q.1 (gmsm_tm ζ)) ζ}
  have hS : MeasurableSet S := (gmsm_isClosed_staySet ζ).measurableSet
  have hnum : Measurable fun γ => ∫ w in stayZ (γ (gmsm_tm ζ)) ζ, F (gmsm_spl ζ γ w) ∂W := by
    have hg : StronglyMeasurable (Function.uncurry fun γ w =>
        S.indicator (fun q : PathT × PathT => F (gmsm_spl ζ q.1 q.2)) (γ, w)) := by
      have : Measurable (S.indicator fun q : PathT × PathT => F (gmsm_spl ζ q.1 q.2)) :=
        (F.continuous.comp (gmsm_continuous_spl ζ)).measurable.indicator hS
      exact this.stronglyMeasurable
    have h := hg.integral_prod_right (ν := W)
    have e : (fun γ => ∫ w in stayZ (γ (gmsm_tm ζ)) ζ, F (gmsm_spl ζ γ w) ∂W) =
        fun γ => ∫ w, S.indicator (fun q : PathT × PathT => F (gmsm_spl ζ q.1 q.2)) (γ, w) ∂W := by
      funext γ
      rw [← integral_indicator (show MeasurableSet (stayZ (γ (gmsm_tm ζ)) ζ) from
        (isClosed_K2 _).measurableSet)]
      rfl
    rw [e]
    exact h.measurable
  have hden : Measurable fun γ : PathT => (W (stayZ (γ (gmsm_tm ζ)) ζ)).toReal :=
    (measurable_measure_prodMk_left hS).ennreal_toReal
  exact hnum.div hden

lemma gmsm_abs_Q_le (W : Measure PathT) [IsProbabilityMeasure W] (ζ : ℝ) (F : PathT →ᵇ ℝ)
    (γ : PathT) : |gmsm_Q W ζ F γ| ≤ ‖F‖ := by
  unfold gmsm_Q
  set S := stayZ (γ (gmsm_tm ζ)) ζ
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W S)) with h | h
  · rw [← h, div_zero, abs_zero]; exact norm_nonneg _
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    have := norm_setIntegral_le_of_norm_le_const (μ := W) (s := S) (C := ‖F‖)
      (f := fun w => F (gmsm_spl ζ γ w))
      (measure_lt_top _ _) (fun w _ => F.norm_coe_le_norm _)
    rw [Real.norm_eq_abs, measureReal_def] at this
    exact this

/-! ### Measures from bounded Lipschitz test functions -/

lemma gmsm_ext_lip (μ₁ μ₂ : Measure PathT) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F → ∫ γ, F γ ∂μ₁ = ∫ γ, F γ ∂μ₂) : μ₁ = μ₂ := by
  set m₁ : ProbabilityMeasure PathT := ⟨μ₁, inferInstance⟩
  set m₂ : ProbabilityMeasure PathT := ⟨μ₂, inferInstance⟩
  have hT : Tendsto (fun _ : ℕ => m₁) atTop (𝓝 m₂) := by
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
    have hGint : ∀ ρ : Measure PathT, ∫ γ, G γ ∂ρ = k⁻¹ * ∫ γ, f γ ∂ρ := fun ρ => by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact integral_const_mul _ _
    have e := h G hG
    rw [hGint, hGint] at e
    have e' : ∫ γ, f γ ∂μ₁ = ∫ γ, f γ ∂μ₂ := by
      have := congrArg (fun x => k * x) e
      simp only [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at this
      exact this
    show Tendsto (fun _ : ℕ => ∫ γ, f γ ∂μ₁) atTop (𝓝 (∫ γ, f γ ∂μ₂))
    rw [e']; exact tendsto_const_nhds
  have := tendsto_nhds_unique tendsto_const_nhds hT
  exact congrArg (fun m : ProbabilityMeasure PathT => (m : Measure PathT)) this

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-! ### `M̂` is the meander of `Imported.MeanderLimit` -/

lemma gmsm_meanderLaw_eq (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Mhat M' : Measure PathT}
    (hM : IsMeanderLaw p Mhat) [IsProbabilityMeasure M']
    (hML : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F → ∀ η : ℝ, 0 < η → ∃ ζ0 : ℝ, 0 < ζ0 ∧
        ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → z.1 ≤ ζ0 → z.2 ≤ ζ0 → ∀ s : ℝ, 0 < s → s ≤ ζ0 →
          |∫ γ in stayZ z s, F (negHalf (Gam z s γ)) ∂(nuZ P' B p)
            - (∫ γ, F γ ∂M') * ((nuZ P' B p) (stayZ z s)).toReal| ≤
            η * ((nuZ P' B p) (stayZ z s)).toReal) :
    Mhat = M' := by
  have := hM.1
  refine gmsm_ext_lip _ _ fun F hF => ?_
  set Mh := ∫ γ, F γ ∂M'
  have hMh : |Mh| ≤ ‖F‖ := by
    have := norm_integral_le_of_norm_le_const (μ := M') (C := ‖F‖)
      (Eventually.of_forall fun γ => F.norm_coe_le_norm γ)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have hlim := hM.2 F hF
  -- eventually `P(Jp n) > 0`
  have hone := hM.2 (BoundedContinuousFunction.const PathT 1) (LipschitzWith.const' 1)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (mu p (Jp n)).toReal := by
    have h1 : (1 / 2 : ℝ) < ∫ γ, (BoundedContinuousFunction.const PathT (1 : ℝ)) γ ∂Mhat := by
      simp; norm_num
    filter_upwards [hone.eventually (lt_mem_nhds h1)] with n hn
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := mu p (Jp n))) with h0 | h0
    · rw [← h0] at hn; simp at hn; norm_num at hn
    · exact h0
  refine le_antisymm ?_ ?_ <;>
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  all_goals
    set η := min (1 / 4) (ε / (2 * (6 + 6 * ‖F‖)))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hηε : (6 + 6 * ‖F‖) * η < ε := by
      have : η ≤ ε / (2 * (6 + 6 * ‖F‖)) := min_le_right _ _
      have h6 : (0 : ℝ) < 6 + 6 * ‖F‖ := by positivity
      calc (6 + 6 * ‖F‖) * η ≤ (6 + 6 * ‖F‖) * (ε / (2 * (6 + 6 * ‖F‖))) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    have hk := nb_key Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp F hF Mh hMh (hML F hF) hη0
      (min_le_left _ _)
    have hclose : ∀ᶠ n : ℕ in atTop,
        |(∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal - Mh| ≤
          (6 + 6 * ‖F‖) * η := by
      filter_upwards [hk, hpos] with n hn hP
      have e : (∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal - Mh =
          ((∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) - Mh * (mu p (Jp n)).toReal) /
            (mu p (Jp n)).toReal := by field_simp
      rw [e, abs_div, abs_of_pos hP, div_le_iff₀ hP]
      exact hn
    have hL : |(∫ γ, F γ ∂Mhat) - Mh| ≤ (6 + 6 * ‖F‖) * η := by
      have hc : Tendsto (fun n : ℕ =>
          |(∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal - Mh|)
          atTop (𝓝 |(∫ γ, F γ ∂Mhat) - Mh|) :=
        (hlim.sub tendsto_const_nhds).abs
      exact le_of_tendsto hc hclose
    have := abs_le.mp hL
  · linarith [this.2]
  · linarith [this.1]

/-! ### The main estimate -/

lemma gmsm_norm_past_tendsto {γ : PathT} (hS : negHalf γ = γ) (h0 : γ gmsm_t0 = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ζ ≤ 1 → ‖gmsm_past ζ γ‖ ≤ ε := by
  obtain ⟨δ, hδ, hγδ⟩ := Metric.continuous_iff.mp γ.continuous gmsm_t0 ε hε
  refine ⟨δ, hδ, fun ζ hζ0 hζδ hζ1 => ?_⟩
  refine (ContinuousMap.norm_le _ hε.le).2 fun t => ?_
  simp only [gmsm_past, ContinuousMap.comp_apply]
  set s := gmsm_tPast ζ t
  have hs : (s : ℝ) = max (t : ℝ) (-ζ) := gmsm_coe_tPast hζ0.le hζ1 t
  by_cases hs0 : 0 ≤ (s : ℝ)
  · have : γ s = γ gmsm_t0 := by
      rw [← hS, negHalf_apply, negHalf_apply]
      congr 1
      apply Subtype.ext
      simp only [coe_rhoN, gmsm_t0]
      rw [min_eq_right hs0]; simp
    rw [this, h0, norm_zero]; exact hε.le
  · push Not at hs0
    have hd : dist s gmsm_t0 < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [gmsm_t0]
      rw [sub_zero, abs_of_neg hs0]
      have : -ζ ≤ (s : ℝ) := by rw [hs]; exact le_max_right _ _
      linarith
    have := hγδ s hd
    rw [dist_eq_norm, h0, sub_zero] at this
    exact this.le

lemma gmsm_norm_past_mono {ζ ζ' : ℝ} (h0 : 0 ≤ ζ) (h : ζ ≤ ζ') (h1 : ζ' ≤ 1) (γ : PathT) :
    ‖gmsm_past ζ γ‖ ≤ ‖gmsm_past ζ' γ‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
  have e : gmsm_past ζ γ t = gmsm_past ζ' γ (gmsm_tPast ζ t) := by
    simp only [gmsm_past, ContinuousMap.comp_apply]
    congr 1
    apply Subtype.ext
    simp only [gmsm_coe_tPast h0 (h.trans h1), gmsm_coe_tPast (h0.trans h) h1]
    exact (max_eq_left (le_trans (neg_le_neg h) (le_max_right _ _))).symm
  rw [e]
  exact ContinuousMap.norm_coe_le_norm _ _

/-- The spliced path is close to `negHalf (Γ_{z,ζ} w)` with `z = γ(−ζ)`. -/
lemma gmsm_dist_spl {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (γ w : PathT) (hw : w gmsm_t0 = 0) :
    dist (gmsm_spl ζ γ w) (negHalf (Gam (γ (gmsm_tm ζ)) ζ w)) ≤ 2 * ‖gmsm_past ζ γ‖ := by
  set m := ‖gmsm_past ζ γ‖
  have hm0 : 0 ≤ m := norm_nonneg _
  have hz : ‖γ (gmsm_tm ζ)‖ ≤ m := by
    have : gmsm_past ζ γ (gmsm_tm ζ) = γ (gmsm_tm ζ) := by
      simp only [gmsm_past, ContinuousMap.comp_apply]
      congr 1
      apply Subtype.ext
      rw [gmsm_coe_tPast hζ0.le hζ1.le, gmsm_coe_tm hζ0.le hζ1.le, max_self]
    rw [← this]; exact ContinuousMap.norm_coe_le_norm _ _
  have hpt : ∀ t, ‖γ (gmsm_tPast ζ t)‖ ≤ m := fun t => ContinuousMap.norm_coe_le_norm (gmsm_past ζ γ) t
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  have hspl : gmsm_spl ζ γ w t = γ (gmsm_tPast ζ t) + √(1 - ζ) • w (rhoS ζ t) := by
    simp [gmsm_spl, hw]
  rw [hspl, negHalf_apply, Gam_apply, dist_eq_norm]
  by_cases ht : (t : ℝ) ≤ -ζ
  · have h1 : rhoN t = t := rhoN_of_nonpos t (by linarith)
    have h2 : gmsm_tPast ζ t = gmsm_tm ζ := by
      apply Subtype.ext
      rw [gmsm_coe_tPast hζ0.le hζ1.le, gmsm_coe_tm hζ0.le hζ1.le, max_eq_right ht]
    rw [h1, h2, phiS_of_le hζ0 ht, one_smul, sub_self, norm_zero]
    positivity
  · push Not at ht
    have hr : ∀ u : Set.Icc (-1 : ℝ) 1, -ζ ≤ (u : ℝ) → rhoS ζ u = gmsm_t0 := fun u hu => by
      apply Subtype.ext
      rw [coe_rhoS hζ0.le hζ1, min_eq_right hu]
      simp [gmsm_t0]
    have hN : -ζ ≤ ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) := by
      rw [coe_rhoN]; exact le_min ht.le (by linarith)
    rw [hr t ht.le, hr _ hN, hw, smul_zero, add_zero, add_zero]
    calc ‖γ (gmsm_tPast ζ t) - phiS ζ (rhoN t) • γ (gmsm_tm ζ)‖
        ≤ ‖γ (gmsm_tPast ζ t)‖ + ‖phiS ζ (rhoN t) • γ (gmsm_tm ζ)‖ := norm_sub_le _ _
      _ ≤ m + m := add_le_add (hpt t)
          ((norm_smul_le_of_mem (phiS_mem _ _).1 (phiS_mem _ _).2 _).trans hz)
      _ = 2 * m := by ring

set_option maxHeartbeats 1600000 in
/-- **Lemma `prop-bm-meander`, uniqueness** (conditional on the premises of `no_burger_conv`):
any law `ν` on reversed paths satisfying the characterization (S), (0), (1), (2) — with the
future kernel built from the Brownian motion `Zlimit B p` of eq. `eqn-bm-cov` — is the meander
law `M̂` of Theorem `thm-no-burger-conv`. -/
theorem bm_meander_unique (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Mhat : Measure PathT}
    (hM : IsMeanderLaw p Mhat) {ν : Measure PathT}
    (hν : gmsm_IsQuadrantMeander (nuZ P' B p) ν) : ν = Mhat := by
  obtain ⟨hνp, hS, h0, h1, h2⟩ := hν
  obtain ⟨M', hM'p, hML⟩ := ML P' B hB hind p hp
  have := hM'p
  have := nuZ_prob (p := p) B hB
  set W := nuZ P' B p
  rw [gmsm_meanderLaw_eq Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp hM hML]
  refine gmsm_ext_lip _ _ fun F hF => ?_
  set Mh := ∫ γ, F γ ∂M'
  set MF := ‖F‖
  have hMh : |Mh| ≤ MF := by
    have := norm_integral_le_of_norm_le_const (μ := M') (C := ‖F‖)
      (Eventually.of_forall fun γ => F.norm_coe_le_norm γ)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  -- `W`-a.s. `w(0) = 0`
  have hW0 : ∀ᵐ w ∂W, w gmsm_t0 = 0 := by
    have hmeas : MeasurableSet {w : PathT | w gmsm_t0 = 0} :=
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
    rw [ae_map_iff (aemeasurable_Zlimit B hB p) hmeas]
    filter_upwards [Zlimit_zero_crd B hB p] with ω hω
    exact Prod.ext (hω .H) (hω .C)
  -- it suffices to prove the bound `|∫F dν − Mh| ≤ (3 + 2 MF) η`
  suffices hsuff : ∀ η : ℝ, 0 < η → |∫ γ, F γ ∂ν - Mh| ≤ (3 + 2 * MF) * η by
    have : |∫ γ, F γ ∂ν - Mh| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hsuff (ε / (3 + 2 * MF)) (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have := abs_nonpos_iff.mp this
    linarith
  intro η hη
  obtain ⟨ζ0, hζ0, hMLF⟩ := hML F hF η hη
  set ζ1 := min ζ0 η
  have hζ1 : 0 < ζ1 := lt_min hζ0 hη
  -- the sequence `ζ_k = 1/(k+2)` and the bad sets
  set ζs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hζs0 : ∀ k, 0 < ζs k := fun k => by positivity
  have hζs1 : ∀ k, ζs k ≤ 1 / 2 := fun k => by
    simp only [ζs]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [k.cast_nonneg (α := ℝ)]
  have hζsanti : Antitone ζs := fun a b hab => by
    simp only [ζs]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  set A : ℕ → Set PathT := fun k => {γ | ζ1 < ‖gmsm_past (ζs k) γ‖}
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (isOpen_lt continuous_const (continuous_norm.comp (gmsm_continuous_past _))).measurableSet
  have hAanti : Antitone A := fun a b hab γ hγ =>
    lt_of_lt_of_le hγ (gmsm_norm_past_mono (hζs0 b).le (hζsanti hab)
      ((hζs1 a).trans (by norm_num)) γ)
  have hAnull : ν (⋂ k, A k) = 0 := by
    refine measure_mono_null ?_ (show ν {γ | ¬ (negHalf γ = γ ∧ γ gmsm_t0 = 0)} = 0 from ?_)
    · intro γ hγ hgood
      obtain ⟨δ, hδ, hδγ⟩ := gmsm_norm_past_tendsto hgood.1 hgood.2 hζ1
      obtain ⟨k, hk⟩ : ∃ k : ℕ, ζs k < δ := by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        refine ⟨k, lt_of_le_of_lt ?_ hk⟩
        simp only [ζs]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have := hδγ (ζs k) (hζs0 k) hk ((hζs1 k).trans (by norm_num))
      exact absurd (mem_iInter.mp hγ k) (not_lt.mpr this)
    · have := hS.and h0
      rw [ae_iff] at this
      exact this
  have hAt := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hAm k).nullMeasurableSet) hAanti
    ⟨0, measure_ne_top _ _⟩
  rw [hAnull] at hAt
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hAt.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal η from ENNReal.ofReal_pos.mpr hη)))
  obtain ⟨k', hk'⟩ := exists_nat_one_div_lt hζ1
  set k := max K k'
  have hkA : ν (A k) < ENNReal.ofReal η := hK k (le_max_left _ _)
  set ζ := ζs k
  have hζpos : 0 < ζ := hζs0 k
  have hζlt1 : ζ < 1 := (hζs1 k).trans_lt (by norm_num)
  have hζζ1 : ζ ≤ ζ1 := by
    have : ζ ≤ 1 / ((k' : ℝ) + 1) := by
      simp only [ζ, ζs]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (k' : ℝ) ≤ k := by exact_mod_cast le_max_right K k'
      linarith
    linarith
  have hζζ0 : ζ ≤ ζ0 := hζζ1.trans (min_le_left _ _)
  have hζ1η : ζ1 ≤ η := min_le_right _ _
  -- condition 2 with `f = 1`
  have h2' := h2 ζ hζpos hζlt1 (BoundedContinuousFunction.const PathT 1) F
  simp only [BoundedContinuousFunction.const_apply, one_mul] at h2'
  have hQm := gmsm_measurable_Q W ζ F
  have hQint : Integrable (gmsm_Q W ζ F) ν :=
    Integrable.of_bound (C := MF) hQm.aestronglyMeasurable
      (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact gmsm_abs_Q_le W ζ F γ)
  have hi3 : Integrable (fun γ => 2 * MF * (A k).indicator (fun _ => (1 : ℝ)) γ) ν :=
    ((integrable_const (1 : ℝ)).indicator (hAm k)).const_mul _
  have hgint : Integrable (fun γ => 3 * η + 2 * MF * (A k).indicator (fun _ => (1 : ℝ)) γ) ν :=
    (integrable_const (3 * η)).add hi3
  have hbound : ∀ᵐ γ ∂ν, ‖gmsm_Q W ζ F γ - Mh‖ ≤
      3 * η + 2 * MF * (A k).indicator (fun _ => (1 : ℝ)) γ := by
    have htm : ((gmsm_tm ζ : Set.Icc (-1 : ℝ) 1) : ℝ) < 0 := by
      rw [gmsm_coe_tm hζpos.le hζlt1.le]; linarith
    filter_upwards [h1 (gmsm_tm ζ) htm] with γ hpos
    rw [Real.norm_eq_abs]
    by_cases hA : γ ∈ A k
    · rw [indicator_of_mem hA, mul_one]
      have := abs_sub (gmsm_Q W ζ F γ) Mh
      have := gmsm_abs_Q_le W ζ F γ
      linarith
    · rw [indicator_of_notMem hA, mul_zero, add_zero]
      have hm : ‖gmsm_past ζ γ‖ ≤ ζ1 := not_lt.mp hA
      set z := γ (gmsm_tm ζ)
      have hz : ‖z‖ ≤ ‖gmsm_past ζ γ‖ := by
        have : gmsm_past ζ γ (gmsm_tm ζ) = z := by
          simp only [gmsm_past, ContinuousMap.comp_apply, z]
          congr 1
          apply Subtype.ext
          rw [gmsm_coe_tPast hζpos.le hζlt1.le, gmsm_coe_tm hζpos.le hζlt1.le, max_self]
        rw [← this]; exact ContinuousMap.norm_coe_le_norm _ _
      have hz1 : z.1 ≤ ζ0 := by
        have := norm_fst_le z
        have := le_abs_self z.1
        rw [Real.norm_eq_abs] at *
        linarith [min_le_left ζ0 η]
      have hz2 : z.2 ≤ ζ0 := by
        have := norm_snd_le z
        have := le_abs_self z.2
        rw [Real.norm_eq_abs] at *
        linarith [min_le_left ζ0 η]
      have hML' := hMLF z hpos.1 hpos.2 hz1 hz2 ζ hζpos hζζ0
      set S := stayZ z ζ
      have hSm : MeasurableSet S := (isClosed_K2 _).measurableSet
      set den := (W S).toReal
      have hden : 0 < den := by
        have hc : 0 < (√(1 - ζ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
        exact pos_K2 B hB hind p hp Sup (g := (√(1 - ζ))⁻¹ • z)
          (by simp only [Prod.smul_fst, smul_eq_mul]; exact mul_pos hc hpos.1)
          (by simp only [Prod.smul_snd, smul_eq_mul]; exact mul_pos hc hpos.2)
      have hc1 : Continuous fun w => gmsm_spl ζ γ w :=
        (gmsm_continuous_spl ζ).comp (Continuous.prodMk continuous_const continuous_id)
      have hc2 : Continuous fun w => negHalf (Gam z ζ w) :=
        continuous_negHalf.comp (continuous_Gam hζpos.le z)
      have hi1 : Integrable (fun w => F (gmsm_spl ζ γ w)) W :=
        Integrable.of_bound (C := MF) (F.continuous.comp hc1).measurable.aestronglyMeasurable
          (Eventually.of_forall fun w => F.norm_coe_le_norm _)
      have hi2 : Integrable (fun w => F (negHalf (Gam z ζ w))) W :=
        Integrable.of_bound (C := MF) (F.continuous.comp hc2).measurable.aestronglyMeasurable
          (Eventually.of_forall fun w => F.norm_coe_le_norm _)
      have hdiff : |(∫ w in S, F (gmsm_spl ζ γ w) ∂W) - ∫ w in S, F (negHalf (Gam z ζ w)) ∂W| ≤
          2 * ζ1 * den := by
        rw [← integral_sub hi1.integrableOn hi2.integrableOn]
        have := norm_integral_le_of_norm_le_const (μ := W.restrict S) (C := 2 * ζ1)
          (f := fun w => F (gmsm_spl ζ γ w) - F (negHalf (Gam z ζ w)))
          (ae_restrict_of_ae (by
            filter_upwards [hW0] with w hw
            rw [← dist_eq_norm]
            calc dist (F (gmsm_spl ζ γ w)) (F (negHalf (Gam z ζ w)))
                ≤ dist (gmsm_spl ζ γ w) (negHalf (Gam z ζ w)) := by
                  simpa using hF.dist_le_mul (gmsm_spl ζ γ w) (negHalf (Gam z ζ w))
              _ ≤ 2 * ‖gmsm_past ζ γ‖ := gmsm_dist_spl hζpos hζlt1 γ w hw
              _ ≤ 2 * ζ1 := by linarith))
        rw [Real.norm_eq_abs] at this
        refine this.trans (le_of_eq ?_)
        simp only [measureReal_def, Measure.restrict_apply_univ, den]
      have hQ : gmsm_Q W ζ F γ = (∫ w in S, F (gmsm_spl ζ γ w) ∂W) / den := rfl
      rw [hQ, div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have e : (∫ w in S, F (gmsm_spl ζ γ w) ∂W) - Mh * den =
          ((∫ w in S, F (gmsm_spl ζ γ w) ∂W) - ∫ w in S, F (negHalf (Gam z ζ w)) ∂W) +
          ((∫ w in S, F (negHalf (Gam z ζ w)) ∂W) - Mh * den) := by ring
      rw [show (∫ w in S, F (gmsm_spl ζ γ w) ∂W) - den * Mh =
        (∫ w in S, F (gmsm_spl ζ γ w) ∂W) - Mh * den by ring, e]
      refine (abs_add_le _ _).trans ?_
      nlinarith
  have hAreal : ν.real (A k) ≤ η := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hη.le hkA.le
  rw [h2']
  calc |∫ γ, gmsm_Q W ζ F γ ∂ν - Mh| = ‖∫ γ, (gmsm_Q W ζ F γ - Mh) ∂ν‖ := by
        rw [integral_sub hQint (integrable_const _), integral_const, probReal_univ, one_smul,
          Real.norm_eq_abs]
    _ ≤ ∫ γ, (3 * η + 2 * MF * (A k).indicator (fun _ => (1 : ℝ)) γ) ∂ν :=
        norm_integral_le_of_norm_le hgint hbound
    _ = 3 * η + 2 * MF * ν.real (A k) := by
        rw [integral_add (integrable_const (3 * η)) hi3, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_indicator_const _ (hAm k), smul_eq_mul, mul_one]
    _ ≤ (3 + 2 * MF) * η := by
        have : 0 ≤ MF := norm_nonneg _
        nlinarith

end PS
end GMS
