import GMSConeTimes.MissingMeander2Exist

/-!
# Lemma `prop-bm-meander` (existence and uniqueness)

`bm_meander_exists`: the meander law `M̂` (`IsMeanderLaw`) satisfies the characterization
`gmsm_IsQuadrantMeander (nuZ P' B p)`: (S), (0), condition 1 and condition 2.

`bm_meander`: the full lemma. `M̂` satisfies the characterization, and every law satisfying it
equals `M̂` (`bm_meander_unique`, `MissingMeander.lean`). So the uniqueness theorem is not
vacuous.

Premises: those of `no_burger_conv`, plus the new classical premise
`Imported.BMMarkovScale` (simple Markov property + Brownian scaling at a fixed time, at path
level; see `MissingMeander2Defs.lean`). Condition 1, which the paper reads off the density
[Shi, Eq. 3.2], is *proved* here from `MinCDFCont`, `MeanderUniform`, `BMSupport` and the Markov
property; no density premise is used.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The Brownian law `W = nuZ P' B p` has the properties `gmsm_Good`. -/
lemma gmsm_good_nuZ (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (BMM : Imported.BMMarkovScale) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) : gmsm_Good (nuZ P' B p) := by
  have hprob := nuZ_prob (p := p) B hB
  refine ⟨hprob, ?_, fun c hc0 hc1 => BMM P' B hB hind p hp c hc0 hc1,
    fun b => cont_G B hB hind p hp MC b, fun b => ?_, fun g hg1 hg2 => pos_K2 B hB hind p hp Sup hg1 hg2,
    fun q hq => ?_⟩
  · have hmeas : MeasurableSet {w : PathT | w gmsm_t0 = 0} :=
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
    rw [ae_map_iff (aemeasurable_Zlimit B hB p) hmeas]
    filter_upwards [Zlimit_zero_crd B hB p] with ω hω
    exact Prod.ext (hω .H) (hω .C)
  · have hc := (cont_G B hB hind p hp MC b).continuousAt (x := 0)
    have hlim : Tendsto (fun c : ℝ => (nuZ P' B p (Kc b c)).toReal) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc'
      exact (Kc_neg B hB p hc' b).symm
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim
  · obtain ⟨δ, hδ, h⟩ := MU P' B hB hind p hp q hq
    refine ⟨δ, hδ, fun y hy1 hy2 => ?_⟩
    have h1 := h y hy1 hy2
    have e1 : P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b : Burger,
        0 ≤ crd b y + crd b (Zlimit B p 1 ω t)} = nuZ P' B p (K2 y) := by
      rw [nuZ_apply B hB (isClosed_K2 _).measurableSet]
      congr 1
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_K2]
    have hEm : MeasurableSet (K2 y ∩ {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)}) :=
      (isClosed_K2 _).measurableSet.inter (gmsm_isOpen_E y δ).measurableSet
    have e2 : (P' {ω | (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b : Burger,
        0 < crd b y + crd b (Zlimit B p 1 ω t)) ∧
        ∀ b : Burger, δ < crd b y + crd b (Zlimit B p 1 ω tNeg)}).toReal ≤
        (nuZ P' B p).real (K2 y ∩ {w : PathT | ∀ bb : Burger, δ < crd bb y + crd bb (w tNeg)}) := by
      rw [measureReal_def, nuZ_apply B hB hEm]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
      exact ⟨mem_K2.2 fun t ht b => (hω.1 t ht b).le, hω.2⟩
    rw [e1] at h1
    exact h1.trans e2

/-- The meander law satisfies the uniform meander-limit estimate. -/
lemma gmsm_MLest_of (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Mhat : Measure PathT}
    (hM : IsMeanderLaw p Mhat) : gmsm_MLest (nuZ P' B p) Mhat := by
  obtain ⟨M', hM'p, hML⟩ := ML P' B hB hind p hp
  rw [gmsm_meanderLaw_eq Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp hM hML]
  exact hML

/-- **Lemma `prop-bm-meander`, existence half.** The meander law `M̂` satisfies the
characterization (S), (0), conditions 1 and 2 (with the kernel built from `Zlimit B p`). -/
theorem bm_meander_exists (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (BMM : Imported.BMMarkovScale)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Mhat : Measure PathT}
    (hM : IsMeanderLaw p Mhat) : gmsm_IsQuadrantMeander (nuZ P' B p) Mhat := by
  have := hM.1
  exact gmsm_exist (gmsm_good_nuZ Sup MU MC BMM B hB hind p hp)
    (gmsm_MLest_of Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp hM)

/-- **Lemma `prop-bm-meander`** (existence and uniqueness; conditional on the premises of
`no_burger_conv` and `Imported.BMMarkovScale`). The meander law `M̂` satisfies the
characterization `gmsm_IsQuadrantMeander`, and it is the only law that does. -/
theorem bm_meander (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (BMM : Imported.BMMarkovScale)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Mhat : Measure PathT}
    (hM : IsMeanderLaw p Mhat) :
    gmsm_IsQuadrantMeander (nuZ P' B p) Mhat ∧
      ∀ ν : Measure PathT, gmsm_IsQuadrantMeander (nuZ P' B p) ν → ν = Mhat :=
  ⟨bm_meander_exists Shi Shi2 Sup NotMin MU MC ML BMM B hB hind p hp0 hp hM,
    fun _ hν => bm_meander_unique Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp hM hν⟩

end PS
end GMS
