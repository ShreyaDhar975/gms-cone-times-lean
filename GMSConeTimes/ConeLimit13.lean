import GMSConeTimes.FConv

/-!
# Theorem `thm-cone-limit`, items (1) and (3)

**Imported hypotheses** (Skorokhod's representation theorem is not in Mathlib):
* `Imported.SheffieldCoupling`: a `Coupling p` exists, i.e. a probability space carrying
  independent standard Brownian motions `B` and words `Xⁿ` of law `μ_p` with `Zⁿ(Xⁿ) → Z = ZB B p`
  locally uniformly a.s. (the first sentence of the paper's proof: Sheffield's Theorem 2.5, proved
  as `burger_limit` on each `[−T,T]`, plus Skorokhod's theorem and resampling the words from their
  conditional law given the path).
* `Imported.Recouple`: if in a coupling countably many measurable real functionals satisfy
  `Fₖ(n, Xⁿ) → Gₖ(Z)` in probability, there is a coupling in which they converge a.s. (the
  paper's second application of Skorokhod's theorem, again with resampling).

**`cone_limit_13`** (conditional also on `Imported.ConeTimeExists`): there is a coupling in which
a.s. (1) `Zⁿ → Z` locally uniformly and (3) for all rational `a` and rational `r > 0`,
`τₙ^{a,r} → τ^{a,r}` (`ιₙ^{a,r}` exists for large `n` and `ιₙ/n → τ^{a,r}`).
The paper allows any countable dense `𝒬`; we take `𝒬 = ℚ`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS

/-- A coupling of the words `Xⁿ` with the Brownian motion `Z` such that `Zⁿ(Xⁿ) → Z` a.s. -/
structure Coupling (p : unitInterval) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : @Measure Ω mΩ
  prob : @IsProbabilityMeasure Ω mΩ P
  B : Fin 4 → ℝ≥0 → Ω → ℝ
  hB : ∀ i, @IsBrownianReal Ω mΩ (B i) P
  hind : @iIndepFun Ω (Fin 4) mΩ (fun _ => ℝ≥0 → ℝ) (fun _ => MeasurableSpace.pi)
    (fun i ω => fun t => B i t ω) P
  Xs : ℕ → Ω → Seq
  hXm : ∀ n, @Measurable Ω Seq mΩ _ (Xs n)
  hlaw : ∀ n, @Measure.map Ω Seq mΩ _ (Xs n) P = mu p
  hconv : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => PS.Zfull n (Xs n ω)) (PS.ZB B p ω) atTop

attribute [instance] Coupling.mΩ Coupling.prob

namespace Imported

/-- Sheffield's Theorem 2.5 with Skorokhod's representation theorem. -/
def SheffieldCoupling : Prop := ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → Nonempty (Coupling p)

/-- Skorokhod's representation theorem for a countable family of functionals (with
resampling of the words). -/
def Recouple : Prop :=
  ∀ (p : unitInterval) (C : Coupling p) (F : ℕ → ℕ → Seq → ℝ) (G : ℕ → (ℝ → ℝ × ℝ) → ℝ),
    (∀ k n, Measurable (F k n)) →
    (∀ k, ∀ ε > 0, Tendsto (fun n => C.P {ω | ε < |F k n (C.Xs n ω) - G k (PS.ZB C.B p ω)|})
      atTop (𝓝 0)) →
    ∃ C' : Coupling p, ∀ᵐ ω ∂C'.P, ∀ k,
      Tendsto (fun n => F k n (C'.Xs n ω)) atTop (𝓝 (G k (PS.ZB C'.B p ω)))

end Imported

namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Measurability of `τₙ` -/

lemma phi_eq_some_iff {X : Seq} {i m : ℤ} : phi X i = some m ↔ Matched X i m := by
  constructor
  · exact Sheffield.Proved.Var.phi_some
  · intro h
    have hex : ∃ n, Matched X i n := ⟨m, h⟩
    unfold phi
    rw [dif_pos hex]
    congr 1
    have h2 := hex.choose_spec
    rcases h with h | h <;> rcases h2 with h2 | h2
    · exact Sheffield.isMatch_unique X h2 h
    · exact absurd h (Sheffield.Proved.AM.not_isMatch_of_target h2)
    · exact absurd h2 (Sheffield.Proved.AM.not_isMatch_of_target h)
    · exact Sheffield.Proved.AM.isMatch_inj X h2 h

lemma measurableSet_Iset_mem (n : ℕ) (a r : ℝ) (i : ℤ) :
    MeasurableSet {X : Seq | i ∈ Iset n X a r} := by
  have hm : ∀ m : ℤ, MeasurableSet {X : Seq | phi X i = some m} := fun m => by
    simp only [phi_eq_some_iff, Matched]
    exact (measurableSet_setOfPred.2 (Sheffield.Proved.Var.measurable_isMatch i m)).union
      (measurableSet_setOfPred.2 (Sheffield.Proved.Var.measurable_isMatch m i))
  have : {X : Seq | i ∈ Iset n X a r} = {_X | a * n ≤ i} ∩ {X | X i = .flex} ∩
      ⋃ m : ℤ, {X | phi X i = some m} ∩ {_X | r * n - 1 ≤ ((i - m : ℤ) : ℝ)} := by
    ext X; simp [Iset, and_assoc]
  rw [this]
  exact ((MeasurableSet.const _).inter (measurable_pi_apply i (MeasurableSet.singleton _))).inter
    (MeasurableSet.iUnion fun m => (hm m).inter (MeasurableSet.const _))

open scoped Classical in
/-- `τₙ^{a,r} = ιₙ^{a,r}/n`, with the junk value `a − 1` if `ιₙ` does not exist. -/
def tauVal (n : ℕ) (X : Seq) (a r : ℝ) : ℝ :=
  if h : ∃ i, IsLeast (Iset n X a r) i then (h.choose : ℝ) / n else a - 1

lemma measurableSet_isLeast (n : ℕ) (a r : ℝ) (i : ℤ) :
    MeasurableSet {X : Seq | IsLeast (Iset n X a r) i} := by
  have : {X : Seq | IsLeast (Iset n X a r) i} = {X | i ∈ Iset n X a r} ∩
      ⋂ j : ℤ, ⋂ (_ : j < i), {X | j ∈ Iset n X a r}ᶜ := by
    ext X
    simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun h j hj hjm => absurd (h hjm) (not_le.2 hj),
      fun h j hjm => by by_contra hc; exact h j (not_le.1 hc) hjm⟩
  rw [this]
  exact (measurableSet_Iset_mem n a r i).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_Iset_mem n a r j).compl)

lemma tauVal_eq {n : ℕ} {X : Seq} {a r : ℝ} {i : ℤ} (h : IsLeast (Iset n X a r) i) :
    tauVal n X a r = (i : ℝ) / n := by
  classical
  have hex : ∃ i, IsLeast (Iset n X a r) i := ⟨i, h⟩
  unfold tauVal
  rw [dif_pos hex, hex.choose_spec.unique h]

lemma measurable_tauVal (n : ℕ) (a r : ℝ) : Measurable fun X => tauVal n X a r := by
  classical
  intro S _
  have hs : (fun X => tauVal n X a r) ⁻¹' S =
      (⋃ i : ℤ, {X : Seq | IsLeast (Iset n X a r) i} ∩ {_X | (i : ℝ) / n ∈ S}) ∪
      ((⋃ i : ℤ, {X : Seq | IsLeast (Iset n X a r) i})ᶜ ∩ {_X | a - 1 ∈ S}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    by_cases h : ∃ i, IsLeast (Iset n X a r) i
    · obtain ⟨i, hi⟩ := h
      rw [tauVal_eq hi]
      constructor
      · intro hv; exact Or.inl ⟨i, hi, hv⟩
      · rintro (⟨j, hj, hv⟩ | ⟨hno, -⟩)
        · rw [hj.unique hi] at hv; exact hv
        · exact absurd hi (hno i)
    · have : tauVal n X a r = a - 1 := by unfold tauVal; rw [dif_neg h]
      rw [this]
      push Not at h
      constructor
      · intro hv; exact Or.inr ⟨h, hv⟩
      · rintro (⟨j, hj, -⟩ | ⟨-, hv⟩)
        · exact absurd hj (h j)
        · exact hv
  rw [hs]
  exact (MeasurableSet.iUnion fun i => (measurableSet_isLeast n a r i).inter
    (MeasurableSet.const _)).union ((MeasurableSet.iUnion fun i =>
      measurableSet_isLeast n a r i).compl.inter (MeasurableSet.const _))

/-! ### Items (1) and (3) -/

set_option maxHeartbeats 2000000 in
/-- **Theorem `thm-cone-limit`, items (1) and (3)** (conditional on the imported results). -/
theorem cone_limit_13 (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ∀ᵐ ω ∂C.P,
      TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (ZB C.B p ω) atTop ∧
      ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
        tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε := by
  classical
  obtain ⟨C0⟩ := SC p hp0 hp
  set e : ℕ → ℚ × ℚ := fun k => Denumerable.ofNat (ℚ × ℚ) k
  set F : ℕ → ℕ → Seq → ℝ := fun k n X =>
    if 0 < (e k).2 then tauVal n X (e k).1 (e k).2 else 0
  set G : ℕ → (ℝ → ℝ × ℝ) → ℝ := fun k Z =>
    if 0 < (e k).2 then tauZ Z (e k).1 (e k).2 else 0
  have hFm : ∀ k n, Measurable (F k n) := fun k n => by
    simp only [F]
    split_ifs
    · exact measurable_tauVal n _ _
    · exact measurable_const
  have hprob : ∀ k, ∀ ε > 0, Tendsto (fun n => C0.P {ω | ε < |F k n (C0.Xs n ω) -
      G k (ZB C0.B p ω)|}) atTop (𝓝 0) := by
    intro k ε hε
    by_cases hr : 0 < (e k).2
    · have hFc := F_conv Shi Shi2 Sup NotMin MU MC ML CTE C0.B C0.hB C0.hind p hp0 hp C0.Xs
        C0.hXm C0.hlaw C0.hconv (e k).1 (e k).2 (by exact_mod_cast hr) hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFc
        (fun _ => zero_le') (fun n => measure_mono fun ω hω hc => ?_)
      obtain ⟨i, hi, hci⟩ := hc
      simp only [Set.mem_ofPred_eq, F, G, if_pos hr] at hω
      rw [tauVal_eq hi] at hω
      linarith
    · have : ∀ n, {ω | ε < |F k n (C0.Xs n ω) - G k (ZB C0.B p ω)|} = ∅ := fun n => by
        ext ω; simp only [F, G, if_neg hr, sub_zero, abs_zero, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_lt]; exact hε.le
      simp only [this, measure_empty, tendsto_const_nhds]
  obtain ⟨C, hC⟩ := RC p C0 F G hFm hprob
  refine ⟨C, ?_⟩
  have hne : ∀ᵐ ω ∂C.P, ∀ k : ℕ, 0 < (e k).2 →
      (tauSet (ZB C.B p ω) (e k).1 (e k).2).Nonempty := by
    rw [ae_all_iff]
    intro k
    by_cases hr : 0 < (e k).2
    · filter_upwards [CTE C.P C.B C.hB C.hind p hp0 hp (e k).1 (e k).2 (by exact_mod_cast hr)]
        with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hr
  filter_upwards [C.hconv, hC, hne, ae_continuous_ZB C.B C.hB p] with ω h1 h2 h3 h4
  refine ⟨h1, fun a r hr ε hε => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, e k = (a, r) :=
    ⟨Denumerable.eqv (ℚ × ℚ) (a, r), (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, r)⟩
  have hlim := h2 k
  simp only [F, G, hk, if_pos hr] at hlim
  have hτ := tauZ_mem h4 (show (0 : ℝ) ≤ r by exact_mod_cast hr.le)
    (by have := h3 k (by rw [hk]; exact hr); rwa [hk] at this)
  set ε0 := min ε (1 / 2)
  have hε0 : 0 < ε0 := lt_min hε (by norm_num)
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε0 hε0] with n hn
  rw [Real.dist_eq] at hn
  classical
  by_cases hex : ∃ i, IsLeast (Iset n (C.Xs n ω) a r) i
  · obtain ⟨i, hi⟩ := hex
    rw [tauVal_eq hi] at hn
    exact ⟨i, hi, hn.le.trans (min_le_left _ _)⟩
  · exfalso
    have : tauVal n (C.Xs n ω) a r = (a : ℝ) - 1 := by unfold tauVal; rw [dif_neg hex]
    rw [this] at hn
    have := hτ.1
    rw [abs_lt] at hn
    have : ε0 ≤ 1 / 2 := min_le_right _ _
    linarith [hn.1]

end PS
end GMS
