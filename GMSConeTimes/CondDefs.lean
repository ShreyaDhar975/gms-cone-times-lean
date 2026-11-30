import GMSConeTimes.ConeLimit

/-!
# Corollary `prop-cone-limit-no-burger`: definitions

* `extUp Z`: `Z` on `(−∞, 0]`, continued by `Z(0) + (t, t)` for `t > 0`. It agrees with `Z` on
  `(−∞, 0]` and has no `π/2`-cone times in `(0, ∞)` (`not_isConeTime_extUp`), so cone-time data of
  `extUp Z` at times `≤ 0` are those of `Z` (`cone_congr`).
* `Zhat γ w`: the conditioned limit path `Ẑ` built from a meander piece `γ` (on `[−1, 0]`) and a
  two-sided path `w` (used at times `≤ 0`): `Ẑ(t) = γ(t)` on `[−1, 0]`, `Ẑ(t) = γ(−1) + w(t + 1)`
  for `t ≤ −1`.
* `IsMeanderLaw p M̂`: `M̂` is the limit law of Theorem `thm-no-burger-conv` (`no_burger_conv`
  gives existence).
* `CondCoupling p`: words `Xⁿ` of law `μ_p(· | Jp n)` coupled with `Ẑ = Zhat M (ZB B p)`, `M` of law
  `M̂` independent of the Brownian motions `B`, with `Zⁿ → Ẑ` uniformly on each `[−T, 0]` a.s.
* `tauValN`: `τ̂ₙ^{a,r}`, the minimum of `0` and `ιₙ^{a,r}/n` (`0` if `ιₙ` does not exist).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Paths on negative times -/

/-- `Z` on `(−∞,0]`, continued by `Z(0) + (t,t)` for `t > 0`. -/
def extUp (Z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := Z (min t 0) + (max t 0, max t 0)

lemma extUp_of_nonpos (Z : ℝ → ℝ × ℝ) {t : ℝ} (ht : t ≤ 0) : extUp Z t = Z t := by
  simp [extUp, min_eq_left ht, max_eq_right ht]

lemma extUp_of_pos (Z : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 < t) : extUp Z t = Z 0 + (t, t) := by
  simp [extUp, min_eq_right ht.le, max_eq_left ht.le]

lemma continuous_extUp {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) : Continuous (extUp Z) :=
  (hZ.comp (continuous_id.min continuous_const)).add
    ((continuous_id.max continuous_const).prodMk (continuous_id.max continuous_const))

lemma extUp_congr {Z Z' : ℝ → ℝ × ℝ} (h : ∀ t ≤ 0, Z t = Z' t) : extUp Z = extUp Z' := by
  funext t
  simp only [extUp, h (min t 0) (min_le_right _ _)]

/-- `extUp Z` has no cone times in `(0, ∞)`. -/
lemma not_isConeTime_extUp (Z : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 < t) : ¬ IsConeTime (extUp Z) t := by
  rintro ⟨t', ht', hc⟩
  set s := max t' (t / 2)
  have hs1 : t' ≤ s := le_max_left _ _
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hst : s < t := max_lt ht' (by linarith)
  have := (hc s ⟨hs1, hst.le⟩).1
  rw [extUp_of_pos Z ht, extUp_of_pos Z hs0] at this
  simp only [Prod.fst_add] at this
  linarith

/-! ### Cone-time data depend only on the past -/

section congr

variable {f g : ℝ → ℝ × ℝ}

lemma coneSet_congr {t : ℝ} (h : ∀ s ≤ t, f s = g s) : coneSet f t = coneSet g t := by
  ext t'
  simp only [coneSet, Set.mem_ofPred_eq, InCone]
  refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
  rw [h s hs.2, h t le_rfl]

lemma isConeTime_congr {t : ℝ} (h : ∀ s ≤ t, f s = g s) : IsConeTime f t ↔ IsConeTime g t := by
  unfold IsConeTime; rw [coneSet_congr h]

lemma vZ_congr {t : ℝ} (h : ∀ s ≤ t, f s = g s) : vZ f t = vZ g t := by
  unfold vZ; rw [coneSet_congr h]

/-- `v_Z(t) ≤ max t 0` (with the junk value `0` of `sInf` when the cone set is empty or unbounded). -/
lemma vZ_le_max (Z : ℝ → ℝ × ℝ) (t : ℝ) : vZ Z t ≤ max t 0 := by
  unfold vZ
  by_cases hne : (coneSet Z t).Nonempty
  · by_cases hb : BddBelow (coneSet Z t)
    · obtain ⟨t', ht'⟩ := hne
      exact (csInf_le hb ht').trans (ht'.1.le.trans (le_max_left _ _))
    · rw [Real.sInf_of_not_bddBelow hb]; exact le_max_right _ _
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]; exact le_max_right _ _

lemma uSet_congr {t : ℝ} (h : ∀ s ≤ t, f s = g s) : uSet f t = uSet g t := by
  ext ts
  simp only [uSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr (exists_congr fun s => and_congr_right fun hs => ?_)
    (exists_congr fun s => and_congr_right fun hs => ?_)
  · rw [h s hs.2, h t le_rfl]
  · rw [h s hs.2, h t le_rfl]

lemma uZ_congr {t : ℝ} (h : ∀ s ≤ t, f s = g s) : uZ f t = uZ g t := by
  unfold uZ; rw [uSet_congr h]

lemma isLeftConeTime_congr {t : ℝ} (h : ∀ s ≤ max t 0, f s = g s) :
    IsLeftConeTime f t ↔ IsLeftConeTime g t := by
  have h' : ∀ s ≤ t, f s = g s := fun s hs => h s (hs.trans (le_max_left _ _))
  unfold IsLeftConeTime
  rw [isConeTime_congr h', vZ_congr h', h t (le_max_left _ _), h _ (vZ_le_max g t)]

lemma isRightConeTime_congr {t : ℝ} (h : ∀ s ≤ max t 0, f s = g s) :
    IsRightConeTime f t ↔ IsRightConeTime g t := by
  have h' : ∀ s ≤ t, f s = g s := fun s hs => h s (hs.trans (le_max_left _ _))
  unfold IsRightConeTime
  rw [isConeTime_congr h', vZ_congr h', h t (le_max_left _ _), h _ (vZ_le_max g t)]

lemma coneR_congr {r t : ℝ} (h : ∀ s ≤ t, f s = g s) : coneR f r t ↔ coneR g r t := by
  unfold coneR InCone
  refine forall₂_congr fun s hs => ?_
  rw [h s hs.2, h t le_rfl]

end congr

/-- Every `t ∈ tauSet (extUp Z) a r` (`r > 0`) is `≤ 0`. -/
lemma le_zero_of_mem_tauSet_extUp {Z : ℝ → ℝ × ℝ} {a r t : ℝ} (hr : 0 < r)
    (ht : t ∈ tauSet (extUp Z) a r) : t ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set s := max (t - r) (t / 2)
  have hs1 : t - r ≤ s := le_max_left _ _
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hst : s < t := max_lt (by linarith) (by linarith)
  have hc : coneR (extUp Z) r t := ht.2
  have := (hc s ⟨hs1, hst.le⟩).1
  rw [extUp_of_pos Z hpos, extUp_of_pos Z hs0] at this
  simp only [Prod.fst_add] at this
  linarith

lemma tauZ_extUp_le_zero (Z : ℝ → ℝ × ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    tauZ (extUp Z) a r ≤ 0 := by
  unfold tauZ
  by_cases hne : (tauSet (extUp Z) a r).Nonempty
  · obtain ⟨t, ht⟩ := hne
    exact (tauZ_le ht).trans (le_zero_of_mem_tauSet_extUp hr ht)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-! ### The conditioned limit path -/

lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

/-- `Ẑ(t) = γ(t)` on `[−1,0]` and `γ(−1) + w(t+1)` for `t ≤ −1` (`= γ(0)` for `t ≥ 0`). -/
def Zhat (γ : PathT) (w : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  γ (Set.projIcc (-1) 1 neg_one_le_one (min t 0)) + w (min (t + 1) 0)

lemma continuous_Zhat (γ : PathT) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    Continuous (Zhat γ w) :=
  (γ.continuous.comp (continuous_projIcc.comp (continuous_id.min continuous_const))).add
    (hw.comp ((continuous_id.add continuous_const).min continuous_const))

lemma Zhat_of_ge {γ : PathT} {w : ℝ → ℝ × ℝ} (hw : w 0 = 0) {t : ℝ} (ht : -1 ≤ t) :
    Zhat γ w t = γ (Set.projIcc (-1) 1 neg_one_le_one (min t 0)) := by
  simp [Zhat, min_eq_right (show (0 : ℝ) ≤ t + 1 by linarith), hw]

lemma Zhat_of_le {γ : PathT} {w : ℝ → ℝ × ℝ} {t : ℝ} (ht : t ≤ -1) :
    Zhat γ w t = γ ⟨-1, by norm_num, by norm_num⟩ + w (t + 1) := by
  have h1 : min t 0 = t := min_eq_left (by linarith)
  have h2 : min (t + 1) 0 = t + 1 := min_eq_left (by linarith)
  simp only [Zhat, h1, h2]
  congr 2
  exact Set.projIcc_of_le_left _ ht

/-! ### The meander law -/

/-- `M̂` is the limit law of Theorem `thm-no-burger-conv`. -/
def IsMeanderLaw (p : unitInterval) (Mhat : Measure PathT) : Prop :=
  IsProbabilityMeasure Mhat ∧ ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
    Tendsto (fun n : ℕ => (∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) /
      (mu p (Jp n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat))

lemma exists_meanderLaw (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ Mhat, IsMeanderLaw p Mhat := by
  obtain ⟨Mhat, h1, h2⟩ := no_burger_conv Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  exact ⟨Mhat, h1, h2⟩

end PS

/-! ### The conditioned coupling -/

/-- A coupling of the conditioned words `Xⁿ ~ μ_p(· | Jp n)` with `Ẑ = Zhat M (ZB B p)`. -/
structure CondCoupling (p : unitInterval) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : @Measure Ω mΩ
  prob : @IsProbabilityMeasure Ω mΩ P
  Mhat : Measure XA.PathT
  hMhat : PS.IsMeanderLaw p Mhat
  M : Ω → XA.PathT
  hMm : @Measurable Ω XA.PathT mΩ _ M
  hMlaw : @Measure.map Ω XA.PathT mΩ _ M P = Mhat
  B : Fin 4 → ℝ≥0 → Ω → ℝ
  hB : ∀ i, @IsBrownianReal Ω mΩ (B i) P
  hind : @iIndepFun Ω (Fin 4) mΩ (fun _ => ℝ≥0 → ℝ) (fun _ => MeasurableSpace.pi)
    (fun i ω => fun t => B i t ω) P
  hindM : @IndepFun Ω XA.PathT (Fin 4 → ℝ≥0 → ℝ) mΩ _ MeasurableSpace.pi M
    (fun ω i t => B i t ω) P
  Xs : ℕ → Ω → Seq
  hXm : ∀ n, @Measurable Ω Seq mΩ _ (Xs n)
  hlaw : ∀ n, @Measure.map Ω Seq mΩ _ (Xs n) P = (mu p)[|PS.Jp n]
  hconv : ∀ᵐ ω ∂P, ∀ T : ℝ, TendstoUniformlyOn (fun n => PS.Zfull n (Xs n ω))
    (PS.Zhat (M ω) (PS.ZB B p ω)) atTop (Icc (-T) 0)

attribute [instance] CondCoupling.mΩ CondCoupling.prob

/-- The limit path `Ẑ` of a conditioned coupling. -/
def CondCoupling.Zh {p : unitInterval} (C : CondCoupling p) (ω : C.Ω) : ℝ → ℝ × ℝ :=
  PS.Zhat (C.M ω) (PS.ZB C.B p ω)

namespace PS

/-! ### `τ̂ₙ` -/

open scoped Classical in
/-- `τ̂ₙ^{a,r}`: `ιₙ^{a,r}/n` if `ιₙ^{a,r}` exists and is `≤ 0`, and `0` otherwise. -/
def tauValN (n : ℕ) (X : Seq) (a r : ℝ) : ℝ :=
  if ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0 then tauVal n X a r else 0

lemma tauValN_eq {n : ℕ} {X : Seq} {a r : ℝ} {i : ℤ} (h : IsLeast (Iset n X a r) i)
    (hi : i ≤ 0) : tauValN n X a r = (i : ℝ) / n := by
  classical
  have hex : ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0 := ⟨i, h, hi⟩
  simp only [tauValN, hex, ↓reduceIte, tauVal_eq h]

lemma tauValN_eq_zero {n : ℕ} {X : Seq} {a r : ℝ} (h : ¬ ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0) :
    tauValN n X a r = 0 := by
  classical
  simp only [tauValN, h, ↓reduceIte]

lemma measurable_tauValN (n : ℕ) (a r : ℝ) : Measurable fun X => tauValN n X a r := by
  classical
  have hS : MeasurableSet {X : Seq | ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0} := by
    have : {X : Seq | ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0} =
        ⋃ i : ℤ, {X : Seq | IsLeast (Iset n X a r) i} ∩ {_X | i ≤ 0} := by
      ext X; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => (measurableSet_isLeast n a r i).inter
      (MeasurableSet.const _)
  exact Measurable.ite hS (measurable_tauVal n a r) measurable_const

end PS
end GMS
