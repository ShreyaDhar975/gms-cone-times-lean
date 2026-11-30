import GMSConeTimes.MatchWindow
import GMSConeTimes.ConeTime

/-!
# §6.2: two-sided paths and the times `τ^{a,r}`, `ιₙ^{a,r}`

* `Zfull n X : ℝ → ℝ²`, the path `Zⁿ` of eq. `eqn-Z^n-def` on all of `ℝ` (it restricts to
  `ZnPath n X T` on `[−T, T]`, `Zfull_eq`), continuous (`continuous_Zfull`).
* `ZB B p ω : ℝ → ℝ²`, the two-sided correlated Brownian motion of eq. `eqn-bm-cov` (it restricts
  to `Zlimit B p T ω`, `Zlimit_eq_ZB`), a.s. continuous.
* `coneR Z r t`: `Z(s) ≥ Z(t)` coordinatewise on `[t − r, t]`; `tauSet Z a r` and
  `tauZ Z a r = inf tauSet` (the time `τ^{a,r}` of Theorem `thm-cone-limit`: the smallest
  `π/2`-cone time `t ≥ a` with `t − v_Z(t) ≥ r`; equivalence in `coneR_iff`).
* `Iset n X a r` and its least element `ιₙ^{a,r}`: `X_i = F`, `i ≥ an`, `i − φ(i) ≥ rn − 1`.

**Imported hypothesis `Imported.ConeTimeExists`.** For every `a` and `r > 0`, a.s. the correlated
Brownian motion has a `π/2`-cone time `t ≥ a` with `t − v_Z(t) ≥ r` (i.e. `τ^{a,r} < ∞`; the
paper: "Since `τ` is a.s. finite"). Positively correlated Brownian motion a.s. has `π/2`-cone
times ([Shi], [Evans]); by Brownian scaling and the stationarity and independence of increments
such times with excursions of length `≥ r` occur after any fixed time.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### The two-sided paths -/

/-- `Zⁿ(t) = Lmap(n^{−1/2} A(nt))` for all `t ∈ ℝ`. -/
def Zfull (n : ℕ) (X : Seq) (t : ℝ) : ℝ × ℝ :=
  Lmap ((√(n : ℝ))⁻¹ • Apath X (t / ((√(n : ℝ))⁻¹) ^ 2))

lemma Zfull_eq (n : ℕ) (X : Seq) (T : ℝ) (t : Set.Icc (-T) T) :
    ZnPath n X T t = Zfull n X t := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp only [ZnPath, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Zfull,
      rescaledPath, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_smul]
  · have hs : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn))
    simp only [ZnPath, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Zfull]
    rw [rescaledPath_apply X hs]

lemma Zfull_apply {n : ℕ} (hn : 1 ≤ n) (X : Seq) (h : ∀ k, Y X k ≠ .flex) (t : ℝ) :
    Zfull n X t = (√(n : ℝ))⁻¹ • linInterp (Dint X) (n * t) := by
  have hmem : t ∈ Set.Icc (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have := ZnPath_apply n hn X h (|t| + 1) ⟨t, hmem⟩
  rwa [Zfull_eq] at this

/-- Continuity on `ℝ` of a function that agrees with a continuous function on each `[−T, T]`. -/
lemma continuous_of_Icc {f : ℝ → ℝ × ℝ} (g : ∀ T : ℝ, C(Set.Icc (-T) T, ℝ × ℝ))
    (hg : ∀ T (t : Set.Icc (-T) T), g T t = f t) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t0
  set T := |t0| + 1
  have hT : -T < T := by have := abs_nonneg t0; simp only [T]; linarith
  have hc : Continuous fun t => g T (Set.projIcc (-T) T hT.le t) :=
    (g T).continuous.comp continuous_projIcc
  have heq : (fun t => g T (Set.projIcc (-T) T hT.le t)) =ᶠ[𝓝 t0] f := by
    have hmem : Set.Ioo (-T) T ∈ 𝓝 t0 := Ioo_mem_nhds (by
      have := neg_abs_le t0; simp only [T]; linarith) (by
      have := le_abs_self t0; simp only [T]; linarith)
    filter_upwards [hmem] with t ht
    rw [hg, Set.projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩]
  exact (hc.continuousAt).congr heq

lemma continuous_Zfull (n : ℕ) (X : Seq) : Continuous (Zfull n X) :=
  continuous_of_Icc (fun T => ZnPath n X T) (fun T t => Zfull_eq n X T t)

/-- The two-sided correlated Brownian motion `Z = Lmap(B⁰(αt), B¹(t))` for `t ≥ 0`,
`Lmap(B²(α|t|), B³(|t|))` for `t < 0` (the formula of `bmLimitPath`). -/
def ZB {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (ω : Ω') (t : ℝ) : ℝ × ℝ :=
  Lmap (if 0 ≤ t then (B 0 (Real.toNNReal (alpha p * t)) ω, B 1 (Real.toNNReal t) ω)
    else (B 2 (Real.toNNReal (alpha p * -t)) ω, B 3 (Real.toNNReal (-t)) ω))

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma ae_Zlimit_eq_ZB (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) :
    ∀ᵐ ω ∂P', ∀ T (t : Set.Icc (-T) T), Zlimit B p T ω t = ZB B p ω t := by
  have hc : ∀ᵐ ω ∂P', ∀ i, Continuous (B i · ω) := ae_all_iff.2 fun i => (hB i).cont
  have h0 : ∀ᵐ ω ∂P', ∀ i, B i 0 ω = 0 := ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [hc, h0] with ω hcω h0ω T t
  have hr := Sheffield.Proved.BM.bmRaw_continuous B (alpha p) T ω hcω h0ω
  simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw B (alpha p) T ω hr t]
  rfl

lemma ae_continuous_ZB (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) : ∀ᵐ ω ∂P', Continuous (ZB B p ω) := by
  filter_upwards [ae_Zlimit_eq_ZB B hB p] with ω hω
  exact continuous_of_Icc (fun T => Zlimit B p T ω) hω

/-! ### Cone times with long excursions -/

/-- `Z(s) ≥ Z(t)` coordinatewise for `s ∈ [t − r, t]`. -/
def coneR (Z : ℝ → ℝ × ℝ) (r t : ℝ) : Prop := ∀ s ∈ Icc (t - r) t, InCone Z t s

/-- The `π/2`-cone times `t ≥ a` with `t − v_Z(t) ≥ r`. -/
def tauSet (Z : ℝ → ℝ × ℝ) (a r : ℝ) : Set ℝ := {t | a ≤ t ∧ coneR Z r t}

/-- `τ^{a,r}`: the smallest element of `tauSet`. -/
def tauZ (Z : ℝ → ℝ × ℝ) (a r : ℝ) : ℝ := sInf (tauSet Z a r)

/-- Faithfulness: for `r > 0`, `coneR Z r t` iff `t` is a cone time with `t − v_Z(t) ≥ r`
(when the set of `t'` in Definition `def-cone-time` is bounded below, as it is a.s. for `Z`). -/
lemma coneR_iff {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {r t : ℝ} (hr : 0 < r)
    (hb : BddBelow (coneSet Z t)) : coneR Z r t ↔ IsConeTime Z t ∧ r ≤ t - vZ Z t := by
  constructor
  · intro h
    have hmem : t - r ∈ coneSet Z t := ⟨by linarith, h⟩
    refine ⟨⟨_, hmem⟩, ?_⟩
    have := csInf_le hb hmem
    unfold vZ; linarith
  · rintro ⟨hct, hv⟩ s hs
    exact inCone_Icc_vZ hZ hct hb s ⟨by linarith [hs.1], hs.2⟩

lemma isClosed_tauSet {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (tauSet Z a r) := by
  have : tauSet Z a r = Ici a ∩ ⋂ u ∈ Icc (0 : ℝ) 1,
      {t | (Z t).1 ≤ (Z (t - r * u)).1 ∧ (Z t).2 ≤ (Z (t - r * u)).2} := by
    ext t
    simp only [tauSet, coneR, InCone, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
    refine and_congr_right fun _ => ⟨fun h u hu => h _ ⟨?_, ?_⟩, fun h s hs => ?_⟩
    · linarith [mul_le_of_le_one_right hr hu.2]
    · linarith [mul_nonneg hr hu.1]
    · rcases eq_or_lt_of_le hr with hr0 | hr0
      · have : s = t := le_antisymm hs.2 (by rw [← hr0] at hs; linarith [hs.1])
        subst this; exact ⟨le_rfl, le_rfl⟩
      · have := h ((t - s) / r) ⟨div_nonneg (by linarith [hs.2]) hr0.le,
          (div_le_one hr0).2 (by linarith [hs.1])⟩
        rwa [mul_div_cancel₀ _ hr0.ne', sub_sub_cancel] at this
  rw [this]
  refine isClosed_Ici.inter (isClosed_biInter fun u _ => ?_)
  have h1 : Continuous fun t => Z (t - r * u) := hZ.comp (continuous_id.sub continuous_const)
  exact (isClosed_le (continuous_fst.comp hZ) (continuous_fst.comp h1)).inter
    (isClosed_le (continuous_snd.comp hZ) (continuous_snd.comp h1))

lemma tauZ_mem {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a r : ℝ} (hr : 0 ≤ r)
    (hne : (tauSet Z a r).Nonempty) : tauZ Z a r ∈ tauSet Z a r :=
  (isClosed_tauSet hZ a hr).csInf_mem hne ⟨a, fun _ h => h.1⟩

lemma tauZ_le {Z : ℝ → ℝ × ℝ} {a r t : ℝ} (ht : t ∈ tauSet Z a r) : tauZ Z a r ≤ t :=
  csInf_le ⟨a, fun _ h => h.1⟩ ht

/-! ### The discrete times -/

/-- The integers `i ≥ an` with `X_i = F` and `i − φ(i) ≥ rn − 1`. -/
def Iset (n : ℕ) (X : Seq) (a r : ℝ) : Set ℤ :=
  {i | a * n ≤ i ∧ X i = .flex ∧ ∃ m, phi X i = some m ∧ r * n - 1 ≤ ((i - m : ℤ) : ℝ)}

/-- `τₙ^{a,r}` is within `ε` of `t`: `ιₙ^{a,r} = min Iset` exists and `|ιₙ/n − t| ≤ ε`. -/
def tauClose (n : ℕ) (X : Seq) (a r t ε : ℝ) : Prop :=
  ∃ i, IsLeast (Iset n X a r) i ∧ |(i : ℝ) / n - t| ≤ ε

end PS

namespace Imported

/-- `τ^{a,r} < ∞` a.s. (see the module docstring). -/
def ConeTimeExists : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ a r : ℝ, 0 < r →
      ∀ᵐ ω ∂P', (PS.tauSet (PS.ZB B p ω) a r).Nonempty

end Imported

end GMS
