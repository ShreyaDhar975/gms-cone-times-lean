import GMSConeTimes.FSymMain

/-!
# Ingredients for Lemma `prop-K-regularity`: a word of length `m` has `≳ √m` burgers of each type

* `Imported.BMNotAtMin`: for each coordinate of the limit `Z`, `P(Z_b(1) − min_{[0,1]} Z_b ≤ c) → 0`
  as `c → 0` (Brownian motion at a fixed time is a.s. not at its running minimum; equivalently,
  `Z_b(1) − min Z_b` has no atom at `0`). Not in Mathlib; stated as an explicit hypothesis.
* `few_burgers_small`: for each `η > 0` there is `c > 0` with
  `P(X(1,m) has fewer than c√m burgers of type b) ≤ η` for all large `m`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS

namespace Imported

/-- **Brownian motion is a.s. not at its running minimum at time `1`**, for each coordinate of
the limit `Z` of Theorem `prop-burger-limit`. -/
def BMNotAtMin : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 → ∀ (b : Burger), ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
      (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
        XA.crd b (Zlimit B p 1 ω XA.tOne) - XA.crd b (Zlimit B p 1 ω t) ≤ c}).toReal ≤ η

end Imported

namespace KR

open XA FS

/-! ### Grid bound for the interpolated path -/

lemma crd_Dint (X : Seq) (b : Burger) (k : ℤ) : crd b (Dint X k) = dB X b k := by
  cases b <;> rfl

lemma crd_add (b : Burger) (z w : ℝ × ℝ) : crd b (z + w) = crd b z + crd b w := by
  cases b <;> rfl

lemma crd_smul (b : Burger) (r : ℝ) (z : ℝ × ℝ) : crd b (r • z) = r * crd b z := by
  cases b <;> rfl

/-- If `D_b(m) − D_b(s) ≤ c√m` at all grid points `s ∈ [0, m]`, then
`Z^m_b(1) − Z^m_b(t) ≤ c` for all `t ∈ [0, 1]`. -/
lemma grid_bound {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {c : ℝ}
    (h : ∀ s : ℤ, 0 ≤ s → s ≤ m → ((dB X b m - dB X b s : ℤ) : ℝ) ≤ c * √(m : ℝ))
    (t : Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) :
    crd b (ZnPath m X 1 tOne) - crd b (ZnPath m X 1 t) ≤ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have habs : |((m : ℕ) : ℤ)| ≤ m := by rw [abs_of_nonneg (by positivity)]
  have hone : crd b (ZnPath m X 1 tOne) = (dB X b m : ℝ) / √(m : ℝ) := by
    have := dB_Zn hm hX habs b
    rw [pt_one hm habs] at this
    rw [eq_div_iff hs.ne', this]; ring
  set x := (m : ℝ) * t
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ m := by
    have : (t : ℝ) ≤ 1 := t.2.2
    calc x = m * t := rfl
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left this hm0.le
      _ = m := mul_one _
  set k := ⌊x⌋
  set f := Int.fract x
  have hfx : f = x - k := rfl
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 hx0
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := (Int.floor_le x).trans hx1
    exact_mod_cast this
  have hZt : √(m : ℝ) * crd b (ZnPath m X 1 t) = (1 - f) * dB X b k + f * dB X b (k + 1) := by
    rw [ZnPath_apply m hm X hX, crd_smul]
    simp only [linInterp, crd_add, crd_smul, crd_Dint]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hA := h k hk0 hkm
  have hD : ((dB X b m : ℤ) : ℝ) - dB X b k ≤ c * √(m : ℝ) := by push_cast at hA; linarith
  have key : (dB X b m : ℝ) - ((1 - f) * dB X b k + f * dB X b (k + 1)) ≤ c * √(m : ℝ) := by
    rcases hf0.lt_or_eq with hfp | hf0'
    · have hk1 : k + 1 ≤ m := by
        have hlt : (k : ℝ) < x := by
          rcases (Int.floor_le x).lt_or_eq with h' | h'
          · exact h'
          · exfalso; have : f = 0 := by rw [hfx, h']; ring
            linarith
        have : (k : ℝ) < m := lt_of_lt_of_le hlt hx1
        have : k < (m : ℤ) := by exact_mod_cast this
        omega
      have hB := h (k + 1) (by omega) hk1
      have hD' : ((dB X b m : ℤ) : ℝ) - dB X b (k + 1) ≤ c * √(m : ℝ) := by
        push_cast at hB; linarith
      nlinarith [mul_le_mul_of_nonneg_left hD (sub_nonneg.2 hf1.le),
        mul_le_mul_of_nonneg_left hD' hf0]
    · rw [← hf0']; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hD
  rw [hone]
  have h2 : √(m : ℝ) * ((dB X b m : ℝ) / √(m : ℝ) - crd b (ZnPath m X 1 t)) ≤ √(m : ℝ) * c := by
    rw [mul_sub, mul_div_cancel₀ _ hs.ne', hZt]; linarith
  exact le_of_mul_le_mul_left h2 hs

/-! ### The functional `N_b(γ) = sup_{t ∈ [0,1]} (γ_b(1) − γ_b(t))⁺` -/

/-- The coordinate of type `b`, as a continuous map. -/
def crdC (b : Burger) : C(ℝ × ℝ, ℝ) := ⟨crd b, by cases b <;> [exact continuous_snd; exact continuous_fst]⟩

/-- `z ↦ (−z_b)⁺`. -/
def negC (b : Burger) : C(ℝ × ℝ, ℝ) := ⟨fun z => max 0 (-crd b z), by
  exact continuous_const.max ((crdC b).continuous.neg)⟩

/-- `γ(ρ⁺ ·) − γ(1)`. -/
def difP (γ : PathT) : C(Set.Icc (-1 : ℝ) 1, ℝ × ℝ) :=
  γ.comp rhoP - ContinuousMap.const _ (γ tOne)

lemma continuous_difP : Continuous difP :=
  (ContinuousMap.continuous_precomp rhoP).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const tOne))

def Nb (b : Burger) (γ : PathT) : ℝ := ‖(negC b).comp (difP γ)‖

lemma continuous_Nb (b : Burger) : Continuous (Nb b) :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp (negC b)).comp continuous_difP)

lemma Nb_apply (b : Burger) (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) :
    (negC b).comp (difP γ) t = max 0 (crd b (γ tOne) - crd b (γ (rhoP t))) := by
  simp only [ContinuousMap.comp_apply, negC, ContinuousMap.coe_mk, difP, ContinuousMap.sub_apply,
    ContinuousMap.const_apply]
  cases b <;> simp [crd] <;> ring_nf

lemma Nb_gt {b : Burger} {γ : PathT} {c : ℝ} (hc : 0 ≤ c) (h : c < Nb b γ) :
    ∃ t, c < crd b (γ tOne) - crd b (γ (rhoP t)) := by
  by_contra hcon
  push Not at hcon
  have : Nb b γ ≤ c := by
    refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
    rw [Nb_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hc (hcon t)
  linarith

lemma Nb_lt {b : Burger} {γ : PathT} {c : ℝ} (h : Nb b γ < c) (t : Set.Icc (-1 : ℝ) 1) :
    crd b (γ tOne) - crd b (γ (rhoP t)) < c := by
  have := (ContinuousMap.norm_coe_le_norm ((negC b).comp (difP γ)) t).trans_lt h
  rw [Nb_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at this
  exact lt_of_le_of_lt (le_max_right _ _) this

/-- `Φ'(γ) = clamp((N_b(γ) − c)/c)`. -/
def PhiNb (b : Burger) (c : ℝ) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => GMS.clamp01 ((Nb b γ - c) / c),
      continuous_clamp01.comp (((continuous_Nb b).sub continuous_const).div_const _)⟩ 1
    (fun x y => by
      have h1 := clamp01_nonneg ((Nb b x - c) / c)
      have h2 := clamp01_le_one ((Nb b x - c) / c)
      have h3 := clamp01_nonneg ((Nb b y - c) / c)
      have h4 := clamp01_le_one ((Nb b y - c) / c)
      rw [Real.dist_eq, abs_le]
      exact ⟨by simp only [ContinuousMap.coe_mk]; linarith, by simp only [ContinuousMap.coe_mk]; linarith⟩)

lemma PhiNb_apply (b : Burger) (c : ℝ) (γ : PathT) :
    PhiNb b c γ = GMS.clamp01 ((Nb b γ - c) / c) := rfl

/-! ### A sharper portmanteau-type lemma -/

theorem eventually_lower' {p : unitInterval} (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ)
    (hΦ1 : ∀ γ, Φ γ ≤ 1) (S : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L))
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∈ S L) {I : ℝ}
    (hI : Tendsto (fun L : ℕ => ∫ X, Φ (ZnPath L X 1) ∂(mu p)) atTop (𝓝 I)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, I - δ ≤ (mu p (S L)).toReal := by
  have hle : ∀ L, (∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∈ S L) →
      ∫ X, Φ (ZnPath L X 1) ∂(mu p) ≤ (mu p (S L)).toReal := by
    intro L hL
    by_cases hint : Integrable (fun X => Φ (ZnPath L X 1)) (mu p)
    · rw [← measureReal_def, ← integral_indicator_one (hS L)]
      refine integral_mono_ae hint ((integrable_const (μ := mu p) (1 : ℝ)).indicator (hS L)) ?_
      filter_upwards [hL] with X hX
      rcases (hΦ0 (ZnPath L X 1)).lt_or_eq with hpos | h0
      · rw [Set.indicator_of_mem (hX hpos), Pi.one_apply]; exact hΦ1 _
      · rw [← h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) X
    · rw [integral_undef hint]; exact ENNReal.toReal_nonneg
  have h1 : ∀ᶠ L in atTop, I - δ < ∫ X, Φ (ZnPath L X 1) ∂(mu p) :=
    hI.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, hincl] with L hL1 hL2
  linarith [hle L hL2]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma integral_ge_closed (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ) (K : Set PathT) (hK : IsClosed K)
    (hK1 : ∀ γ ∈ K, Φ γ = 1) :
    (P' (Zlimit B p 1 ⁻¹' K)).toReal ≤ ∫ ω, Φ (Zlimit B p 1 ω) ∂P' := by
  have hZ := aemeasurable_Zlimit B hB p
  set ν := P'.map (Zlimit B p 1)
  rw [← integral_map hZ Φ.continuous.aestronglyMeasurable]
  have hle : ∫ γ, K.indicator (1 : PathT → ℝ) γ ∂ν ≤ ∫ γ, Φ γ ∂ν := by
    refine integral_mono ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet)
      (Φ.integrable ν) (fun γ => ?_)
    by_cases hγ : γ ∈ K
    · rw [Set.indicator_of_mem hγ, hK1 γ hγ, Pi.one_apply]
    · rw [Set.indicator_of_notMem hγ]; exact hΦ0 γ
  rw [integral_indicator_one hK.measurableSet, measureReal_def,
    Measure.map_apply_of_aemeasurable hZ hK.measurableSet] at hle
  exact hle

/-! ### Few burgers are unlikely -/

lemma cB_ge_suffix {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {m : ℕ} {s : ℤ}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) :
    ((dB X b m - dB X b s : ℤ) : ℝ) ≤ cB (window X 1 m) b := by
  have h1 := cB_ge hX b (s + 1) (m - s).toNat
  rw [show s + 1 + ((m - s).toNat : ℤ) - 1 = m by omega, show s + 1 - 1 = s by ring] at h1
  have h2 := cB_le_uv (segment X 1 s) (segment X (s + 1) m) b
  rw [← Sheffield.Proved.segment_append X 1 s m (by omega) hsm] at h2
  have h2' : (cB (window X (s + 1) m) b : ℝ) ≤ cB (window X 1 m) b := by exact_mod_cast h2
  exact h1.trans h2'

/-- For each `η > 0` there is `c > 0` such that `P(X(1,m)` has `< c√m` burgers of type `b`) `≤ η`
for all large `m`. -/
theorem few_burgers_small (NotMin : Imported.BMNotAtMin) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (b : Burger) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      (mu p {X | (cB (window X 1 m) b : ℝ) < c * √(m : ℝ)}).toReal ≤ η := by
  obtain ⟨c', hc', hstuck⟩ := NotMin P' B hB hind p hp b (η / 2) (by linarith)
  set c := c' / 2
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  set Φ := PhiNb b c
  set T : ℕ → Set Seq := fun m => {X | c * √(m : ℝ) ≤ (cB (window X 1 m) b : ℝ)}
  have hT : ∀ m, MeasurableSet (T m) := fun m =>
    (depOn_window (a := 1) (b := (m : ℤ)) (fun r => c * √(m : ℝ) ≤ (cB r b : ℝ))).measurableSet
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  set I := ∫ ω, Φ (Zlimit B p 1 ω) ∂P'
  -- `I ≥ 1 − η/2`
  have hI : 1 - η / 2 ≤ I := by
    set K : Set PathT := {γ | c' ≤ Nb b γ}
    have hK : IsClosed K := isClosed_le continuous_const (continuous_Nb b)
    have hK1 : ∀ γ ∈ K, Φ γ = 1 := fun γ hγ => by
      rw [PhiNb_apply]
      refine clamp01_of_one_le ?_
      rw [le_div_iff₀ hc]
      have : c' ≤ Nb b γ := hγ
      simp only [c] at this ⊢; linarith
    have h1 := integral_ge_closed B hB p Φ (fun γ => clamp01_nonneg _) K hK hK1
    have hsub : (Zlimit B p 1 ⁻¹' K)ᶜ ⊆ {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
        crd b (Zlimit B p 1 ω tOne) - crd b (Zlimit B p 1 ω t) ≤ c'} := by
      intro ω hω t ht
      simp only [Set.mem_compl_iff, Set.mem_preimage, K, Set.mem_ofPred_eq, not_le] at hω
      have := Nb_lt hω t
      rw [rhoP_of_nonneg t ht] at this
      exact this.le
    have h2 : 1 ≤ (P' (Zlimit B p 1 ⁻¹' K)).toReal +
        (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
          crd b (Zlimit B p 1 ω tOne) - crd b (Zlimit B p 1 ω t) ≤ c'}).toReal := by
      have hu : (1 : ENNReal) ≤ P' (Zlimit B p 1 ⁻¹' K) + P' (Zlimit B p 1 ⁻¹' K)ᶜ := by
        rw [← measure_univ (μ := P'), ← Set.union_compl_self (Zlimit B p 1 ⁻¹' K)]
        exact measure_union_le _ _
      have hu2 := hu.trans (add_le_add le_rfl (measure_mono hsub))
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hu2
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    linarith
  -- the inclusion `{Φ(Zᵐ) > 0} ⊆ T_m`
  have hincl : ∀ᶠ m : ℕ in atTop, ∀ᵐ X ∂(mu p), 0 < Φ (ZnPath m X 1) → X ∈ T m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards [ae_noflex p] with X hX hΦ
    rw [PhiNb_apply] at hΦ
    have hN : c < Nb b (ZnPath m X 1) := by
      have := pos_of_clamp01_pos hΦ
      rw [lt_div_iff₀ hc] at this; linarith
    obtain ⟨t, ht⟩ := Nb_gt hc.le hN
    by_contra hnot
    simp only [T, Set.mem_ofPred_eq, not_le] at hnot
    have hgrid : ∀ s : ℤ, 0 ≤ s → s ≤ m → ((dB X b m - dB X b s : ℤ) : ℝ) ≤ c * √(m : ℝ) :=
      fun s hs0 hsm => (cB_ge_suffix hX b hs0 hsm).trans hnot.le
    have := grid_bound hm hX b hgrid (rhoP t) (by rw [coe_rhoP]; exact le_max_right _ _)
    linarith
  have hev := eventually_lower' Φ (fun γ => clamp01_nonneg _) (fun γ => clamp01_le_one _) T hT
    hincl hlim (η / 2) (by linarith)
  filter_upwards [hev] with m hm
  have hmS : MeasurableSet {X : Seq | (cB (window X 1 m) b : ℝ) < c * √(m : ℝ)} :=
    (depOn_window (a := 1) (b := (m : ℤ)) (fun r => (cB r b : ℝ) < c * √(m : ℝ))).measurableSet
  have hc : {X : Seq | (cB (window X 1 m) b : ℝ) < c * √(m : ℝ)} = (T m)ᶜ := by
    ext X; simp [T]
  rw [hc, prob_compl_eq_one_sub (hT m), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]
  linarith

end KR
end GMS
