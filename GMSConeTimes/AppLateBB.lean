import GMSConeTimes.AppLateB
import GMSConeTimes.LateFOrders

/-!
# Appendix A: late order-free windows with many burgers (observation 1, forward)

* `burgers_many`: for every `ε > 0` there is `θ > 0` with `P(X(−L,−1)` has `≥ θ√L` burgers of each
  type`) ≥ 1 − ε` for large `L`. Proof: the number of `b`-burgers of `X(1−j, 0)` is at least
  `−d_b(−j)` (`dB_bounds`, exactly: no `F` correction), the running minimum of each coordinate of
  `Z` on `[−1,0]` is a.s. negative (`MinCDFCont`), and `burger_limit`.
* `lateB_burgers`: for `ε ∈ (0,1)` there are `ζ₁ ∈ (0,ε)` and `δ₁ > 0` such that for large `n`,
  with probability `≥ 1 − ε` some `i ∈ [⌈ζ₁n⌉+1, ⌊εn⌋]` has `X(−(i−1),−1)` order-free with
  `≥ δ₁√n` burgers of each type and `X_{−i}` a burger (`LBe`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### Deterministic part -/

lemma burgers_suffix_count (u v : List Sym) (b : Burger) :
    cB (reduce v) b ≤ cB (reduce (u ++ v)) b := by
  rw [reduce_uv]
  simp only [cB, List.count_append]
  omega

lemma burgers_ge_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {k L : ℕ} (hkL : k ≤ L) :
    -(dB X b (-(k : ℤ)) : ℝ) ≤ cB (window X (1 - L) 0) b := by
  have h := (dB_bounds hX b k).1
  have hs : window X (1 - L) 0 = reduce (Sheffield.segment X (1 - L) (-(k : ℤ)) ++
      Sheffield.segment X (1 - k) 0) := by
    unfold window
    rw [Sheffield.Proved.segment_append X (1 - L) (-(k : ℤ)) 0 (by omega) (by omega)]
    ring_nf
  have h2 := burgers_suffix_count (Sheffield.segment X (1 - L) (-(k : ℤ)))
    (Sheffield.segment X (1 - k) 0) b
  rw [← hs] at h2
  have h3 : (cB (window X (1 - k) 0) b : ℝ) ≤ cB (window X (1 - L) 0) b := by exact_mod_cast h2
  linarith

/-- `max(0, −min_{[−1,0]} γ_b)`. -/
def negSupN (b : Burger) (γ : PathT) : ℝ := ‖(negC b).comp (γ.comp rhoN)‖

lemma continuous_negSupN (b : Burger) : Continuous (negSupN b) := by
  unfold negSupN
  exact continuous_norm.comp ((ContinuousMap.continuous_postcomp (negC b)).comp
    (ContinuousMap.continuous_precomp rhoN))

lemma exists_neg_of_negSupN {b : Burger} {γ : PathT} {c : ℝ} (hc : 0 ≤ c) (h : c < negSupN b γ) :
    ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 ∧ c < -crd b (γ t) := by
  by_contra hcon
  push Not at hcon
  have : negSupN b γ ≤ c := by
    unfold negSupN
    refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, negC, ContinuousMap.coe_mk]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hc (hcon (rhoN t) (by rw [coe_rhoN]; exact min_le_right _ _))
  linarith

lemma negSupN_eq_zero {b : Burger} {γ : PathT} (h : negSupN b γ ≤ 0) :
    ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → 0 ≤ crd b (γ t) := by
  intro t ht
  by_contra hneg
  push Not at hneg
  have hb : -crd b (γ t) ≤ negSupN b γ := by
    unfold negSupN
    have := ((negC b).comp (γ.comp rhoN)).norm_coe_le_norm t
    simp only [ContinuousMap.comp_apply, negC, ContinuousMap.coe_mk, rhoN_of_nonpos t ht] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at this
    exact (le_max_right _ _).trans this
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The running minimum of each coordinate of `Z` on `[−1,0]` is a.s. negative. -/
lemma nu_negSupN_zero (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (hp : (p : ℝ) < 1 / 2) (MC : Imported.MinCDFCont) (b : Burger) :
    nuZ P' B p {γ | negSupN b γ ≤ 0} = 0 := by
  have hG0 : (nuZ P' B p (Kc b 0)).toReal = 0 := by
    have hc := (cont_G B hB hind p hp MC b).continuousAt (x := 0)
    have hlim : Tendsto (fun c : ℝ => (nuZ P' B p (Kc b c)).toReal) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc'
      exact (Kc_neg B hB p hc' b).symm
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hK : nuZ P' B p (Kc b 0) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 hG0 |>.resolve_right (measure_ne_top _ _)
  refine measure_mono_null (fun γ hγ => ?_) hK
  intro t ht
  have := negSupN_eq_zero hγ t ht
  linarith

/-! ### Many burgers in `X(−L,−1)` -/

theorem burgers_many (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ L : ℕ in atTop,
      1 - ε ≤ (mu p {X | ∀ b, θ * √(L : ℝ) ≤ cB (window X (-(L : ℤ)) (-1)) b}).toReal := by
  have hν := nuZ_prob (p := p) B hB
  set ν := nuZ P' B p
  have hsmall : ∀ b : Burger, Tendsto (fun k : ℕ => ν {γ | negSupN b γ < 3 / ((k : ℝ) + 1)})
      atTop (𝓝 0) := by
    intro b
    have hanti : Antitone fun k : ℕ => {γ : PathT | negSupN b γ < 3 / ((k : ℝ) + 1)} := by
      intro i j hij γ hγ
      simp only [Set.mem_ofPred_eq] at hγ ⊢
      refine lt_of_lt_of_le hγ ?_
      have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
    have hmeas : ∀ k : ℕ, NullMeasurableSet {γ : PathT | negSupN b γ < 3 / ((k : ℝ) + 1)} ν :=
      fun k => (isOpen_lt (continuous_negSupN b) continuous_const).measurableSet.nullMeasurableSet
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k : ℕ, {γ : PathT | negSupN b γ < 3 / ((k : ℝ) + 1)}) =
        {γ | negSupN b γ ≤ 0} := by
      ext γ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hk
        by_contra hpos
        push Not at hpos
        obtain ⟨k, hk'⟩ := exists_nat_gt (3 / negSupN b γ)
        have := hk k
        rw [lt_div_iff₀ (by positivity)] at this
        rw [div_lt_iff₀ hpos] at hk'
        nlinarith
      · intro h0 k
        exact lt_of_le_of_lt h0 (by positivity)
    rw [hI, nu_negSupN_zero B hB hind p hp MC b] at h
    exact h
  have hev := ((hsmall .H).eventually (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (ε / 8) by
    simp [hε]))).and ((hsmall .C).eventually (gt_mem_nhds (show (0 : ENNReal) <
      ENNReal.ofReal (ε / 8) by simp [hε])))
  obtain ⟨k0, hk0⟩ := hev.exists
  set θ : ℝ := 1 / ((k0 : ℝ) + 1)
  have hθ : 0 < θ := by positivity
  have h3θ : 3 / ((k0 : ℝ) + 1) = 3 * θ := by simp only [θ]; ring
  refine ⟨θ, hθ, ?_⟩
  have hcont : Continuous fun γ : PathT => (min (negSupN .H γ) (negSupN .C γ) - 2 * θ) / θ :=
    (((continuous_negSupN .H).min (continuous_negSupN .C)).sub continuous_const).div_const _
  set Φ := mkT _ hcont
  have hΦ01 : ∀ γ, 0 ≤ Φ γ ∧ Φ γ ≤ 1 := fun γ => ⟨mkT_nonneg _ hcont γ, mkT_le_one _ hcont γ⟩
  set G : Set PathT := {γ | 3 * θ ≤ negSupN .H γ ∧ 3 * θ ≤ negSupN .C γ}
  have hGm : MeasurableSet G := ((isClosed_le continuous_const (continuous_negSupN .H)).inter
    (isClosed_le continuous_const (continuous_negSupN .C))).measurableSet
  have hGc : ν Gᶜ ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
    have : Gᶜ ⊆ {γ | negSupN .H γ < 3 / ((k0 : ℝ) + 1)} ∪
        {γ | negSupN .C γ < 3 / ((k0 : ℝ) + 1)} := by
      intro γ hγ
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hγ
      rw [h3θ]
      rcases hγ with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact (measure_mono this).trans ((measure_union_le _ _).trans (add_le_add hk0.1.le hk0.2.le))
  have hGr : 1 - ε / 4 ≤ (ν G).toReal := by
    have h1 : (ν Gᶜ).toReal ≤ ε / 4 := by
      have := ENNReal.toReal_mono (by simp) hGc
      rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by positivity)] at this
      linarith
    rw [measure_compl hGm (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    linarith
  have hIΦ : 1 - ε / 4 ≤ ∫ γ, Φ γ ∂ν := by
    refine hGr.trans ?_
    rw [← measureReal_def, ← integral_indicator_one hGm]
    refine integral_mono ((integrable_const 1).indicator hGm) (Φ.integrable ν) fun γ => ?_
    by_cases hγ : γ ∈ G
    · rw [Set.indicator_of_mem hγ]
      simp only [Φ, mkT_apply]
      have : 1 ≤ (min (negSupN .H γ) (negSupN .C γ) - 2 * θ) / θ := by
        rw [le_div_iff₀ hθ]; have := le_min hγ.1 hγ.2; linarith
      simp [clamp01, this]
    · rw [Set.indicator_of_notMem hγ]; exact (hΦ01 γ).1
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  rw [integral_nuZ B hB] at hlim
  have hev1 := hlim.eventually (lt_mem_nhds (show 1 - ε / 2 < ∫ γ, Φ γ ∂ν by linarith))
  filter_upwards [hev1, eventually_ge_atTop 1] with L hL1 hL4
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL4
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  set T : Set Seq := {X | ∀ b, θ * √(L : ℝ) ≤ cB (window X (1 - L) 0) b}
  have hTm : MeasurableSet T :=
    (depOn_window (a := 1 - L) (b := 0) (fun r => ∀ b, θ * √(L : ℝ) ≤ cB r b)).measurableSet
  set Pos : Set Seq := {X | 0 < Φ (ZnPath L X 1)}
  have hPosm : MeasurableSet Pos :=
    measurableSet_lt measurable_const (Φ.continuous.measurable.comp (measurable_ZnPath L))
  have hPos : 1 - ε / 2 ≤ (mu p Pos).toReal := by
    refine hL1.le.trans ?_
    rw [← measureReal_def, ← integral_indicator_one hPosm]
    refine integral_mono (integrable_Zn Φ L) ((integrable_const 1).indicator hPosm) fun X => ?_
    · by_cases hX : X ∈ Pos
      · rw [Set.indicator_of_mem hX]; exact (hΦ01 _).2
      · rw [Set.indicator_of_notMem hX]
        simp only [Pos, Set.mem_ofPred_eq, not_lt] at hX
        exact hX
  have hsub : ∀ᵐ X ∂(mu p), X ∈ Pos → X ∈ T := by
    filter_upwards [ae_noflex p] with X hX hP b
    simp only [Pos, Set.mem_ofPred_eq, Φ, mkT_apply] at hP
    have hP' := pos_of_clamp01_pos hP
    rw [div_pos_iff_of_pos_right hθ] at hP'
    have hnb : 2 * θ < negSupN b (ZnPath L X 1) := by
      have := min_le_left (negSupN .H (ZnPath L X 1)) (negSupN .C (ZnPath L X 1))
      have := min_le_right (negSupN .H (ZnPath L X 1)) (negSupN .C (ZnPath L X 1))
      cases b <;> linarith
    obtain ⟨t, ht0, ht⟩ := exists_neg_of_negSupN (by positivity) hnb
    have hk : ∃ k : ℕ, k ≤ L ∧ (dB X b (-(k : ℤ)) : ℝ) < -(2 * θ) * √(L : ℝ) := by
      by_contra hcon
      push Not at hcon
      have hval : -(2 * θ) * √(L : ℝ) ≤ crd b (linInterp (Dint X) (L * t)) := by
        refine linInterp_crd_ge (k1 := -(L : ℤ)) (k2 := 0) (fun k hk1 hk2 => ?_) ?_ ?_
        · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = -(k' : ℤ) := ⟨(-k).toNat, by omega⟩
          rw [crd_Dint]; exact hcon k' (by omega)
        · push_cast; nlinarith [t.2.1]
        · push_cast; exact mul_nonpos_of_nonneg_of_nonpos hL0.le ht0
      have e := Zfull_apply hL4 X hX t
      rw [← Zfull_eq] at e
      rw [e, KR.crd_smul] at ht
      have : (√(L : ℝ))⁻¹ * (-(2 * θ) * √(L : ℝ)) = -(2 * θ) := by field_simp
      have := mul_le_mul_of_nonneg_left hval (inv_pos.2 hsL).le
      linarith
    obtain ⟨k, hkL, hdk⟩ := hk
    have h1 := burgers_ge_walk hX b hkL
    nlinarith [hθ.le, hsL.le]
  have hc : (mu p Tᶜ).toReal ≤ ε / 2 := by
    have hsub' : Tᶜ ⊆ Posᶜ ∪ {X | ¬ (X ∈ Pos → X ∈ T)} := by
      intro X hX
      by_cases h1 : X ∈ Pos
      · exact Or.inr fun h => hX (h h1)
      · exact Or.inl h1
    have hnull : mu p {X | ¬ (X ∈ Pos → X ∈ T)} = 0 := ae_iff.1 hsub
    have h3 := (measure_mono (μ := mu p) hsub').trans (measure_union_le (μ := mu p) _ _)
    rw [hnull, add_zero] at h3
    have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h3
    rw [measure_compl hPosm (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h4
    linarith
  rw [measure_compl hTm (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
  have e := measure_window_shift (p := p) (fun r => ∀ b, θ * √(L : ℝ) ≤ cB r b) (1 - L) 0 (-1)
  rw [show (1 - (L : ℤ)) + -1 = -(L : ℤ) by ring, show (0 : ℤ) + -1 = -1 by ring] at e
  rw [e]
  linarith

/-! ### `late_B` with many burgers -/

/-- Some `i ∈ [i₀, i₁]` has `X(−(i−1),−1)` order-free with `≥ c` burgers of each type and `X_{−i}`
a burger. -/
def LBe (i0 i1 : ℕ) (c : ℝ) : Set Seq :=
  {X | ∃ i : ℕ, i0 ≤ i ∧ i ≤ i1 ∧ 1 ≤ i ∧ (window X (-((i : ℤ) - 1)) (-1)).orders = [] ∧
    (X (-(i : ℤ))).isBurger = true ∧ ∀ b, c ≤ cB (window X (-((i : ℤ) - 1)) (-1)) b}

lemma depOn_LBe (i0 i1 : ℕ) (c : ℝ) : DepOn (Finset.Icc (-(i1 : ℤ)) (-1)) (LBe i0 i1 c) := by
  intro X X' h
  simp only [LBe, Set.mem_ofPred_eq]
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hw : window X (-((i : ℤ) - 1)) (-1) = window X' (-((i : ℤ) - 1)) (-1) :=
      window_congr fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    refine ⟨h1, h2, h3, hw ▸ h4, ?_, fun b => hw ▸ h6 b⟩
    rw [← h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]; exact h5
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hw : window X (-((i : ℤ) - 1)) (-1) = window X' (-((i : ℤ) - 1)) (-1) :=
      window_congr fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    refine ⟨h1, h2, h3, hw.symm ▸ h4, ?_, fun b => hw.symm ▸ h6 b⟩
    rw [h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]; exact h5

theorem lateB_burgers (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ ζ1 : ℝ, 0 < ζ1 ∧ ζ1 < ε ∧ ∃ δ1 : ℝ, 0 < δ1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (mu p (LBe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ)))).toReal := by
  obtain ⟨δ0, hδ0, hLF⟩ := late_B (p := p) Shi Shi2 Sup MU MC ML B hB hind hp0 hp (ε / 2)
    (by positivity)
  set δ' := min δ0 (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  set ζ1 := δ' * ε / 4
  have hζ1 : 0 < ζ1 := by positivity
  have hζε : ζ1 < ε := by simp only [ζ1]; nlinarith
  obtain ⟨θ, hθ, hOrd⟩ := burgers_many MC B hB hind p hp (ε := ε / 2) (by positivity)
  refine ⟨ζ1, hζ1, hζε, θ * √ζ1, by positivity, ?_⟩
  have hm : Tendsto (fun n : ℕ => ⌊ε * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  have hL : Tendsto (fun n : ℕ => ⌈ζ1 * n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hζ1)
  have hbig : ∀ᶠ n : ℕ in atTop, (δ' + 3) / ζ1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hm.eventually (hLF δ' hδ' (min_le_left _ _)), hL.eventually hOrd, hbig]
    with n hn1 hn2 hn3
  set m := ⌊ε * n⌋₊
  set L := ⌈ζ1 * n⌉₊
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < (δ' + 3) / ζ1 := by positivity
    linarith
  have hidx : L + 1 ≤ ⌊δ' * m⌋₊ := by
    have h1 : ε * n - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (L : ℝ) < ζ1 * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : δ' * (m : ℝ) - 1 < ⌊δ' * m⌋₊ := Nat.sub_one_lt_floor _
    have h4 : δ' * (ε * n - 1) ≤ δ' * m := mul_le_mul_of_nonneg_left h1.le hδ'.le
    have h5 : (δ' + 3) ≤ ζ1 * n := by rwa [div_le_iff₀ hζ1, mul_comm] at hn3
    have : (L : ℝ) + 1 < ⌊δ' * m⌋₊ := by
      have e : δ' * ε * n = 4 * (ζ1 * n) := by simp only [ζ1]; ring
      nlinarith
    exact_mod_cast this.le
  have hsub : EsetB m δ' ∩ {X | ∀ b, θ * √(L : ℝ) ≤ cB (window X (-(L : ℤ)) (-1)) b} ⊆
      LBe (L + 1) m (θ * √ζ1 * √(n : ℝ)) := by
    rintro X ⟨⟨i, hi1, hi2, hi3, hi4, hi5⟩, hO⟩
    refine ⟨i, hidx.trans hi1, hi2, hi3, hi4, hi5, fun b => ?_⟩
    have hLi : L + 1 ≤ i := hidx.trans hi1
    have hs : window X (-((i : ℤ) - 1)) (-1) = reduce (Sheffield.segment X (-((i : ℤ) - 1))
        (-(L : ℤ) - 1) ++ Sheffield.segment X (-(L : ℤ)) (-1)) := by
      unfold window
      rw [Sheffield.Proved.segment_append X (-((i : ℤ) - 1)) (-(L : ℤ) - 1) (-1) (by omega)
        (by omega)]
      ring_nf
    have h1 := burgers_suffix_count (Sheffield.segment X (-((i : ℤ) - 1)) (-(L : ℤ) - 1))
      (Sheffield.segment X (-(L : ℤ)) (-1)) b
    rw [← hs] at h1
    have h2 : (cB (window X (-(L : ℤ)) (-1)) b : ℝ) ≤ cB (window X (-((i : ℤ) - 1)) (-1)) b := by
      exact_mod_cast h1
    have h3 : θ * √ζ1 * √(n : ℝ) ≤ θ * √(L : ℝ) := by
      rw [mul_assoc, ← Real.sqrt_mul hζ1.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.le_ceil _)) hθ.le
    linarith [hO b]
  have hEm : MeasurableSet (EsetB m δ') := by
    have hdep : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (EsetB m δ') := fun X X' h => by
      simp only [EsetB, Set.mem_ofPred_eq]
      refine exists_congr fun i => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => (h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)).symm)]
        · rwa [← h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega))]
        · rwa [h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]
    exact hdep.measurableSet
  have hOm : MeasurableSet {X : Seq | ∀ b, θ * √(L : ℝ) ≤ cB (window X (-(L : ℤ)) (-1)) b} :=
    (depOn_window (a := -(L : ℤ)) (b := -1) (fun r => ∀ b, θ * √(L : ℝ) ≤ cB r b)).measurableSet
  have hinter := measureReal_union_add_inter (μ := mu p) (s := EsetB m δ') hOm
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hunion : (mu p).real (EsetB m δ' ∪
      {X : Seq | ∀ b, θ * √(L : ℝ) ≤ cB (window X (-(L : ℤ)) (-1)) b}) ≤ 1 :=
    measureReal_le_one
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := mu p) hsub)
  simp only [measureReal_def] at hinter hunion
  linarith

end AO
end GMS
