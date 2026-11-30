import GMSConeTimes.CLMarkov

/-!
# §6.2: Proposition `prop-late-F` with many orders (observation 1 in the proof of `prop-F-conv`)

* `orders_many`: for every `ε > 0` there is `θ > 0` with `P(X(1,L)` has `≥ θ√L` orders of each
  type`) ≥ 1 − ε` for large `L` (the paper cites [Sheffield, Theorem 2.5]). Proof: the number of
  `b`-orders plus `F`'s of `X(1,L)` is at least `max_{k≤L} (−d_b(k))`; the running minimum of each
  coordinate of `Z` on `[0,1]` is a.s. negative (`MinCDFCont` for the time-reversed motion), the
  transfer `burger_limit`, and few `F`'s (`prop-few-F`).
* `lateF_orders`: for `ε ∈ (0,1)` there are `ζ₁ ∈ (0,ε)` and `δ₁ > 0` such that for large `n`, with
  probability `≥ 1 − ε` some `i ∈ [⌈ζ₁n⌉+1, ⌊εn⌋]` has `X_i = F`, `X(1,i−1)` burger-free and
  `≥ δ₁√n` orders of each type in `X(1,i−1)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Deterministic part -/

lemma count_le_of_prefix {l l' : List Demand} (h : l <+: l') (d : Demand) :
    l.count d ≤ l'.count d := h.sublist.count_le d

lemma orders_ge_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {k L : ℕ} (hkL : k ≤ L) :
    -(dB X b k : ℝ) ≤ cO (window X 1 L) b + cF (window X 1 L) := by
  have h := cO_add_cF_ge hX b 1 k
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + k - 1 = k by ring, dB_zero] at h
  have hp := window_orders_prefix X k (L - k)
  rw [show ((k : ℤ) + ((L - k : ℕ) : ℤ)) = (L : ℤ) by push_cast [Nat.cast_sub hkL]; ring] at hp
  have h1 := count_le_of_prefix hp (.ord b)
  have h2 := count_le_of_prefix hp .flex
  have : (cO (window X 1 k) b : ℝ) + cF (window X 1 k) ≤ cO (window X 1 L) b + cF (window X 1 L) := by
    have : cO (window X 1 k) b + cF (window X 1 k) ≤ cO (window X 1 L) b + cF (window X 1 L) := by
      simp only [cO, cF]; omega
    exact_mod_cast this
  push_cast at h
  linarith

/-- `‖(negC b) ∘ γ ∘ ρ⁺‖ = max(0, −min_{[0,1]} γ_b)`. -/
def negSup (b : Burger) (γ : PathT) : ℝ := ‖(negC b).comp (γ.comp rhoP)‖

lemma continuous_negSup (b : Burger) : Continuous (negSup b) := by
  unfold negSup
  exact continuous_norm.comp ((ContinuousMap.continuous_postcomp (negC b)).comp
    (ContinuousMap.continuous_precomp rhoP))

lemma exists_neg_of_negSup {b : Burger} {γ : PathT} {c : ℝ} (hc : 0 ≤ c) (h : c < negSup b γ) :
    ∃ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) ∧ c < -crd b (γ t) := by
  by_contra hcon
  push Not at hcon
  have : negSup b γ ≤ c := by
    unfold negSup
    refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, negC, ContinuousMap.coe_mk]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hc (hcon (rhoP t) (le_max_right _ _))
  linarith

lemma negSup_eq_zero {b : Burger} {γ : PathT} (h : negSup b γ ≤ 0) :
    ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) → 0 ≤ crd b (γ t) := by
  intro t ht
  by_contra hneg
  push Not at hneg
  have hb : -crd b (γ t) ≤ negSup b γ := by
    unfold negSup
    have := ((negC b).comp (γ.comp rhoP)).norm_coe_le_norm t
    simp only [ContinuousMap.comp_apply, negC, ContinuousMap.coe_mk, rhoP_of_nonneg t ht] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at this
    exact (le_max_right _ _).trans this
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma Bs_Bs (B : Fin 4 → ℝ≥0 → Ω' → ℝ) : Bs (Bs B) = B := by
  funext i
  simp only [Bs]
  congr 1
  fin_cases i <;> rfl

/-- The running minimum of each coordinate of `Z` on `[0,1]` is a.s. negative. -/
lemma nu_negSup_zero (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (hp : (p : ℝ) < 1 / 2) (MC : Imported.MinCDFCont) (b : Burger) :
    nuZ P' B p {γ | negSup b γ ≤ 0} = 0 := by
  have hBs := hB_s hB
  have hinds := hind_s hind
  -- `G(0) = 0` for the reversed motion
  have hG0 : (nuZ P' (Bs B) p (Kc b 0)).toReal = 0 := by
    have hc := (cont_G (Bs B) hBs hinds p hp MC b).continuousAt (x := 0)
    have hlim : Tendsto (fun c : ℝ => (nuZ P' (Bs B) p (Kc b c)).toReal) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc'
      exact (Kc_neg (Bs B) hBs p hc' b).symm
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hm : MeasurableSet {γ : PathT | negSup b γ ≤ 0} :=
    (isClosed_le (continuous_negSup b) continuous_const).measurableSet
  rw [nuZ_apply B hB hm]
  have hK : P' (Zlimit (Bs B) p 1 ⁻¹' Kc b 0) = 0 := by
    rw [nuZ_apply (Bs B) hBs (isClosed_Kc b 0).measurableSet] at hG0
    exact (ENNReal.toReal_eq_zero_iff _).1 hG0 |>.resolve_right (measure_ne_top _ _)
  refine measure_mono_null_ae ?_ hK
  have hneg := Zlimit_neg (Bs B) hBs p
  rw [Bs_Bs] at hneg
  filter_upwards [hneg] with ω hω hmem
  intro t ht
  have hpos := negSup_eq_zero hmem ⟨-(t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
    (by simp only; linarith)
  have h2 := hω ⟨-(t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩ (by simp only; linarith)
  have ht' : (⟨-(-(t : ℝ)), by constructor <;> linarith [t.2.1, t.2.2]⟩ : Set.Icc (-1 : ℝ) 1) = t :=
    Subtype.ext (by simp)
  rw [ht'] at h2
  show 0 ≤ 0 + crd b (Zlimit (Bs B) p 1 ω t)
  rw [h2]
  simpa using hpos

/-! ### Many orders in `X(1,L)` -/

theorem orders_many (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ L : ℕ in atTop,
      1 - ε ≤ (mu p {X | ∀ b, θ * √(L : ℝ) ≤ cO (window X 1 L) b}).toReal := by
  have hν := nuZ_prob (p := p) B hB
  set ν := nuZ P' B p
  -- small values of `negSup`
  have hsmall : ∀ b : Burger, Tendsto (fun k : ℕ => ν {γ | negSup b γ < 3 / ((k : ℝ) + 1)})
      atTop (𝓝 0) := by
    intro b
    have hanti : Antitone fun k : ℕ => {γ : PathT | negSup b γ < 3 / ((k : ℝ) + 1)} := by
      intro i j hij γ hγ
      simp only [Set.mem_ofPred_eq] at hγ ⊢
      refine lt_of_lt_of_le hγ ?_
      have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
    have hmeas : ∀ k : ℕ, NullMeasurableSet {γ : PathT | negSup b γ < 3 / ((k : ℝ) + 1)} ν :=
      fun k => (isOpen_lt (continuous_negSup b) continuous_const).measurableSet.nullMeasurableSet
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k : ℕ, {γ : PathT | negSup b γ < 3 / ((k : ℝ) + 1)}) = {γ | negSup b γ ≤ 0} := by
      ext γ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hk
        by_contra hpos
        push Not at hpos
        obtain ⟨k, hk'⟩ := exists_nat_gt (3 / negSup b γ)
        have := hk k
        rw [lt_div_iff₀ (by positivity)] at this
        rw [div_lt_iff₀ hpos] at hk'
        nlinarith
      · intro h0 k
        exact lt_of_le_of_lt h0 (by positivity)
    rw [hI, nu_negSup_zero B hB hind p hp MC b] at h
    exact h
  have hev := ((hsmall .H).eventually (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (ε / 8) by
    simp [hε]))).and ((hsmall .C).eventually (gt_mem_nhds (show (0 : ENNReal) <
      ENNReal.ofReal (ε / 8) by simp [hε])))
  obtain ⟨k0, hk0⟩ := hev.exists
  set θ : ℝ := 1 / ((k0 : ℝ) + 1)
  have hθ : 0 < θ := by positivity
  have h3θ : 3 / ((k0 : ℝ) + 1) = 3 * θ := by simp only [θ]; ring
  refine ⟨θ, hθ, ?_⟩
  -- the test function
  have hcont : Continuous fun γ : PathT => (min (negSup .H γ) (negSup .C γ) - 2 * θ) / θ :=
    (((continuous_negSup .H).min (continuous_negSup .C)).sub continuous_const).div_const _
  set Φ := mkT _ hcont
  have hΦ01 : ∀ γ, 0 ≤ Φ γ ∧ Φ γ ≤ 1 := fun γ => ⟨mkT_nonneg _ hcont γ, mkT_le_one _ hcont γ⟩
  set G : Set PathT := {γ | 3 * θ ≤ negSup .H γ ∧ 3 * θ ≤ negSup .C γ}
  have hGm : MeasurableSet G := ((isClosed_le continuous_const (continuous_negSup .H)).inter
    (isClosed_le continuous_const (continuous_negSup .C))).measurableSet
  have hGc : ν Gᶜ ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
    have : Gᶜ ⊆ {γ | negSup .H γ < 3 / ((k0 : ℝ) + 1)} ∪ {γ | negSup .C γ < 3 / ((k0 : ℝ) + 1)} := by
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
      have : 1 ≤ (min (negSup .H γ) (negSup .C γ) - 2 * θ) / θ := by
        rw [le_div_iff₀ hθ]; have := le_min hγ.1 hγ.2; linarith
      simp [clamp01, this]
    · rw [Set.indicator_of_notMem hγ]; exact (hΦ01 γ).1
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  rw [integral_nuZ B hB] at hlim
  have hev1 := hlim.eventually (lt_mem_nhds (show 1 - ε / 2 < ∫ γ, Φ γ ∂ν by linarith))
  -- few `F`'s
  set νF := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hνF : νF < 1 / 2 := by simp only [νF]; linarith
  have hνμ : coneMu' p < νF := by simp only [νF]; linarith
  obtain ⟨Cf, hCf⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp νF hνμ 1
  have hpw := pow_add_one_le hνF (a := θ) hθ
  have hCf' : Tendsto (fun L : ℕ => |Cf| * (L : ℝ) ^ (-((1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp tendsto_natCast_atTop_atTop).const_mul
      (|Cf|)
    simpa using this
  have hev2 := hCf'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  filter_upwards [hev1, hev2, hpw, eventually_ge_atTop 1] with L hL1 hL2 hL3 hL4
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL4
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  set T : Set Seq := {X | ∀ b, θ * √(L : ℝ) ≤ cO (window X 1 L) b}
  have hTm : MeasurableSet T :=
    (depOn_window (a := 1) (b := L) (fun r => ∀ b, θ * √(L : ℝ) ≤ cO r b)).measurableSet
  set Fb : Set Seq := {X | (L : ℝ) ^ νF ≤ (window X 1 L).orders.count .flex}
  have hFb : (mu p Fb).toReal ≤ ε / 4 := by
    have h1 : mu p Fb ≤ ENNReal.ofReal (Cf * (L : ℝ) ^ (-((1 : ℕ) : ℝ))) :=
      (measure_mono (show Fb ⊆ {X | ∃ i ≥ L, (i : ℝ) ^ νF ≤ (window X 1 i).orders.count .flex}
        from fun X hX => ⟨L, le_rfl, hX⟩)).trans (hCf L hL4)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    refine h2.trans (max_le ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_right (le_abs_self Cf) (by positivity)).trans hL2.le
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
  -- inclusion
  have hsub : ∀ᵐ X ∂(mu p), X ∈ Pos → X ∉ Fb → X ∈ T := by
    filter_upwards [ae_noflex p] with X hX hP hF b
    simp only [Pos, Set.mem_ofPred_eq, Φ, mkT_apply] at hP
    have hP' := pos_of_clamp01_pos hP
    rw [div_pos_iff_of_pos_right hθ] at hP'
    have hnb : 2 * θ < negSup b (ZnPath L X 1) := by
      have := min_le_left (negSup .H (ZnPath L X 1)) (negSup .C (ZnPath L X 1))
      have := min_le_right (negSup .H (ZnPath L X 1)) (negSup .C (ZnPath L X 1))
      cases b <;> linarith
    obtain ⟨t, ht0, ht⟩ := exists_neg_of_negSup (by positivity) hnb
    -- a grid point below `−2θ√L`
    have hk : ∃ k : ℕ, k ≤ L ∧ (dB X b k : ℝ) < -(2 * θ) * √(L : ℝ) := by
      by_contra hcon
      push Not at hcon
      have hval : -(2 * θ) * √(L : ℝ) ≤ crd b (linInterp (Dint X) (L * t)) := by
        refine linInterp_crd_ge (k1 := 0) (k2 := L) (fun k hk1 hk2 => ?_) ?_ ?_
        · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
          rw [crd_Dint]; exact hcon k' (by exact_mod_cast hk2)
        · push_cast; exact mul_nonneg hL0.le ht0
        · push_cast; nlinarith [t.2.2]
      have e := Zfull_apply hL4 X hX t
      rw [← Zfull_eq] at e
      rw [e, crd_smul] at ht
      have : (√(L : ℝ))⁻¹ * (-(2 * θ) * √(L : ℝ)) = -(2 * θ) := by field_simp
      have := mul_le_mul_of_nonneg_left hval (inv_pos.2 hsL).le
      linarith
    obtain ⟨k, hkL, hdk⟩ := hk
    have h1 := orders_ge_walk hX b hkL
    simp only [Fb, Set.mem_ofPred_eq, not_le] at hF
    have h2 : (cF (window X 1 L) : ℝ) ≤ θ * √(L : ℝ) := by
      have : (cF (window X 1 L) : ℝ) < (L : ℝ) ^ νF := hF
      linarith
    linarith
  have hc : (mu p Tᶜ).toReal ≤ ε := by
    have hsub' : Tᶜ ⊆ Posᶜ ∪ Fb ∪ {X | ¬ (X ∈ Pos → X ∉ Fb → X ∈ T)} := by
      intro X hX
      by_cases h1 : X ∈ Pos
      · by_cases h2 : X ∈ Fb
        · exact Or.inl (Or.inr h2)
        · exact Or.inr fun h => hX (h h1 h2)
      · exact Or.inl (Or.inl h1)
    have hnull : mu p {X | ¬ (X ∈ Pos → X ∉ Fb → X ∈ T)} = 0 := ae_iff.1 hsub
    have h3 := (measure_mono (μ := mu p) hsub').trans ((measure_union_le (μ := mu p) _ _).trans
      (add_le_add (measure_union_le (μ := mu p) _ _) le_rfl))
    rw [hnull, add_zero] at h3
    have h4 := ENNReal.toReal_mono (by simp [measure_ne_top]) h3
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h4
    have hPc : (mu p Posᶜ).toReal ≤ ε / 2 := by
      rw [measure_compl hPosm (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    linarith
  rw [measure_compl hTm (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
  linarith

/-! ### `prop-late-F` with many orders -/

/-- Some `i ∈ [i₀, i₁]` has `X_i = F`, `X(1,i−1)` burger-free with `≥ c` orders of each type. -/
def LFe (i0 i1 : ℕ) (c : ℝ) : Set Seq :=
  {X | ∃ i : ℕ, i0 ≤ i ∧ i ≤ i1 ∧ 1 ≤ i ∧ (window X 1 ((i : ℤ) - 1)).burgers = [] ∧
    X i = .flex ∧ ∀ b, c ≤ cO (window X 1 ((i : ℤ) - 1)) b}

lemma depOn_LFe (i0 i1 : ℕ) (c : ℝ) : DepOn (Finset.Icc 1 (i1 : ℤ)) (LFe i0 i1 c) := by
  intro X X' h
  simp only [LFe, Set.mem_ofPred_eq]
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hw : window X 1 ((i : ℤ) - 1) = window X' 1 ((i : ℤ) - 1) :=
      window_congr fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    refine ⟨h1, h2, h3, hw ▸ h4, ?_, fun b => hw ▸ h6 b⟩
    rw [← h i (by simp only [Finset.mem_Icc]; omega)]; exact h5
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hw : window X 1 ((i : ℤ) - 1) = window X' 1 ((i : ℤ) - 1) :=
      window_congr fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    refine ⟨h1, h2, h3, hw.symm ▸ h4, ?_, fun b => hw.symm ▸ h6 b⟩
    rw [h i (by simp only [Finset.mem_Icc]; omega)]; exact h5

theorem lateF_orders (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ ζ1 : ℝ, 0 < ζ1 ∧ ζ1 < ε ∧ ∃ δ1 : ℝ, 0 < δ1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (mu p (LFe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ)))).toReal := by
  obtain ⟨δ0, hδ0, hLF⟩ := late_F p Shi Shi2 Sup NotMin MU MC ML B hB hind hp0 hp (ε / 2)
    (by positivity)
  set δ' := min δ0 (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  set ζ1 := δ' * ε / 4
  have hζ1 : 0 < ζ1 := by positivity
  have hζε : ζ1 < ε := by simp only [ζ1]; nlinarith
  obtain ⟨θ, hθ, hOrd⟩ := orders_many Shi Shi2 MC B hB hind p hp0 hp (ε := ε / 2) (by positivity)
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
  -- `⌊δ' m⌋ ≥ L + 1`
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
  -- the two events
  have hsub : Eset m δ' ∩ {X | ∀ b, θ * √(L : ℝ) ≤ cO (window X 1 L) b} ⊆
      LFe (L + 1) m (θ * √ζ1 * √(n : ℝ)) := by
    rintro X ⟨⟨i, hi1, hi2, hi3, hi4, hi5⟩, hO⟩
    refine ⟨i, hidx.trans hi1, hi2, hi3, hi4, hi5, fun b => ?_⟩
    have hp' := window_orders_prefix X L (i - 1 - L)
    rw [show ((L : ℤ) + ((i - 1 - L : ℕ) : ℤ)) = (i : ℤ) - 1 by
      have : L + 1 ≤ i := hidx.trans hi1
      push_cast [Nat.cast_sub (by omega : L ≤ i - 1), Nat.cast_sub (by omega : 1 ≤ i)]; ring] at hp'
    have h1 := count_le_of_prefix hp' (.ord b)
    have h2 : (cO (window X 1 L) b : ℝ) ≤ cO (window X 1 ((i : ℤ) - 1)) b := by
      exact_mod_cast h1
    have h3 : θ * √ζ1 * √(n : ℝ) ≤ θ * √(L : ℝ) := by
      rw [mul_assoc, ← Real.sqrt_mul hζ1.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.le_ceil _)) hθ.le
    linarith [hO b]
  have hEm : MeasurableSet (Eset m δ') := by
    have hdep : DepOn (Finset.Icc 1 (m : ℤ)) (Eset m δ') := fun X X' h => by
      simp only [Eset, Set.mem_ofPred_eq]
      refine exists_congr fun i => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => (h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)).symm)]
        · rwa [← h i (by simp only [Finset.mem_Icc]; omega)]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega))]
        · rwa [h i (by simp only [Finset.mem_Icc]; omega)]
    exact hdep.measurableSet
  have hOm : MeasurableSet {X : Seq | ∀ b, θ * √(L : ℝ) ≤ cO (window X 1 L) b} :=
    (depOn_window (a := 1) (b := L) (fun r => ∀ b, θ * √(L : ℝ) ≤ cO r b)).measurableSet
  have hinter := measureReal_union_add_inter (μ := mu p) (s := Eset m δ') hOm
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hunion : (mu p).real (Eset m δ' ∪ {X : Seq | ∀ b, θ * √(L : ℝ) ≤ cO (window X 1 L) b}) ≤ 1 :=
    measureReal_le_one
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := mu p) hsub)
  simp only [measureReal_def] at hinter hunion
  linarith

end PS
end GMS
