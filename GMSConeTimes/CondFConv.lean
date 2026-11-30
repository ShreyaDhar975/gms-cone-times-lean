import GMSConeTimes.CondPaths
import GMSConeTimes.CondTransfer
import GMSConeTimes.FConvCoreK

/-!
# Corollary `prop-cone-limit-no-burger`, item (3): `prop-F-conv` for the conditioned words

`F_conv_cond`: in a conditioned coupling (`CondCoupling`), for `a < 0` and `r > 0`,
`τ̂ₙ^{a,r} → τ̂^{a,r}` in probability, where `τ̂ₙ = tauValN` (the minimum of `0` and `ιₙ/n`) and
`τ̂ = tauZ (extUp Ẑ) a r` (the minimum of `0` and the first cone time `t ≥ a` of `Ẑ` with
`t − v(t) ≥ r`; `0` if there is none in `[a, 0]`).

Proof. Fix the truncation level `ζ' ≤ ε'/4`. On `{τ̂ ≤ −ζ'}` the argument of `F_conv` applies
(`fconv_core_k` with the window `[a − r − ζ'/4, −ζ'/4]`), and the only probabilistic step about the
word, the strong Markov estimate at the stopping index `ι̃ₙ ≤ −ζ' n`, concerns an event of
`X_{≤ −ζ'n/2}`; by `cond_transfer` its conditional probability is `≤ q + P(·)/ρ`. On
`{τ̂ > −ζ'}` only the lower bound is needed (`fconv_lower`), and `|τ̂ₙ − τ̂| ≤ ζ' + ε'/2`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma cond_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s t : Set α} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    (h : (μ (t ∩ s)).toReal ≤ c * (μ s).toReal) : μ[t | s] ≤ ENNReal.ofReal c := by
  rw [cond_apply hs]
  by_cases h0 : μ s = 0
  · rw [measure_mono_null Set.inter_subset_left h0, mul_zero]; exact zero_le'
  have h1 : μ (s ∩ t) ≤ ENNReal.ofReal c * μ s := by
    rw [Set.inter_comm, ← ENNReal.ofReal_toReal (measure_ne_top μ (t ∩ s)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ s), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal h
  calc (μ s)⁻¹ * μ (s ∩ t) ≤ (μ s)⁻¹ * (ENNReal.ofReal c * μ s) := by gcongr
    _ = ENNReal.ofReal c := by
      rw [mul_comm (ENNReal.ofReal c), ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _),
        one_mul]

set_option maxHeartbeats 8000000 in
/-- **Lemma `prop-F-conv` for the conditioned words** (conditional on the imported results). -/
theorem F_conv_cond (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (C : CondCoupling p) {a r : ℝ} (ha : a < 0)
    (hr : 0 < r) {ε' : ℝ} (hε' : 0 < ε') :
    Tendsto (fun n => C.P {ω | ε' < |tauValN n (C.Xs n ω) a r - tauZ (extUp (C.Zh ω)) a r|})
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηtop : η = ⊤
  · exact Eventually.of_forall fun n => by rw [hηtop]; exact le_top
  set η' := η.toReal
  have hη' : 0 < η' := ENNReal.toReal_pos hη.ne' hηtop
  have hηη : ENNReal.ofReal η' = η := ENNReal.ofReal_toReal hηtop
  -- the truncation level
  set ζ' := min (ε' / 4) (min (1 / 4) (-a))
  have hζ' : 0 < ζ' := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have hζ'ε : ζ' ≤ ε' / 4 := min_le_left _ _
  have hζ'4 : ζ' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  -- the transfer
  set q := min (η' / 4) (1 / 2)
  have hq0 : 0 < q := lt_min (by positivity) (by norm_num)
  have hqη : q ≤ η' / 4 := min_le_left _ _
  have hq1 : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ, hρ, nT, hTr⟩ := cond_transfer Shi Shi2 Sup NotMin MU MC C.B C.hB C.hind p hp0 hp
    (ζ := ζ' / 2) (by positivity) (by linarith) hq0 hq1
  -- accuracies
  set ε := min (η' / 8) (min (ε' / 8) (ζ' / 16))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεη : ε ≤ η' / 8 := min_le_left _ _
  have hεε' : ε ≤ ε' / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεζ : ε ≤ ζ' / 16 := (min_le_right _ _).trans (min_le_right _ _)
  set εL := min ε (ε * ρ)
  have hεL : 0 < εL := lt_min hε (by positivity)
  have hεLε : εL ≤ ε := min_le_left _ _
  have hεLρ : εL ≤ ε * ρ := min_le_right _ _
  have hεL1 : εL < 1 := by linarith
  -- a.s. facts
  set T : ℝ := |a| + r + 1
  have hT0 : 0 ≤ T := by positivity
  have hT : -T ≤ T := negT_le hT0
  have hA1 := C.ZhT_eq hT0
  have hA2 := C.ae_continuous_Zh
  -- the late-`F` estimate
  obtain ⟨ζ1, hζ1, hζ1ε, δ1, hδ1, hLFev⟩ := lateF_orders Shi Shi2 Sup NotMin MU MC ML C.B C.hB
    C.hind p hp0 hp hεL hεL1
  -- the window
  set b : ℝ := -ζ' / 2
  set κ : ℝ := ζ' / 4
  have hκ : 0 < κ := by positivity
  set c0 := a - r - κ
  set d0 := b + κ
  have hdom : ∀ t, c0 ≤ t → t ≤ d0 → t ∈ Icc (-T) T ∧ t ≤ 0 := fun t h1 h2 => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := neg_abs_le a; simp only [c0, κ, T] at h1 ⊢; linarith
    · simp only [d0, b, κ] at h2; linarith
    · simp only [d0, b, κ] at h2; linarith
  set Zx : C.Ω → ℝ → ℝ × ℝ := fun ω => extUp (C.Zh ω)
  have hext : ∀ ω, (∀ t : Icc (-T) T, C.ZhT hT0 ω t = C.Zh ω t) → ∀ t, c0 ≤ t → t ≤ d0 →
      ext hT (C.ZhT hT0 ω) t = Zx ω t := fun ω hω t h1 h2 => by
    obtain ⟨hm, h0⟩ := hdom t h1 h2
    simp only [ext, Set.projIcc_of_mem _ hm, Zx, extUp_of_nonpos _ h0]
    exact hω ⟨t, hm⟩
  have hMfeq : ∀ ω, (∀ t : Icc (-T) T, C.ZhT hT0 ω t = C.Zh ω t) → ∀ (c : Burger) (t : ℝ),
      a ≤ t → t ≤ b → Mf c r (ext hT (C.ZhT hT0 ω)) t = Mf c r (Zx ω) t :=
    fun ω hω c t h1 h2 => Mf_congr hr.le fun s hs =>
      hext ω hω s (by simp only [c0]; linarith [hs.1]) (by simp only [d0]; linarith [hs.2])
  -- choice of `δ₂`
  set F2 : ℕ → Set C.Ω := fun k => {ω | ZbarProp a b r (1 / ((k : ℝ) + 1)) ζ1 (Zx ω)}
  have hF2m : ∀ k, NullMeasurableSet (F2 k) C.P := fun k => by
    refine ((C.aemeasurable_ZhT hT0).nullMeasurable
      (isClosed_EZb hT a b r (1 / ((k : ℝ) + 1)) ζ1).measurableSet).congr ?_
    filter_upwards [hA1] with ω hω1
    show _ ↔ _
    simp only [Set.mem_preimage, EZb, Set.mem_ofPred_eq, F2, ZbarProp]
    refine forall₂_congr fun t ht => ?_
    simp only [hMfeq ω hω1 _ t ht.1 ht.2]
    refine imp_congr_right fun _ => exists_congr fun s => and_congr_right fun hs => ?_
    simp only [hMfeq ω hω1 _ s hs.1 hs.2]
  have hF2mono : Monotone F2 := by
    intro k k' hkk' ω hω t ht hlt
    refine hω t ht fun c => lt_of_lt_of_le (hlt c) ?_
    have : ((k : ℝ) + 1) ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkk'
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have hF2full : ∀ᵐ ω ∂C.P, ∃ k, ω ∈ F2 k := by
    filter_upwards [hA2] with ω hω
    exact zbar_exists (continuous_extUp hω) a b r hζ1
  obtain ⟨k2, hk2⟩ := exists_good_param hF2mono hF2m hF2full hε
  set δ2 : ℝ := 1 / ((k2 : ℝ) + 1)
  have hδ2 : 0 < δ2 := by positivity
  set δ : ℝ := min δ1 δ2 / 4
  have hδ : 0 < δ := by positivity
  have hδδ1 : δ ≤ δ1 := by have := min_le_left δ1 δ2; simp only [δ]; linarith
  have hδδ2 : 3 / 2 * δ < δ2 := by have := min_le_right δ1 δ2; simp only [δ]; linarith
  -- choice of `ζ₂`
  set F3 : ℕ → Set C.Ω := fun k => {ω | ∀ t ∈ Icc c0 d0, ∀ s ∈ Icc c0 d0,
    |t - s| ≤ 1 / ((k : ℝ) + 1) → ‖Zx ω t - Zx ω s‖ ≤ δ / 4}
  have hF3m : ∀ k, NullMeasurableSet (F3 k) C.P := fun k => by
    refine ((C.aemeasurable_ZhT hT0).nullMeasurable
      (isClosed_Eeq hT c0 d0 (δ / 4) (1 / ((k : ℝ) + 1))).measurableSet).congr ?_
    filter_upwards [hA1] with ω hω1
    show _ ↔ _
    simp only [Set.mem_preimage, Eeq, Set.mem_ofPred_eq, F3]
    refine forall₂_congr fun t ht => forall₂_congr fun s hs => ?_
    rw [hext ω hω1 t ht.1 ht.2, hext ω hω1 s hs.1 hs.2]
  have hF3mono : Monotone F3 := by
    intro k k' hkk' ω hω t ht s hs hts
    refine hω t ht s hs (hts.trans ?_)
    have : ((k : ℝ) + 1) ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkk'
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have hF3full : ∀ᵐ ω ∂C.P, ∃ k, ω ∈ F3 k := by
    filter_upwards [hA2] with ω hω
    obtain ⟨w, hw, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := c0) (b := d0)).uniformContinuousOn_of_continuous
        (continuous_extUp hω).continuousOn) (δ / 4) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hw
    refine ⟨k, fun t ht s hs hts => ?_⟩
    have := hu t ht s hs (by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  obtain ⟨k3, hk3⟩ := exists_good_param hF3mono hF3m hF3full hε
  set ζ2 : ℝ := 1 / ((k3 : ℝ) + 1)
  have hζ2 : 0 < ζ2 := by positivity
  -- choice of `N`
  set F4 : ℕ → Set C.Ω := fun N => {ω | ∀ n ≥ N,
    dist (RcT hT0 (ZnPath n (C.Xs n ω) T)) (RcT hT0 (C.ZhT hT0 ω)) ≤ δ / 4}
  have hF4m : ∀ N, NullMeasurableSet (F4 N) C.P := fun N => by
    have : F4 N = ⋂ n ∈ Set.Ici N,
        {ω | dist (RcT hT0 (ZnPath n (C.Xs n ω) T)) (RcT hT0 (C.ZhT hT0 ω)) ≤ δ / 4} := by
      ext ω; simp [F4]
    rw [this]
    refine NullMeasurableSet.biInter (Set.to_countable _) fun n _ => ?_
    have hR : Continuous (RcT hT0) := ContinuousMap.continuous_precomp _
    have hm : AEMeasurable (fun ω => dist (RcT hT0 (ZnPath n (C.Xs n ω) T))
        (RcT hT0 (C.ZhT hT0 ω))) C.P :=
      continuous_dist.measurable.comp_aemeasurable
        ((hR.measurable.comp ((measurable_ZnPath_T n T).comp (C.hXm n))).aemeasurable.prodMk
          (hR.measurable.comp_aemeasurable (C.aemeasurable_ZhT hT0)))
    exact hm.nullMeasurable measurableSet_Iic
  have hF4mono : Monotone F4 := fun N N' hNN' ω hω n hn => hω n (hNN'.trans hn)
  have hF4full : ∀ᵐ ω ∂C.P, ∃ N, ω ∈ F4 N := by
    filter_upwards [C.hconv, hA1] with ω hω hω1
    have hU := hω T
    rw [Metric.tendstoUniformlyOn_iff] at hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hU (δ / 4) (by positivity))
    refine ⟨N, fun n hn => (ContinuousMap.dist_le (by positivity)).2 fun t => ?_⟩
    simp only [RcT, ContinuousMap.comp_apply, negClamp, ContinuousMap.coe_mk]
    rw [Zfull_eq, hω1, dist_comm]
    exact (hN n hn _ ⟨le_min t.2.1 (by linarith), min_le_right _ _⟩).le
  obtain ⟨N, hN⟩ := exists_good_param hF4mono hF4m hF4full hε
  -- the word events
  set Wd : Set Seq := {X | (∀ k, Y X k ≠ .flex) ∧
    ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i}
  have hWd : mu p Wdᶜ = 0 := by
    have := (ae_noflex p).and (ae_flex_match p)
    rw [ae_iff] at this
    convert this using 2
  have hWdn : ∀ n, C.P (C.Xs n ⁻¹' Wdᶜ) = 0 := fun n => by
    refine measure_mono_null (Set.preimage_mono (subset_toMeasurable (mu p) Wdᶜ)) ?_
    rw [← Measure.map_apply (C.hXm n) (measurableSet_toMeasurable _ _), C.hlaw n]
    exact cond_absolutelyContinuous (by rw [measure_toMeasurable, hWd])
  -- large `n`
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ min ζ2 (min εL κ) :=
    (tendsto_one_div_atTop_nhds_zero_nat).eventually (ge_mem_nhds (lt_min hζ2 (lt_min hεL hκ)))
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 / √(n : ℝ) ≤ δ := by
    have h := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul 2)
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds hδ)] with n hn
    simpa [div_eq_mul_inv] using hn
  have hev3 : ∀ᶠ n : ℕ in atTop, 4 / ζ' ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hLFev, hev1, hev2, hev3, eventually_ge_atTop (max (max N nT) 1)] with n hLFn hn1
    hn2 hn3 hnN
  have hn : 1 ≤ n := le_of_max_le_right hnN
  have hnN' : N ≤ n := le_of_max_le_left (le_of_max_le_left hnN)
  have hnT : nT ≤ n := le_of_max_le_right (le_of_max_le_left hnN)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnζ2 : 1 / (n : ℝ) ≤ ζ2 := (le_min_iff.1 hn1).1
  have hnεL : 1 / (n : ℝ) ≤ εL := (le_min_iff.1 (le_min_iff.1 hn1).2).1
  have hnκ : 1 / (n : ℝ) ≤ κ := (le_min_iff.1 (le_min_iff.1 hn1).2).2
  have hζn : 4 ≤ ζ' * n := by rw [div_le_iff₀ hζ'] at hn3; linarith
  -- the strong Markov event
  set LF := LFe (⌈ζ1 * n⌉₊ + 1) ⌊εL * n⌋₊ (δ1 * √(n : ℝ))
  set Mn : Set Seq := ⋃ j, {X | Sj n X δ r a j} ∩ {X | tr j X ∈ LFᶜ}
  have hMn : mu p Mn ≤ ENNReal.ofReal εL := by
    have hsm := strong_markov p (S := fun j => {X : Seq | Sj n X δ r a j})
      (fun j => measurableSet_Sj n δ r a j) (fun j X X' h => Sj_congr hn j X X' h)
      (Sj_disjoint n δ r a) (RW.depOn_compl (depOn_LFe (⌈ζ1 * n⌉₊ + 1) ⌊εL * n⌋₊ (δ1 * √(n : ℝ))))
      (T := Finset.Icc 1 (⌊εL * n⌋₊ : ℤ)) (fun k hk => by simp only [Finset.mem_Icc] at hk; omega)
    rw [hsm]
    have h1 : mu p LFᶜ ≤ ENNReal.ofReal εL := by
      rw [measure_compl (depOn_LFe _ _ _).measurableSet (measure_ne_top _ _), measure_univ]
      have h2 : ENNReal.ofReal (1 - εL) ≤ mu p LF := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) LF)]
        exact ENNReal.ofReal_le_ofReal hLFn
      calc 1 - mu p LF ≤ 1 - ENNReal.ofReal (1 - εL) := tsub_le_tsub_left h2 _
        _ = ENNReal.ofReal εL := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
    calc mu p (⋃ j, {X : Seq | Sj n X δ r a j}) * mu p LFᶜ ≤ 1 * mu p LFᶜ :=
          mul_le_mul_left prob_le_one _
      _ ≤ ENNReal.ofReal εL := by rw [one_mul]; exact h1
  -- the restricted event (stopping indices `≤ ⌈−ζ' n⌉`)
  set jmax : ℤ := ⌈-ζ' * n⌉
  set Mn' : Set Seq := ⋃ j, ({X | Sj n X δ r a j} ∩ {_X | j ≤ jmax}) ∩ {X | tr j X ∈ LFᶜ}
  have hMn'm : MeasurableSet Mn' := MeasurableSet.iUnion fun j =>
    ((measurableSet_Sj n δ r a j).inter (MeasurableSet.const _)).inter
      (((depOn_LFe _ _ _).measurableSet.compl).preimage (measurable_tr j))
  have hMn'sub : Mn' ⊆ Mn := Set.iUnion_mono fun j => Set.inter_subset_inter_left _
    Set.inter_subset_left
  set m := ⌊ζ' / 2 * n⌋₊
  have hjmax : jmax + ⌊εL * n⌋₊ ≤ -(m : ℤ) := by
    have h1 : (jmax : ℝ) < -ζ' * n + 1 := Int.ceil_lt_add_one _
    have h2 : ((⌊εL * n⌋₊ : ℕ) : ℝ) ≤ εL * n := Nat.floor_le (by positivity)
    have h3 : ((m : ℕ) : ℝ) ≤ ζ' / 2 * n := Nat.floor_le (by positivity)
    have h4 : εL * n ≤ ζ' / 16 * n := mul_le_mul_of_nonneg_right (hεLε.trans hεζ) hn0.le
    have : (jmax : ℝ) + ((⌊εL * n⌋₊ : ℕ) : ℝ) < -((m : ℕ) : ℝ) + 1 := by nlinarith
    have : jmax + (⌊εL * n⌋₊ : ℤ) < -(m : ℤ) + 1 := by exact_mod_cast this
    omega
  have hMn'dep : ∀ X X' : Seq, (∀ i ≤ -(m : ℤ), X i = X' i) → (X ∈ Mn' ↔ X' ∈ Mn') := by
    intro X X' h
    simp only [Mn', Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine exists_congr fun j => ?_
    constructor
    · rintro ⟨⟨hS, hj⟩, hL⟩
      refine ⟨⟨(Sj_congr hn j X X' fun k hk => h k (by omega)).1 hS, hj⟩, fun hL' => hL ?_⟩
      refine ((depOn_LFe _ _ _) (tr j X) (tr j X') fun i hi => ?_).2 hL'
      simp only [Finset.mem_Icc] at hi
      simp only [tr]; exact h _ (by omega)
    · rintro ⟨⟨hS, hj⟩, hL⟩
      refine ⟨⟨(Sj_congr hn j X X' fun k hk => h k (by omega)).2 hS, hj⟩, fun hL' => hL ?_⟩
      refine ((depOn_LFe _ _ _) (tr j X) (tr j X') fun i hi => ?_).1 hL'
      simp only [Finset.mem_Icc] at hi
      simp only [tr]; exact h _ (by omega)
  have hMnP : C.P (C.Xs n ⁻¹' Mn') ≤ ENNReal.ofReal (q + ε) := by
    rw [← Measure.map_apply (C.hXm n) hMn'm, C.hlaw n]
    refine cond_le_ofReal (measurableSet_Jp n) (by positivity) ?_
    have h1 := hTr n hnT Mn' hMn'm hMn'dep
    have h2 : (mu p Mn').toReal ≤ εL := by
      have := (measure_mono hMn'sub).trans hMn
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      rwa [ENNReal.toReal_ofReal hεL.le] at h3
    have h3 : (mu p Mn').toReal / ρ ≤ ε := by
      rw [div_le_iff₀ hρ]; linarith
    have hJ : 0 ≤ (mu p (Jp n)).toReal := ENNReal.toReal_nonneg
    calc (mu p (Mn' ∩ Jp n)).toReal ≤ (q + (mu p Mn').toReal / ρ) * (mu p (Jp n)).toReal := h1
      _ ≤ (q + ε) * (mu p (Jp n)).toReal := by gcongr
  -- the inclusion
  set Null : Set C.Ω := {ω | ¬ ((∀ t : Icc (-T) T, C.ZhT hT0 ω t = C.Zh ω t) ∧
    Continuous (C.Zh ω))}
  have hNull : C.P Null = 0 := by
    have := hA1.and hA2
    rw [ae_iff] at this
    convert this using 2
  have hsub : {ω | ε' < |tauValN n (C.Xs n ω) a r - tauZ (extUp (C.Zh ω)) a r|} ⊆
      (F2 k2)ᶜ ∪ (F3 k3)ᶜ ∪ (F4 N)ᶜ ∪ Null ∪ C.Xs n ⁻¹' Wdᶜ ∪ C.Xs n ⁻¹' Mn' := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_preimage] at hcon
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, hnull⟩, hW⟩, hM⟩ := hcon
    simp only [Null, Set.mem_ofPred_eq, not_not] at hnull
    obtain ⟨hω1, hω2⟩ := hnull
    obtain ⟨hX, hmatch⟩ := hW
    simp only [Set.mem_ofPred_eq] at hω
    revert hω
    rw [imp_false, not_lt]
    set X := C.Xs n ω
    set Z := Zx ω
    have hZ : Continuous Z := continuous_extUp hω2
    have hclose : ∀ t ∈ Icc (a - r - κ) (b + κ), ‖Zfull n X t - Z t‖ ≤ δ / 4 := fun t ht => by
      obtain ⟨hm, h0⟩ := hdom t ht.1 ht.2
      have hd := (ContinuousMap.dist_le (by positivity)).1 (h4 n hnN') ⟨t, hm⟩
      rw [RcT_apply_of_nonpos hT0 _ _ h0, RcT_apply_of_nonpos hT0 _ _ h0, Zfull_eq, hω1,
        dist_eq_norm] at hd
      simp only [Z, Zx, extUp_of_nonpos _ h0]
      exact hd
    set τ := tauZ Z a r
    have hτ0 : τ ≤ 0 := tauZ_extUp_le_zero _ a hr
    by_cases hτζ : τ ≤ -ζ'
    · -- the main case: the argument of `F_conv`
      have hne : (tauSet Z a r).Nonempty := by
        by_contra hne
        have : τ = 0 := by
          simp only [τ, tauZ, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
        linarith
      have hτ := tauZ_mem hZ hr.le hne
      have hτb : τ + κ ≤ b := by simp only [b, κ]; linarith
      have hcore := fconv_core_k hn hX hmatch hZ hr hτ (fun t ht => tauZ_le ht) hτb h2
        (fun t ht s hs hts => h3 t ht s hs hts) hclose hδ hδδ1 hδδ2 hζ1ε hnζ2 hn2 hnεL hnκ
        (fun j hj hSj => by
          by_contra hj'
          refine hM (Set.mem_iUnion.2 ⟨j, ⟨hSj, ?_⟩, hj'⟩)
          show j ≤ jmax
          exact hj.trans (Int.ceil_mono (by nlinarith)))
      obtain ⟨ι, hι, hιc⟩ := hcore
      have hι0 : ι ≤ 0 := by
        have h1 : (ι : ℝ) / n ≤ τ + 2 * εL := by rw [abs_le] at hιc; linarith
        have h2 : (ι : ℝ) / n < 0 := by linarith
        have : (ι : ℝ) < 0 := by rwa [div_lt_iff₀ hn0, zero_mul] at h2
        exact_mod_cast this.le
      rw [tauValN_eq hι hι0]
      linarith
    · -- `τ > −ζ'`: only the lower bound is needed
      push Not at hτζ
      classical
      by_cases hex : ∃ i, IsLeast (Iset n X a r) i ∧ i ≤ 0
      · obtain ⟨i, hi, hi0⟩ := hex
        rw [tauValN_eq hi hi0]
        have hin0 : (i : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi0)
          hn0.le
        have hlow : -ζ' - ε' / 2 ≤ (i : ℝ) / n := by
          by_contra hlt
          push Not at hlt
          have hib : (i : ℝ) / n ≤ b := by simp only [b]; linarith
          obtain ⟨s, hs, hsi⟩ := fconv_lower hn hX hmatch hZ hr h2 hclose hκ.le hδ hδδ2 hn2 hi.1
            hib
          have := tauZ_le hs
          linarith
        rw [abs_le]; constructor <;> linarith
      · rw [tauValN_eq_zero hex, zero_sub, abs_neg, abs_of_nonpos hτ0]
        linarith
  -- the bound
  refine (measure_mono hsub).trans ?_
  set S2 := (F2 k2)ᶜ
  set S3 := (F3 k3)ᶜ
  set S4 := (F4 N)ᶜ
  set S6 := C.Xs n ⁻¹' Wdᶜ
  set S7 := C.Xs n ⁻¹' Mn'
  have hb : C.P (S2 ∪ S3 ∪ S4 ∪ Null ∪ S6 ∪ S7) ≤
      C.P S2 + C.P S3 + C.P S4 + C.P Null + C.P S6 + C.P S7 := by
    calc C.P (S2 ∪ S3 ∪ S4 ∪ Null ∪ S6 ∪ S7) ≤ C.P (S2 ∪ S3 ∪ S4 ∪ Null ∪ S6) + C.P S7 :=
          measure_union_le _ _
      _ ≤ C.P (S2 ∪ S3 ∪ S4 ∪ Null) + C.P S6 + C.P S7 := by gcongr; exact measure_union_le _ _
      _ ≤ C.P (S2 ∪ S3 ∪ S4) + C.P Null + C.P S6 + C.P S7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ C.P (S2 ∪ S3) + C.P S4 + C.P Null + C.P S6 + C.P S7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ C.P S2 + C.P S3 + C.P S4 + C.P Null + C.P S6 + C.P S7 := by
          gcongr; exact measure_union_le _ _
  refine hb.trans ?_
  rw [hNull, hWdn n, add_zero, add_zero]
  calc C.P S2 + C.P S3 + C.P S4 + C.P S7
      ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal (q + ε) := by
        gcongr <;> first | exact hk2.le | exact hk3.le | exact hN.le | exact hMnP
    _ = ENNReal.ofReal (4 * ε + q) := by
        rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ η := by rw [← hηη]; exact ENNReal.ofReal_le_ofReal (by linarith)

end PS
end GMS
