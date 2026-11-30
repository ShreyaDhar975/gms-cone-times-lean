import GMSConeTimes.FConvCore

/-!
# **Lemma `prop-F-conv`**

Suppose countably many instances `Xⁿ` of the word (each of law `μ_p`) are coupled with the
Brownian motion `Z` (built from independent standard Brownian motions `B`, eq. `eqn-bm-cov`) so
that a.s. `Zⁿ(Xⁿ) → Z` uniformly on compacts. Then for `a ∈ ℝ`, `r > 0`,
`τₙ^{a,r} → τ^{a,r}` in probability: for every `ε > 0`,
`P(ιₙ^{a,r}` does not exist or `|ιₙ^{a,r}/n − τ^{a,r}| > ε) → 0`.

Conditional on the imports of `thm-no-burger-conv` and `Imported.ConeTimeExists` (`τ^{a,r} < ∞`
a.s.). The probability is the outer measure of the bad event (no measurability of the event
`{τₙ` is `ε`-close to `τ}` is claimed). The proof is the paper's, with deterministic constants
chosen through the closed path events of `FConvCont` (`exists_good_param`), the stopping index
`ι̃ₙ` (`Sj`), the strong Markov property (`strong_markov`) and `fconv_core`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma Mf_congr {f g : ℝ → ℝ × ℝ} {b : Burger} {r t : ℝ} (hr : 0 ≤ r)
    (h : ∀ s ∈ Icc (t - r) t, f s = g s) : Mf b r f t = Mf b r g t := by
  unfold Mf
  congr 1
  refine Set.image_congr fun u hu => ?_
  rw [h t ⟨by linarith, le_rfl⟩, h (t - r * u) ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩]

lemma tauClose_mono {n : ℕ} {X : Seq} {a r t ε ε' : ℝ} (h : tauClose n X a r t ε) (hε : ε ≤ ε') :
    tauClose n X a r t ε' := by
  obtain ⟨i, hi, hc⟩ := h
  exact ⟨i, hi, hc.trans hε⟩

lemma measurableSet_Sj (n : ℕ) (δ r a : ℝ) (j : ℤ) : MeasurableSet {X : Seq | Sj n X δ r a j} := by
  have : {X : Seq | Sj n X δ r a j} = {X | condD n X δ r j} ∩ {_X | ⌈a * n⌉ ≤ j} ∩
      ⋂ j' ∈ Finset.Ico ⌈a * n⌉ j, {X | condD n X δ r j'}ᶜ := by
    ext X
    simp only [Sj, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun j' hj' => h3 j' hj'.1 hj'.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun j' h1' h2' => h3 j' ⟨h1', h2'⟩⟩
  rw [this]
  exact ((measurableSet_condD n δ r j).inter (MeasurableSet.const _)).inter
    (Finset.measurableSet_biInter _ fun j' _ => (measurableSet_condD n δ r j').compl)

lemma Sj_congr {n : ℕ} (hn : 1 ≤ n) {δ r a : ℝ} (j : ℤ) (X X' : Seq) (h : ∀ k ≤ j, X k = X' k) :
    Sj n X δ r a j ↔ Sj n X' δ r a j := by
  unfold Sj
  rw [condD_congr h hn]
  refine and_congr_right' (and_congr_right' (forall_congr' fun j' => forall_congr' fun _ =>
    forall_congr' fun hj' => not_congr (condD_congr (fun k hk => h k (by omega)) hn)))

lemma Sj_disjoint (n : ℕ) (δ r a : ℝ) :
    Pairwise (Function.onFun Disjoint fun j => {X : Seq | Sj n X δ r a j}) := by
  intro j j' hne
  refine Set.disjoint_left.2 fun X h1 h2 => hne ?_
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd h1.1 (h2.2.2 j h1.2.1 h)
  · exact h
  · exact absurd h2.1 (h1.2.2 j' h2.2.1 h)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 4000000 in
/-- **Lemma `prop-F-conv`** (conditional on the imported results). -/
theorem F_conv (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (B : Fin 4 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (Xs : ℕ → Ω → Seq) (hXm : ∀ n, Measurable (Xs n))
    (hlaw : ∀ n, P.map (Xs n) = mu p)
    (hconv : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => Zfull n (Xs n ω)) (ZB B p ω) atTop)
    (a r : ℝ) (hr : 0 < r) {ε' : ℝ} (hε' : 0 < ε') :
    Tendsto (fun n => P {ω | ¬ tauClose n (Xs n ω) a r (tauZ (ZB B p ω) a r) ε'}) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηtop : η = ⊤
  · exact Eventually.of_forall fun n => by rw [hηtop]; exact le_top
  set η' := η.toReal
  have hη' : 0 < η' := ENNReal.toReal_pos hη.ne' hηtop
  have hηη : ENNReal.ofReal η' = η := ENNReal.ofReal_toReal hηtop
  set ε := min (η' / 6) (min (ε' / 2) (1 / 4))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεη : ε ≤ η' / 6 := min_le_left _ _
  have hεε' : 2 * ε ≤ ε' := by
    have h1 : ε ≤ min (ε' / 2) (1 / 4) := min_le_right _ _
    have h2 : min (ε' / 2) (1 / 4) ≤ ε' / 2 := min_le_left _ _
    linarith
  have hε1 : ε < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  -- a.s. facts
  have hA1 := ae_Zlimit_eq_ZB B hB p
  have hA2 := ae_continuous_ZB B hB p
  have hA3 := CTE P B hB hind p hp0 hp a r hr
  -- observation 1
  obtain ⟨ζ1, hζ1, hζ1ε, δ1, hδ1, hLFev⟩ := lateF_orders Shi Shi2 Sup NotMin MU MC ML B hB hind p
    hp0 hp hε hε1
  -- the horizon
  have hTk : ∀ k : ℕ, -(|a| + k + r + 2) ≤ |a| + k + r + 2 := fun k => by
    have := abs_nonneg a; linarith
  have hdomT : ∀ (k : ℕ) (t : ℝ), a - r - 1 ≤ t → t ≤ (k : ℝ) + 1 →
      t ∈ Icc (-(|a| + k + r + 2)) (|a| + k + r + 2) := fun k t h1 h2 => by
    constructor
    · have := neg_abs_le a; linarith
    · have := abs_nonneg a; linarith
  have hext : ∀ ω, (∀ T (t : Icc (-T) T), Zlimit B p T ω t = ZB B p ω t) → ∀ (k : ℕ) (t : ℝ),
      a - r - 1 ≤ t → t ≤ (k : ℝ) + 1 → ext (hTk k) (Zlimit B p (|a| + k + r + 2) ω) t = ZB B p ω t :=
    fun ω hω k t h1 h2 => by
      unfold ext
      rw [hω, Set.projIcc_of_mem _ (hdomT k t h1 h2)]
  -- choice of `b`
  set F1 : ℕ → Set Ω := fun k => {ω | ∃ t ∈ Icc a k, coneR (ZB B p ω) r t}
  have hF1m : ∀ k, NullMeasurableSet (F1 k) P := fun k => by
    refine ((aemeasurable_ZlimitT B hB p (|a| + k + r + 2)).nullMeasurable
      (isClosed_Etau (hTk k) a k r).measurableSet).congr ?_
    filter_upwards [hA1, hA2] with ω hω1 hω2
    show _ ↔ _
    simp only [Set.mem_preimage, Etau, Set.mem_ofPred_eq, F1]
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [coneR_iff_Mf hω2 hr.le]
    refine forall_congr' fun c => ?_
    rw [Mf_congr hr.le fun s hs => hext ω hω1 k s (by linarith [hs.1, ht.1]) (by linarith [hs.2,
      ht.2])]
  have hF1mono : Monotone F1 := fun k k' hkk' ω ⟨t, ht, hc⟩ =>
    ⟨t, ⟨ht.1, ht.2.trans (by exact_mod_cast hkk')⟩, hc⟩
  have hF1full : ∀ᵐ ω ∂P, ∃ k, ω ∈ F1 k := by
    filter_upwards [hA3] with ω ⟨t, ht⟩
    exact ⟨⌈t⌉₊, t, ⟨ht.1, Nat.le_ceil t⟩, ht.2⟩
  obtain ⟨kb, hkb⟩ := exists_good_param hF1mono hF1m hF1full hε
  set b : ℝ := (kb : ℝ) + 1
  set kT := kb + 1
  set T := |a| + (kT : ℝ) + r + 2
  have hT : -T ≤ T := hTk kT
  have hkTb : ((kT : ℕ) : ℝ) = b := by simp only [kT, b]; push_cast; ring
  -- choice of `δ₂`
  set F2 : ℕ → Set Ω := fun k => {ω | ZbarProp a b r (1 / ((k : ℝ) + 1)) ζ1 (ZB B p ω)}
  have hMfeq : ∀ ω, (∀ T (t : Icc (-T) T), Zlimit B p T ω t = ZB B p ω t) → ∀ (c : Burger) (t : ℝ),
      a ≤ t → t ≤ b + 1 → Mf c r (ext hT (Zlimit B p T ω)) t = Mf c r (ZB B p ω) t :=
    fun ω hω c t h1 h2 => Mf_congr hr.le fun s hs => by
      have := hext ω hω kT s (by linarith [hs.1]) (by rw [hkTb]; linarith [hs.2])
      exact this
  have hF2m : ∀ k, NullMeasurableSet (F2 k) P := fun k => by
    refine ((aemeasurable_ZlimitT B hB p T).nullMeasurable
      (isClosed_EZb hT a b r (1 / ((k : ℝ) + 1)) ζ1).measurableSet).congr ?_
    filter_upwards [hA1] with ω hω1
    show _ ↔ _
    simp only [Set.mem_preimage, EZb, Set.mem_ofPred_eq, F2, ZbarProp]
    refine forall₂_congr fun t ht => ?_
    simp only [hMfeq ω hω1 _ t ht.1 (by linarith [ht.2])]
    refine imp_congr_right fun _ => exists_congr fun s => and_congr_right fun hs => ?_
    simp only [hMfeq ω hω1 _ s hs.1 (by linarith [hs.2])]
  have hF2mono : Monotone F2 := by
    intro k k' hkk' ω hω t ht hlt
    refine hω t ht fun c => lt_of_lt_of_le (hlt c) ?_
    have : ((k : ℝ) + 1) ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkk'
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have hF2full : ∀ᵐ ω ∂P, ∃ k, ω ∈ F2 k := by
    filter_upwards [hA2] with ω hω
    exact zbar_exists hω a b r hζ1
  obtain ⟨k2, hk2⟩ := exists_good_param hF2mono hF2m hF2full hε
  set δ2 : ℝ := 1 / ((k2 : ℝ) + 1)
  have hδ2 : 0 < δ2 := by positivity
  set δ : ℝ := min δ1 δ2 / 4
  have hδ : 0 < δ := by positivity
  have hδδ1 : δ ≤ δ1 := by have := min_le_left δ1 δ2; simp only [δ]; linarith
  have hδδ2 : 3 / 2 * δ < δ2 := by have := min_le_right δ1 δ2; simp only [δ]; linarith
  -- choice of `ζ₂`
  set c0 := a - r - 1
  set d0 := b + 1
  set F3 : ℕ → Set Ω := fun k => {ω | ∀ t ∈ Icc c0 d0, ∀ s ∈ Icc c0 d0,
    |t - s| ≤ 1 / ((k : ℝ) + 1) → ‖ZB B p ω t - ZB B p ω s‖ ≤ δ / 4}
  have hF3m : ∀ k, NullMeasurableSet (F3 k) P := fun k => by
    refine ((aemeasurable_ZlimitT B hB p T).nullMeasurable
      (isClosed_Eeq hT c0 d0 (δ / 4) (1 / ((k : ℝ) + 1))).measurableSet).congr ?_
    filter_upwards [hA1] with ω hω1
    show _ ↔ _
    simp only [Set.mem_preimage, Eeq, Set.mem_ofPred_eq, F3]
    refine forall₂_congr fun t ht => forall₂_congr fun s hs => ?_
    rw [hext ω hω1 kT t ht.1 (by rw [hkTb]; exact ht.2), hext ω hω1 kT s hs.1
      (by rw [hkTb]; exact hs.2)]
  have hF3mono : Monotone F3 := by
    intro k k' hkk' ω hω t ht s hs hts
    refine hω t ht s hs (hts.trans ?_)
    have : ((k : ℝ) + 1) ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkk'
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have hF3full : ∀ᵐ ω ∂P, ∃ k, ω ∈ F3 k := by
    filter_upwards [hA2] with ω hω
    obtain ⟨w, hw, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := c0) (b := d0)).uniformContinuousOn_of_continuous hω.continuousOn)
      (δ / 4) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hw
    refine ⟨k, fun t ht s hs hts => ?_⟩
    have := hu t ht s hs (by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  obtain ⟨k3, hk3⟩ := exists_good_param hF3mono hF3m hF3full hε
  set ζ2 : ℝ := 1 / ((k3 : ℝ) + 1)
  have hζ2 : 0 < ζ2 := by positivity
  -- choice of `N`
  set F4 : ℕ → Set Ω := fun N => {ω | ∀ n ≥ N, dist (ZnPath n (Xs n ω) T) (Zlimit B p T ω) ≤ δ / 4}
  have hF4m : ∀ N, NullMeasurableSet (F4 N) P := fun N => by
    have : F4 N = ⋂ n ∈ Set.Ici N, {ω | dist (ZnPath n (Xs n ω) T) (Zlimit B p T ω) ≤ δ / 4} := by
      ext ω; simp [F4]
    rw [this]
    refine NullMeasurableSet.biInter (Set.to_countable _) fun n _ => ?_
    have hm : AEMeasurable (fun ω => dist (ZnPath n (Xs n ω) T) (Zlimit B p T ω)) P :=
      continuous_dist.measurable.comp_aemeasurable
        (((measurable_ZnPath_T n T).comp (hXm n)).aemeasurable.prodMk
          (aemeasurable_ZlimitT B hB p T))
    exact hm.nullMeasurable measurableSet_Iic
  have hF4mono : Monotone F4 := fun N N' hNN' ω hω n hn => hω n (hNN'.trans hn)
  have hF4full : ∀ᵐ ω ∂P, ∃ N, ω ∈ F4 N := by
    filter_upwards [hconv, hA1] with ω hω hω1
    have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hω) (Icc (-T) T) isCompact_Icc
    rw [Metric.tendstoUniformlyOn_iff] at hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hU (δ / 4) (by positivity))
    refine ⟨N, fun n hn => (ContinuousMap.dist_le (by positivity)).2 fun t => ?_⟩
    rw [Zfull_eq, hω1, dist_comm]
    exact (hN n hn t t.2).le
  obtain ⟨N, hN⟩ := exists_good_param hF4mono hF4m hF4full hε
  -- the word events
  set Wd : Set Seq := {X | (∀ k, Y X k ≠ .flex) ∧
    ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i}
  have hWd : mu p Wdᶜ = 0 := by
    have := (ae_noflex p).and (ae_flex_match p)
    rw [ae_iff] at this
    convert this using 2
  have hWdn : ∀ n, P (Xs n ⁻¹' Wdᶜ) = 0 := fun n => by
    refine measure_mono_null (Set.preimage_mono (subset_toMeasurable (mu p) Wdᶜ)) ?_
    rw [← Measure.map_apply (hXm n) (measurableSet_toMeasurable _ _), hlaw n,
      measure_toMeasurable, hWd]
  -- large `n`
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ min ζ2 ε :=
    (tendsto_one_div_atTop_nhds_zero_nat).eventually (ge_mem_nhds (lt_min hζ2 hε))
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 / √(n : ℝ) ≤ δ := by
    have h := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul 2)
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds hδ)] with n hn
    simpa [div_eq_mul_inv] using hn
  filter_upwards [hLFev, hev1, hev2, eventually_ge_atTop (max N 1)] with n hLFn hn1 hn2 hnN
  have hn : 1 ≤ n := le_of_max_le_right hnN
  have hnN' : N ≤ n := le_of_max_le_left hnN
  -- the strong Markov event
  set LF := LFe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ))
  set Mn : Set Seq := ⋃ j, {X | Sj n X δ r a j} ∩ {X | tr j X ∈ LFᶜ}
  have hMnm : MeasurableSet Mn := MeasurableSet.iUnion fun j => (measurableSet_Sj n δ r a j).inter
    (((depOn_LFe _ _ _).measurableSet.compl).preimage (measurable_tr j))
  have hMn : mu p Mn ≤ ENNReal.ofReal ε := by
    have hsm := strong_markov p (S := fun j => {X : Seq | Sj n X δ r a j})
      (fun j => measurableSet_Sj n δ r a j) (fun j X X' h => Sj_congr hn j X X' h)
      (Sj_disjoint n δ r a) (RW.depOn_compl (depOn_LFe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ))))
      (T := Finset.Icc 1 (⌊ε * n⌋₊ : ℤ)) (fun k hk => by simp only [Finset.mem_Icc] at hk; omega)
    rw [hsm]
    have h1 : mu p LFᶜ ≤ ENNReal.ofReal ε := by
      rw [measure_compl (depOn_LFe _ _ _).measurableSet (measure_ne_top _ _), measure_univ]
      have h2 : ENNReal.ofReal (1 - ε) ≤ mu p LF := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) LF)]
        exact ENNReal.ofReal_le_ofReal hLFn
      calc 1 - mu p LF ≤ 1 - ENNReal.ofReal (1 - ε) := tsub_le_tsub_left h2 _
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
    calc mu p (⋃ j, {X : Seq | Sj n X δ r a j}) * mu p LFᶜ ≤ 1 * mu p LFᶜ :=
          mul_le_mul_left prob_le_one _
      _ ≤ ENNReal.ofReal ε := by rw [one_mul]; exact h1
  have hMnP : P (Xs n ⁻¹' Mn) ≤ ENNReal.ofReal ε := by
    rw [← Measure.map_apply (hXm n) hMnm, hlaw n]; exact hMn
  -- the inclusion
  set Null : Set Ω := {ω | ¬ ((∀ T (t : Icc (-T) T), Zlimit B p T ω t = ZB B p ω t) ∧
    Continuous (ZB B p ω) ∧ (tauSet (ZB B p ω) a r).Nonempty)}
  have hNull : P Null = 0 := by
    have := (hA1.and hA2).and hA3
    rw [ae_iff] at this
    convert this using 2
    ext ω; simp [Null, and_assoc]
  have hsub : {ω | ¬ tauClose n (Xs n ω) a r (tauZ (ZB B p ω) a r) ε'} ⊆
      (F1 kb)ᶜ ∪ (F2 k2)ᶜ ∪ (F3 k3)ᶜ ∪ (F4 N)ᶜ ∪ Null ∪ Xs n ⁻¹' Wdᶜ ∪ Xs n ⁻¹' Mn := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_preimage] at hcon
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hnull⟩, hW⟩, hM⟩ := hcon
    simp only [Null, Set.mem_ofPred_eq, not_not] at hnull
    obtain ⟨hω1, hω2, hω3⟩ := hnull
    obtain ⟨hX, hmatch⟩ := hW
    apply hω
    set X := Xs n ω
    set Z := ZB B p ω
    have hτ := tauZ_mem hω2 hr.le hω3
    have hτb : tauZ Z a r ≤ b - 1 := by
      obtain ⟨t, ht, hc⟩ := h1
      have := tauZ_le (show t ∈ tauSet Z a r from ⟨ht.1, hc⟩)
      simp only [b]; linarith [ht.2]
    refine tauClose_mono (fconv_core hn hX hmatch hω2 hr hτ (fun t ht => tauZ_le ht) hτb h2
      (fun t ht s hs hts => h3 t ht s hs hts)
      (fun t ht => ?_) hδ hδδ1 hδδ2 hζ1ε (le_min_iff.1 hn1).1 hn2 (le_min_iff.1 hn1).2
      (fun j hj => ?_)) hεε'
    · have hd := (ContinuousMap.dist_le (by positivity)).1 (h4 n hnN')
        ⟨t, hdomT kT t ht.1 (by rw [hkTb]; exact ht.2)⟩
      rw [Zfull_eq, hω1, dist_eq_norm] at hd
      exact hd
    · by_contra hj'
      exact hM (Set.mem_iUnion.2 ⟨j, hj, hj'⟩)
  -- the bound
  refine (measure_mono hsub).trans ?_
  set S1 := (F1 kb)ᶜ
  set S2 := (F2 k2)ᶜ
  set S3 := (F3 k3)ᶜ
  set S4 := (F4 N)ᶜ
  set S7 := Xs n ⁻¹' Mn
  set S6 := Xs n ⁻¹' Wdᶜ
  have hb : P (S1 ∪ S2 ∪ S3 ∪ S4 ∪ Null ∪ S6 ∪ S7) ≤
      P S1 + P S2 + P S3 + P S4 + P Null + P S6 + P S7 := by
    calc P (S1 ∪ S2 ∪ S3 ∪ S4 ∪ Null ∪ S6 ∪ S7) ≤ P (S1 ∪ S2 ∪ S3 ∪ S4 ∪ Null ∪ S6) + P S7 :=
          measure_union_le _ _
      _ ≤ P (S1 ∪ S2 ∪ S3 ∪ S4 ∪ Null) + P S6 + P S7 := by gcongr; exact measure_union_le _ _
      _ ≤ P (S1 ∪ S2 ∪ S3 ∪ S4) + P Null + P S6 + P S7 := by gcongr; exact measure_union_le _ _
      _ ≤ P (S1 ∪ S2 ∪ S3) + P S4 + P Null + P S6 + P S7 := by gcongr; exact measure_union_le _ _
      _ ≤ P (S1 ∪ S2) + P S3 + P S4 + P Null + P S6 + P S7 := by gcongr; exact measure_union_le _ _
      _ ≤ P S1 + P S2 + P S3 + P S4 + P Null + P S6 + P S7 := by gcongr; exact measure_union_le _ _
  refine hb.trans ?_
  rw [hNull, hWdn n, add_zero, add_zero]
  calc P S1 + P S2 + P S3 + P S4 + P S7
      ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε +
          ENNReal.ofReal ε := by
        gcongr <;> first | exact hkb.le | exact hk2.le | exact hk3.le | exact hN.le | exact hMnP
    _ = ENNReal.ofReal (5 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le,
          ← ENNReal.ofReal_add (by positivity) hε.le, ← ENNReal.ofReal_add (by positivity) hε.le]
        congr 1; ring
    _ ≤ η := by rw [← hηη]; exact ENNReal.ofReal_le_ofReal (by linarith)

end PS
end GMS
