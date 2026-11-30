import GMSConeTimes.AppConeFwd6c

/-!
# Appendix A: **Theorem `thm-cone-limit-forward`**

There is a coupling of countably many instances `Xⁿ` of the word with the correlated Brownian
motion `Z` such that the conditions of Theorem `thm-cone-limit` hold and, in addition, a.s.:
(6) maximal forward cone times converge (`cone_limit_6`), (7) `τ̄ₙ^{a,r} → τ̄^{a,r}` together with
`v̄`, `ū` for rational `a`, `r > 0` (`cone_limit_7`), (8) forward cone times along sequences of
pre-burger times converge (`cone_limit_8`).

Proof (the paper's): `F_conv` and `F_convB` give convergence in probability of the backward and
forward stopping functionals `tauVal`, `tauValB`; `Imported.Recouple` (Skorokhod's representation
for countably many functionals) re-couples so that all converge a.s.; items (2), (4) follow from
`cone_limit_2`, `cone_limit_4` and items (6), (8) from their forward analogues.
No imported results beyond those of `thm_cone_limit`. FAITHFULNESS: see the docstrings of
`AppConeFwd8`, `AppConeFwd6a` (choice among tied maximal pre-burger times), `AppFConvB1`
(`τ̄ₙ` with a junk value `a + 1` instead of `−∞` when `ῑₙ` does not exist).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### The measurable functional `τ̄ₙ` -/

lemma measurableSet_IsetB_mem (n : ℕ) (a r : ℝ) (i : ℤ) :
    MeasurableSet {X : Seq | i ∈ IsetB n X a r} := by
  have : {X : Seq | i ∈ IsetB n X a r} = {_X | (i : ℝ) ≤ a * n} ∩
      {X : Seq | (X (i + 1)).isBurger = true} ∩ ⋂ k : ℤ, {X : Seq | i + 1 ≤ k →
        ((k - i : ℤ) : ℝ) < r * n - 1 → (window X (i + 1) k).orders = []} := by
    ext X; simp [IsetB, and_assoc]
  rw [this]
  exact ((MeasurableSet.const _).inter (measurableSet_isBurger (i + 1))).inter
    (MeasurableSet.iInter fun k => (depOn_window (a := i + 1) (b := k) (fun w => i + 1 ≤ k →
      ((k - i : ℤ) : ℝ) < r * n - 1 → w.orders = [])).measurableSet)

lemma measurableSet_isGreatestB (n : ℕ) (a r : ℝ) (i : ℤ) :
    MeasurableSet {X : Seq | IsGreatest (IsetB n X a r) i} := by
  have : {X : Seq | IsGreatest (IsetB n X a r) i} = {X | i ∈ IsetB n X a r} ∩
      ⋂ j : ℤ, ⋂ (_ : i < j), {X | j ∈ IsetB n X a r}ᶜ := by
    ext X
    simp only [IsGreatest, upperBounds, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun h j hj hjm => absurd (h hjm) (not_le.2 hj),
      fun h j hjm => by by_contra hc; exact h j (not_le.1 hc) hjm⟩
  rw [this]
  exact (measurableSet_IsetB_mem n a r i).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_IsetB_mem n a r j).compl)

open scoped Classical in
/-- `τ̄ₙ^{a,r} = ῑₙ^{a,r}/n`, with the junk value `a + 1` if `ῑₙ` does not exist. -/
def tauValB (n : ℕ) (X : Seq) (a r : ℝ) : ℝ :=
  if h : ∃ i, IsGreatest (IsetB n X a r) i then (h.choose : ℝ) / n else a + 1

lemma tauValB_eq {n : ℕ} {X : Seq} {a r : ℝ} {i : ℤ} (h : IsGreatest (IsetB n X a r) i) :
    tauValB n X a r = (i : ℝ) / n := by
  classical
  have hex : ∃ i, IsGreatest (IsetB n X a r) i := ⟨i, h⟩
  unfold tauValB
  rw [dif_pos hex, hex.choose_spec.unique h]

lemma measurable_tauValB (n : ℕ) (a r : ℝ) : Measurable fun X => tauValB n X a r := by
  classical
  intro S _
  have hs : (fun X => tauValB n X a r) ⁻¹' S =
      (⋃ i : ℤ, {X : Seq | IsGreatest (IsetB n X a r) i} ∩ {_X | (i : ℝ) / n ∈ S}) ∪
      ((⋃ i : ℤ, {X : Seq | IsGreatest (IsetB n X a r) i})ᶜ ∩ {_X | a + 1 ∈ S}) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    by_cases h : ∃ i, IsGreatest (IsetB n X a r) i
    · obtain ⟨i, hi⟩ := h
      rw [tauValB_eq hi]
      constructor
      · intro hv; exact Or.inl ⟨i, hi, hv⟩
      · rintro (⟨j, hj, hv⟩ | ⟨hno, -⟩)
        · rw [hj.unique hi] at hv; exact hv
        · exact absurd hi (hno i)
    · have : tauValB n X a r = a + 1 := by unfold tauValB; rw [dif_neg h]
      rw [this]
      push Not at h
      constructor
      · intro hv; exact Or.inr ⟨h, hv⟩
      · rintro (⟨j, hj, -⟩ | ⟨-, hv⟩)
        · exact absurd hj (h j)
        · exact hv
  rw [hs]
  exact (MeasurableSet.iUnion fun i => (measurableSet_isGreatestB n a r i).inter
    (MeasurableSet.const _)).union ((MeasurableSet.iUnion fun i =>
      measurableSet_isGreatestB n a r i).compl.inter (MeasurableSet.const _))

variable {p : unitInterval}

/-! ### The joint coupling -/

set_option maxHeartbeats 4000000 in
/-- Items (1), (3) and the first half of (7), jointly. -/
theorem cone_limit_137 (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ∀ᵐ ω ∂C.P,
      TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (ZB C.B p ω) atTop ∧
      (∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
        tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε) ∧
      (∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
        tauCloseB n (C.Xs n ω) a r (tauZB (ZB C.B p ω) a r) ε) := by
  classical
  obtain ⟨C0⟩ := SC p hp0 hp
  set e : ℕ → ℚ × ℚ := fun k => Denumerable.ofNat (ℚ × ℚ) k
  set F : ℕ → ℕ → Seq → ℝ := fun k n X =>
    if k % 2 = 0 then (if 0 < (e (k / 2)).2 then tauVal n X (e (k / 2)).1 (e (k / 2)).2 else 0)
    else (if 0 < (e (k / 2)).2 then tauValB n X (e (k / 2)).1 (e (k / 2)).2 else 0)
  set G : ℕ → (ℝ → ℝ × ℝ) → ℝ := fun k Z =>
    if k % 2 = 0 then (if 0 < (e (k / 2)).2 then tauZ Z (e (k / 2)).1 (e (k / 2)).2 else 0)
    else (if 0 < (e (k / 2)).2 then tauZB Z (e (k / 2)).1 (e (k / 2)).2 else 0)
  have hFm : ∀ k n, Measurable (F k n) := fun k n => by
    simp only [F]
    split_ifs
    · exact measurable_tauVal n _ _
    · exact measurable_const
    · exact measurable_tauValB n _ _
    · exact measurable_const
  have hprob : ∀ k, ∀ ε > 0, Tendsto (fun n => C0.P {ω | ε < |F k n (C0.Xs n ω) -
      G k (ZB C0.B p ω)|}) atTop (𝓝 0) := by
    intro k ε hε
    by_cases hr : 0 < (e (k / 2)).2
    · by_cases hk : k % 2 = 0
      · have hFc := F_conv Shi Shi2 Sup NotMin MU MC ML CTE C0.B C0.hB C0.hind p hp0 hp C0.Xs
          C0.hXm C0.hlaw C0.hconv (e (k / 2)).1 (e (k / 2)).2 (by exact_mod_cast hr) hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFc
          (fun _ => zero_le') (fun n => measure_mono fun ω hω hc => ?_)
        obtain ⟨i, hi, hci⟩ := hc
        simp only [Set.mem_ofPred_eq, F, G, if_pos hk, if_pos hr] at hω
        rw [tauVal_eq hi] at hω
        linarith
      · have hFc := F_convB Shi Shi2 Sup MU MC ML CTE C0.B C0.hB C0.hind p hp0 hp C0.Xs
          C0.hXm C0.hlaw C0.hconv (e (k / 2)).1 (e (k / 2)).2 (by exact_mod_cast hr) hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFc
          (fun _ => zero_le') (fun n => measure_mono fun ω hω hc => ?_)
        obtain ⟨i, hi, hci⟩ := hc
        simp only [Set.mem_ofPred_eq, F, G, if_neg hk, if_pos hr] at hω
        rw [tauValB_eq hi] at hω
        linarith
    · have : ∀ n, {ω | ε < |F k n (C0.Xs n ω) - G k (ZB C0.B p ω)|} = ∅ := fun n => by
        ext ω
        simp only [F, G, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        split_ifs <;> simp [hε.le]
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
  have hneB : ∀ᵐ ω ∂C.P, ∀ k : ℕ, 0 < (e k).2 →
      (tauSet (reflZ (ZB C.B p ω)) (-((e k).1 : ℝ)) (e k).2).Nonempty := by
    rw [ae_all_iff]
    intro k
    by_cases hr : 0 < (e k).2
    · filter_upwards [CTE C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p hp0 hp (-((e k).1 : ℝ))
        (e k).2 (by exact_mod_cast hr), ae_ZB_Bs C.B C.hB p] with ω hω hr' _
      rwa [← hr']
    · exact Eventually.of_forall fun ω h => absurd h hr
  filter_upwards [C.hconv, hC, hne, hneB, ae_continuous_ZB C.B C.hB p] with ω h1 h2 h3 h3B h4
  refine ⟨h1, fun a r hr ε hε => ?_, fun a r hr ε hε => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, e k = (a, r) :=
      ⟨Denumerable.eqv (ℚ × ℚ) (a, r), (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, r)⟩
    have hlim := h2 (2 * k)
    have hk2 : (2 * k) % 2 = 0 := by omega
    have hk3 : 2 * k / 2 = k := by omega
    simp only [F, G, hk2, hk3, hk, if_pos hr, if_true, ↓reduceIte] at hlim
    have hτ := tauZ_mem h4 (show (0 : ℝ) ≤ r by exact_mod_cast hr.le)
      (by have := h3 k (by rw [hk]; exact hr); rwa [hk] at this)
    set ε0 := min ε (1 / 2)
    have hε0 : 0 < ε0 := lt_min hε (by norm_num)
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε0 hε0] with n hn
    rw [Real.dist_eq] at hn
    by_cases hex : ∃ i, IsLeast (Iset n (C.Xs n ω) a r) i
    · obtain ⟨i, hi⟩ := hex
      rw [tauVal_eq hi] at hn
      exact ⟨i, hi, hn.le.trans (min_le_left _ _)⟩
    · exfalso
      have : tauVal n (C.Xs n ω) a r = (a : ℝ) - 1 := by unfold tauVal; rw [dif_neg hex]
      rw [this] at hn
      have h0 : (a : ℝ) ≤ tauZ (ZB C.B p ω) a r := hτ.1
      rw [abs_lt] at hn
      have : ε0 ≤ 1 / 2 := min_le_right _ _
      linarith [hn.1]
  · obtain ⟨k, hk⟩ : ∃ k, e k = (a, r) :=
      ⟨Denumerable.eqv (ℚ × ℚ) (a, r), (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, r)⟩
    have hlim := h2 (2 * k + 1)
    have hk2 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hk3 : (2 * k + 1) / 2 = k := by omega
    simp only [F, G, if_neg hk2, hk3, hk, if_pos hr] at hlim
    have hτ := tauZB_mem h4 (show (0 : ℝ) ≤ r by exact_mod_cast hr.le)
      (by have := h3B k (by rw [hk]; exact hr); rwa [hk] at this)
    set ε0 := min ε (1 / 2)
    have hε0 : 0 < ε0 := lt_min hε (by norm_num)
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε0 hε0] with n hn
    rw [Real.dist_eq] at hn
    by_cases hex : ∃ i, IsGreatest (IsetB n (C.Xs n ω) a r) i
    · obtain ⟨i, hi⟩ := hex
      rw [tauValB_eq hi] at hn
      exact ⟨i, hi, hn.le.trans (min_le_left _ _)⟩
    · exfalso
      have : tauValB n (C.Xs n ω) a r = (a : ℝ) + 1 := by unfold tauValB; rw [dif_neg hex]
      rw [this] at hn
      have h0 : tauZB (ZB C.B p ω) a r ≤ (a : ℝ) := hτ.1
      rw [abs_lt] at hn
      have : ε0 ≤ 1 / 2 := min_le_right _ _
      linarith [hn.2]

/-! ### Item (7) with `v̄` and `ū` -/

set_option maxHeartbeats 2000000 in
theorem cone_limit_7 (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (CR : Imported.ConeRegular) (C : Coupling p)
    (h7 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauCloseB n (C.Xs n ω) a r (tauZB (ZB C.B p ω) a r) ε) :
    ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r →
      Tendsto (fun n => tauValB n (C.Xs n ω) a r) atTop (𝓝 (tauZB (ZB C.B p ω) a r)) ∧
      Tendsto (fun n => vZB (Zfull n (C.Xs n ω)) (tauValB n (C.Xs n ω) a r)) atTop
        (𝓝 (vZB (ZB C.B p ω) (tauZB (ZB C.B p ω) a r))) ∧
      Tendsto (fun n => uZB (Zfull n (C.Xs n ω)) (tauValB n (C.Xs n ω) a r)) atTop
        (𝓝 (uZB (ZB C.B p ω) (tauZB (ZB C.B p ω) a r))) := by
  filter_upwards [h7, cone_limit_8 hp0 hp CR C, ae_noflex_all C, ae_hasPhiB_all Shi Shi2 hp0 hp C]
    with ω h7ω h8ω hX hφ
  intro a r hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set τ := tauZB (ZB C.B p ω) a r
  have hlim : Tendsto (fun n => tauValB n (C.Xs n ω) a r) atTop (𝓝 τ) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h7ω a r hr (η / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨i, hi, hc⟩ := hN n hn
    rw [tauValB_eq hi, Real.dist_eq]
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h7ω a r hr 1 one_pos).and
    (eventually_ge_atTop (⌈4 / (r : ℝ)⌉₊ + 1)))
  set nk : ℕ → ℕ := fun k => k + K
  have hmono : StrictMono nk := fun x y h => by simp only [nk]; omega
  have hex : ∀ k, ∃ i, IsGreatest (IsetB (nk k) (C.Xs (nk k) ω) a r) i := fun k => by
    obtain ⟨⟨i, hi, -⟩, -⟩ := hK (nk k) (by simp only [nk]; omega); exact ⟨i, hi⟩
  choose ik hik using hex
  have hn1 : ∀ k, 1 ≤ nk k := fun k => by
    have := (hK (nk k) (by simp only [nk]; omega)).2; omega
  have hn0 : ∀ k, (0 : ℝ) < nk k := fun k => by exact_mod_cast hn1 k
  have htk : ∀ k, tauValB (nk k) (C.Xs (nk k) ω) a r = (ik k : ℝ) / nk k := fun k =>
    tauValB_eq (hik k)
  have hFT : ∀ k, FTB (C.Xs (nk k) ω) (ik k) (phiB (C.Xs (nk k) ω) (ik k)) := fun k =>
    FTB_of_phiB (hik k).1.2.1 (hφ _ _)
  have hgapk : ∀ k, (r : ℝ) / 2 ≤ vZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k) -
      (ik k : ℝ) / nk k := fun k => by
    have hb := (vZB_bounds (hn1 k) (hX _) (hFT k)).1
    have hg : (r : ℝ) * nk k - 1 ≤ ((phiB (C.Xs (nk k) ω) (ik k) - ik k : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact (hFT k).2.2.1 ((hik k).1.2.2 _ (hFT k).2.1 hlt)
    have hceil : ⌈4 / (r : ℝ)⌉₊ ≤ nk k := by
      have := (hK (nk k) (by simp only [nk]; omega)).2; omega
    have h4r : 4 / (r : ℝ) ≤ (nk k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have : 4 ≤ (r : ℝ) * nk k := by rw [div_le_iff₀ hr'] at h4r; linarith
    have e : (((phiB (C.Xs (nk k) ω) (ik k) - 1 : ℤ) : ℝ)) / nk k - (ik k : ℝ) / nk k ≥ r / 2 := by
      rw [← sub_div, ge_iff_le, le_div_iff₀ (hn0 k)]
      push_cast at hg ⊢
      nlinarith
    linarith
  have hlimk : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 τ) :=
    ((tendsto_add_atTop_iff_nat K).2 hlim).congr htk
  obtain ⟨-, hv, hu⟩ := h8ω nk ik τ (r / 2) hmono (fun k => (hik k).1.2.1) hlimk (by positivity)
    (Eventually.of_forall hgapk)
  refine ⟨hlim, ?_, ?_⟩
  · refine (tendsto_add_atTop_iff_nat K).1 (hv.congr fun k => ?_)
    simp only [nk] at htk ⊢; rw [htk]
  · refine (tendsto_add_atTop_iff_nat K).1 (hu.congr fun k => ?_)
    simp only [nk] at htk ⊢; rw [htk]

/-! ### The theorem -/

/-- **Theorem `thm-cone-limit-forward`** (conditional on the imported results of
`thm_cone_limit`). -/
theorem thm_cone_limit_forward (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (CR : Imported.ConeRegular)
    (MR : Imported.MaximalRegular) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ∀ᵐ ω ∂C.P,
      -- (1)
      TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (ZB C.B p ω) atTop ∧
      -- (2)
      (∀ α a β : ℚ, α < a → a < β → ∀ t,
        IsMaximalConeTime (ZB C.B p ω) (Ioo (α : ℝ) β) t → (a : ℝ) ∈ Icc (vZ (ZB C.B p ω) t) t →
        Tendsto (fun n => tMax n (C.Xs n ω) α β a) atTop (𝓝 t)) ∧
      -- (3)
      (∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
        tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε) ∧
      -- (4)
      (∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
        (∀ k, C.Xs (nk k) ω (ik k) = .flex) → (∀ k, IsMatch (C.Xs (nk k) ω) (mk k) (ik k)) →
        Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
        (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
        IsConeTime (ZB C.B p ω) t ∧
        Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (ZB C.B p ω) t)) ∧
        (IsLeftConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
          IsLeftConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        (IsRightConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
          IsRightConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        Tendsto (fun k => uZ (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k))
          atTop (𝓝 (uZ (ZB C.B p ω) t))) ∧
      -- (6)
      (∀ α a β : ℚ, α < a → a < β → ∀ t,
        IsMaximalConeTimeB (ZB C.B p ω) α β t → (a : ℝ) ∈ Icc t (vZB (ZB C.B p ω) t) →
        Tendsto (fun n => tMaxB n (C.Xs n ω) α β a) atTop (𝓝 t) ∧
        Tendsto (fun n => vZB (Zfull n (C.Xs n ω)) (tMaxB n (C.Xs n ω) α β a)) atTop
          (𝓝 (vZB (ZB C.B p ω) t)) ∧
        Tendsto (fun n => uZB (Zfull n (C.Xs n ω)) (tMaxB n (C.Xs n ω) α β a)) atTop
          (𝓝 (uZB (ZB C.B p ω) t))) ∧
      -- (7)
      (∀ a r : ℚ, 0 < r →
        (∀ ε > 0, ∀ᶠ n in atTop, tauCloseB n (C.Xs n ω) a r (tauZB (ZB C.B p ω) a r) ε) ∧
        Tendsto (fun n => tauValB n (C.Xs n ω) a r) atTop (𝓝 (tauZB (ZB C.B p ω) a r)) ∧
        Tendsto (fun n => vZB (Zfull n (C.Xs n ω)) (tauValB n (C.Xs n ω) a r)) atTop
          (𝓝 (vZB (ZB C.B p ω) (tauZB (ZB C.B p ω) a r))) ∧
        Tendsto (fun n => uZB (Zfull n (C.Xs n ω)) (tauValB n (C.Xs n ω) a r)) atTop
          (𝓝 (uZB (ZB C.B p ω) (tauZB (ZB C.B p ω) a r)))) ∧
      -- (8)
      (∀ (nk : ℕ → ℕ) (ik : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
        (∀ k, (C.Xs (nk k) ω (ik k + 1)).isBurger = true) →
        Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
        (∀ᶠ k in atTop, δ ≤ vZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k) -
          (ik k : ℝ) / nk k) →
        IsConeTimeB (ZB C.B p ω) t ∧
        Tendsto (fun k => vZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k)) atTop
          (𝓝 (vZB (ZB C.B p ω) t)) ∧
        Tendsto (fun k => uZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k)) atTop
          (𝓝 (uZB (ZB C.B p ω) t))) := by
  obtain ⟨C, hC⟩ := cone_limit_137 Shi Shi2 Sup NotMin MU MC ML CTE SC RC p hp0 hp
  have h3 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε := by
    filter_upwards [hC] with ω hω using hω.2.1
  have h7 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauCloseB n (C.Xs n ω) a r (tauZB (ZB C.B p ω) a r) ε := by
    filter_upwards [hC] with ω hω using hω.2.2
  refine ⟨C, ?_⟩
  filter_upwards [hC, cone_limit_2 hp0 hp CR MR C h3, cone_limit_4 hp0 hp CR C,
    cone_limit_6 Shi Shi2 hp0 hp CR MR C h7, cone_limit_7 Shi Shi2 hp0 hp CR C h7,
    cone_limit_8 hp0 hp CR C] with ω h137 h2 h4 h6 h7' h8
  exact ⟨h137.1, h2, h137.2.1, h4, h6, fun a r hr => ⟨h137.2.2 a r hr, h7' a r hr⟩, h8⟩

end AO
end GMS
