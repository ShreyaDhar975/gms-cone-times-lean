import GMSConeTimes.LoopGood

/-!
# §2.4: Lemmas `prop-inner-conv` and `prop-outer-conv`

Fix a realization (`Good Z Xs`) and the paper's ordered sequence of run starts, i.e. a strictly
increasing `σ : ℤ → ℝ` onto `{s | IsStart Z s}`, with `τⱼ = predC Z σⱼ`.

* `Good.seqk`: the limit lemmas of `LoopGood`, for sequences that are `F`-times only
  eventually.
* `chain_nested`: two elements of the discrete root chain are strictly nested.
* `Good.switch_approx`, for a run start `σ` with predecessor `τ`. This is the route chosen for
  `prop-inner-conv` and `prop-outer-conv`, decided autonomously.
  - The maximal `F`-time `Iₙ` in `n(α, β)` containing `0` converges to `τ`, by item (2).
  - The stopping time `Qₙ = ιₙ^{0,r}` converges to `σ`, by item (3), with `σ = τ^{0,r}`.
  - Eventually `Iₙ` is a switch time and `Qₙ` is its successor in the root chain.
* `Good.no_switch_between`: eventually there is no switch time strictly between the switch
  times approximating `τⱼ` and `τⱼ₊₁`. A limit of such switches would be a direction change of
  the continuum root chain inside the run `[σⱼ, τⱼ₊₁]`, which `runs` forbids.
* `Good.inner_outer`: there is an index shift `bⁿ` such that for each `j`:
  - eventually `ι_{j+bⁿ}` is the switch time approximating `τⱼ`;
  - `ι_{j+bⁿ}/n → τⱼ`, `θ_{j+bⁿ}/n → σⱼ` and `θ̃_{j+bⁿ}/n → v(σⱼ)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-! ### Shifting eventual hypotheses -/

lemma eventually_of_shift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ k in atTop, P (k + N)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨K + N, fun k hk => ?_⟩
  have := hK (k - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- The limit lemmas for sequences that are macroscopic `F`-times eventually. -/
theorem Good.seqk (G : Good Z Xs) {nk : ℕ → ℕ} (hnk : StrictMono nk) {ik mk : ℕ → ℤ} {t δ : ℝ}
    (hδ : 0 < δ) (hev : ∀ᶠ k in atTop, FT (Xs (nk k)) (mk k) (ik k) ∧
      δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k)
    (hlim : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t)) :
    IsConeTime Z t ∧ Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ Z t)) ∧
      (∀ᶠ k in atTop, btype (Xs (nk k)) (mk k) = bdir Z t) ∧
      Tendsto (fun k => (phiStar (Xs (nk k)) (ik k) : ℝ) / nk k) atTop (𝓝 (uZ Z t)) ∧
      Tendsto (fun k => (lenD (Xs (nk k)) (ik k) : ℝ) / √(nk k : ℝ)) atTop
        (𝓝 (edist2 (Z (vZ Z t)) (Z t))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have M : Macro Xs (fun k => nk (k + N)) (fun k => ik (k + N)) (fun k => mk (k + N)) t δ :=
    { mono := fun a b h => hnk (by omega)
      flex := fun k => (hN (k + N) (by omega)).1.1
      mat := fun k => (hN (k + N) (by omega)).1.2
      lim := (tendsto_add_atTop_iff_nat N).2 hlim
      pos := hδ
      big := Eventually.of_forall fun k => (hN (k + N) (by omega)).2 }
  obtain ⟨htc, hv, -⟩ := G.item4 M
  refine ⟨htc, (tendsto_add_atTop_iff_nat N).1 hv, eventually_of_shift N (G.btype_eventually M),
    (tendsto_add_atTop_iff_nat N).1 (G.phiStar_tendsto M),
    (tendsto_add_atTop_iff_nat N).1 (G.len_tendsto M)⟩

/-! ### The discrete root chain -/

lemma isMatch_of_phi {X : Seq} {m i : ℤ} (hF : X i = .flex) (h : phi X i = some m) :
    IsMatch X m i :=
  matched_order (fun b e => by rw [hF] at e; simp at e) (Sheffield.Proved.Var.phi_some h)

lemma rootD_of_FT {X : Seq} {m i : ℤ} (h : FT X m i) (hm : m ≤ 0) (hi : 0 ≤ i) : i ∈ RootD X :=
  ⟨⟨h.1, m, h.2⟩, by rw [mOf_eq h.2]; exact hm, hi⟩

/-- Two elements of the discrete root chain are strictly nested. -/
lemma chain_nested {X : Seq} {i k : ℤ} (hi : i ∈ RootD X) (hk : k ∈ RootD X) (hik : i < k) :
    mOf X k < mOf X i := by
  have h1 := hi.1.match
  have h2 := hk.1.match
  rcases excursion_laminar h1 hi.1.1 h2 hk.1.1 with (h | h) | ⟨-, h⟩ | ⟨h, -⟩
  · linarith [hk.2.1, hi.2.2]
  · linarith [hi.2.1, hk.2.2]
  · omega
  · rcases eq_or_lt_of_le h with e | e
    · exfalso
      rw [e] at h2
      have := Sheffield.isMatch_unique X h1 h2
      omega
    · exact e

/-- The area of an element of the root chain grows along the chain. -/
lemma chain_area {X : Seq} {i k : ℤ} (hi : i ∈ RootD X) (hk : k ∈ RootD X) (hik : i ≤ k) :
    i - mOf X i ≤ k - mOf X k := by
  rcases eq_or_lt_of_le hik with e | e
  · rw [e]
  · have := chain_nested hi hk e; omega

/-! ### Choices of discrete times -/

open scoped Classical in
/-- The maximal `F`-time in `n(α, β)` whose excursion contains `an` (junk `(0, 0)`). -/
def iMaxD (n : ℕ) (X : Seq) (α β a : ℝ) : ℤ × ℤ :=
  if h : ∃ q : ℤ × ℤ, IsMaxFT n X α β q.1 q.2 ∧ (q.1 : ℝ) ≤ a * n ∧ a * n ≤ q.2 then h.choose
  else (0, 0)

open scoped Classical in
/-- `ιₙ^{a,r}` of item (3) (junk `0`). -/
def iLeast (n : ℕ) (X : Seq) (a r : ℝ) : ℤ :=
  if h : ∃ i, IsLeast (PS.Iset n X a r) i then h.choose else 0

lemma Good.maxApprox (G : Good Z Xs) {α β : ℚ} (hα : α < 0) (hβ : 0 < β) {t : ℝ}
    (ht : IsMaximalConeTime Z (Ioo (α : ℝ) β) t) (h0 : (0 : ℝ) ∈ Icc (vZ Z t) t) (ht0 : 0 < t) :
    (∀ᶠ n in atTop, IsMaxFT n (Xs n) α β (iMaxD n (Xs n) α β 0).1 (iMaxD n (Xs n) α β 0).2 ∧
      (iMaxD n (Xs n) α β 0).1 ≤ 0 ∧ 0 ≤ (iMaxD n (Xs n) α β 0).2) ∧
    Tendsto (fun n => ((iMaxD n (Xs n) α β 0).2 : ℝ) / n) atTop (𝓝 t) := by
  classical
  have h2 := G.h2 α 0 β hα hβ t ht (by exact_mod_cast h0)
  simp only [Rat.cast_zero] at h2
  have hex : ∀ᶠ n in atTop, ∃ q : ℤ × ℤ, IsMaxFT n (Xs n) α β q.1 q.2 ∧ (q.1 : ℝ) ≤ (0 : ℝ) * n ∧
      (0 : ℝ) * n ≤ q.2 := by
    filter_upwards [h2.eventually (lt_mem_nhds (show (0 : ℝ) < t from ht0))] with n hn
    by_contra hno
    have e : tMax n (Xs n) α β 0 = (⌊(0 : ℝ) * n⌋ : ℝ) / n := by
      unfold tMax; rw [dif_neg hno]
    rw [e, zero_mul, Int.floor_zero, Int.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  have hval : ∀ᶠ n in atTop, tMax n (Xs n) α β 0 = ((iMaxD n (Xs n) α β 0).2 : ℝ) / n := by
    filter_upwards [hex] with n hn
    unfold tMax iMaxD
    rw [dif_pos hn, dif_pos hn]
  refine ⟨?_, h2.congr' hval⟩
  filter_upwards [hex] with n hn
  have hs := hn.choose_spec
  have e : iMaxD n (Xs n) α β 0 = hn.choose := by unfold iMaxD; rw [dif_pos hn]
  rw [e]
  refine ⟨hs.1, ?_, ?_⟩
  · have h1 : ((hn.choose.1 : ℤ) : ℝ) ≤ 0 := by
      have := hs.2.1; linarith [show (0 : ℝ) * n = 0 from zero_mul _]
    exact_mod_cast h1
  · have h1 : (0 : ℝ) ≤ ((hn.choose.2 : ℤ) : ℝ) := by
      have := hs.2.2; linarith [show (0 : ℝ) * n = 0 from zero_mul _]
    exact_mod_cast h1

lemma Good.leastApprox (G : Good Z Xs) {r : ℚ} (hr : 0 < r) :
    (∀ᶠ n in atTop, IsLeast (PS.Iset n (Xs n) 0 r) (iLeast n (Xs n) 0 r)) ∧
    Tendsto (fun n => (iLeast n (Xs n) 0 r : ℝ) / n) atTop (𝓝 (tauZ Z 0 r)) := by
  classical
  have h3 := fun ε (hε : 0 < ε) => G.h3 0 r hr ε hε
  simp only [Rat.cast_zero] at h3
  have hspec : ∀ n, (∃ i, IsLeast (PS.Iset n (Xs n) 0 r) i) →
      IsLeast (PS.Iset n (Xs n) 0 r) (iLeast n (Xs n) 0 r) := by
    intro n hn; simp only [iLeast, dif_pos hn]; exact hn.choose_spec
  refine ⟨?_, ?_⟩
  · filter_upwards [h3 1 one_pos] with n hn
    obtain ⟨i, hi, -⟩ := hn
    exact hspec n ⟨i, hi⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h3 (ε / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨i, hi, hc⟩ := hN n hn
    rw [(hspec n ⟨i, hi⟩).unique hi, Real.dist_eq]
    linarith

/-! ### The switch time approximating `τ` -/

/-- The data of a run start `σ` with predecessor `τ`, approximated in `Xⁿ`. -/
structure SwitchApprox (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) (τ σ : ℝ) (I Q : ℕ → ℤ) : Prop where
  ev : ∀ᶠ n in atTop, IsSwitchD (Xs n) (I n) ∧ IsNextD (Xs n) (I n) (Q n) ∧
    fdir (Xs n) (I n) = bdir Z τ ∧ fdir (Xs n) (Q n) = bdir Z σ
  limI : Tendsto (fun n => (I n : ℝ) / n) atTop (𝓝 τ)
  limIm : Tendsto (fun n => (mOf (Xs n) (I n) : ℝ) / n) atTop (𝓝 (vZ Z τ))
  limQ : Tendsto (fun n => (Q n : ℝ) / n) atTop (𝓝 σ)
  limQm : Tendsto (fun n => (mOf (Xs n) (Q n) : ℝ) / n) atTop (𝓝 (vZ Z σ))

lemma bdir_ne (hZ : Continuous Z) (hreg : ConeReg Z) {τ σ : ℝ} (hτ : IsConeTime Z τ)
    (hσ : IsConeTime Z σ) (h : IsLeftConeTime Z τ ↔ ¬ IsLeftConeTime Z σ) :
    bdir Z τ ≠ bdir Z σ := by
  unfold bdir
  by_cases hl : IsLeftConeTime Z τ
  · rw [if_pos hl, if_neg (h.1 hl)]; simp
  · rw [if_neg hl, if_pos (by by_contra h'; exact hl (h.2 h'))]; simp

lemma IsStart.pred {σ : ℝ} (h : IsStart Z σ) :
    IsPredC Z (predC Z σ) σ ∧ (IsLeftConeTime Z (predC Z σ) ↔ ¬ IsLeftConeTime Z σ) := by
  classical
  obtain ⟨-, τ, hτ, hdir⟩ := h
  have hex : ∃ τ, IsPredC Z τ σ := ⟨τ, hτ⟩
  have hp : IsPredC Z (predC Z σ) σ := by simp only [predC, dif_pos hex]; exact hex.choose_spec
  have e : predC Z σ = τ := by
    rcases lt_trichotomy (predC Z σ) τ with h1 | h1 | h1
    · exact absurd (hp.2.2 τ hτ.1 h1) (not_le.2 hτ.2.1)
    · exact h1
    · exact absurd (hτ.2.2 _ hp.1 h1) (not_le.2 hp.2.1)
  rw [e]; exact ⟨hτ, hdir⟩

set_option maxHeartbeats 2000000 in
theorem Good.switch_approx (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) :
    ∃ I Q : ℕ → ℤ, SwitchApprox Z Xs (predC Z σ) σ I Q := by
  classical
  obtain ⟨⟨hτR, hτσ, hpred⟩, hdir⟩ := hs.pred
  set τ := predC Z σ
  have hσR := hs.1
  have hv := root_nested G.cont G.reg G.dv hτR hσR hτσ
  -- the interval `A = (α, β)`
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn hv
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn hτσ
  have hα0 : (α : ℝ) < 0 := hα2.trans hτR.2.1
  have hβ0 : (0 : ℝ) < β := hτR.2.2.trans hβ1
  have hτmax : IsMaximalConeTime Z (Ioo (α : ℝ) β) τ := by
    refine ⟨hτR.1, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rintro ⟨t', ht', hsub, hin⟩
    have h0 : (0 : ℝ) ∈ Ioo (vZ Z t') t' := hin ⟨hτR.2.1.le, hτR.2.2.le⟩
    have ht'R : RootC Z t' := ⟨ht', h0.1, h0.2⟩
    have h1 := hsub ⟨le_rfl, (vZ_lt' G.reg ht').le⟩
    have h2 := hsub ⟨(vZ_lt' G.reg ht').le, le_rfl⟩
    have hτt' : τ < t' := (hin ⟨(vZ_lt' G.reg hτR.1).le, le_rfl⟩).2
    have := hpred t' ht'R hτt'
    linarith [h2.2]
  obtain ⟨hIev, hIlim⟩ := G.maxApprox (by exact_mod_cast hα0) (by exact_mod_cast hβ0) hτmax
    ⟨hτR.2.1.le, hτR.2.2.le⟩ hτR.2.2
  set Ip : ℕ → ℤ × ℤ := fun n => iMaxD n (Xs n) α β 0
  set I : ℕ → ℤ := fun n => (Ip n).2
  -- the stopping time `Q = ι^{0,r}`
  obtain ⟨r, hr0, hrσ, hrτ⟩ := start_eq_tau G.cont G.reg G.dv G.nz hs
  obtain ⟨hQev, hQlim⟩ := G.leastApprox hr0
  rw [hrτ] at hQlim
  set Q : ℕ → ℤ := fun n => iLeast n (Xs n) 0 r
  -- macroscopic data for `I`
  have hτ0 : 0 < τ - vZ Z τ := by linarith [hτR.2.1, hτR.2.2]
  have hIFT : ∀ᶠ n in atTop, FT (Xs n) (Ip n).1 (I n) ∧
      (τ / 2 ≤ (((I n) - (Ip n).1 : ℤ) : ℝ) / n) := by
    filter_upwards [hIev, hIlim.eventually (lt_mem_nhds (show τ / 2 < τ by linarith [hτR.2.2])),
      eventually_ge_atTop 1] with n hn hlt hn1
    refine ⟨hn.1.1, ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : ((Ip n).1 : ℝ) ≤ 0 := by exact_mod_cast hn.2.1
    have e : (((I n) - (Ip n).1 : ℤ) : ℝ) / n = (I n : ℝ) / n - ((Ip n).1 : ℝ) / n := by
      push_cast; ring
    rw [e]
    have : ((Ip n).1 : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hn0.le
    linarith
  obtain ⟨-, hIv, hIdir, -⟩ := G.seqk strictMono_id (by linarith [hτR.2.2] : (0 : ℝ) < τ / 2)
    hIFT hIlim
  -- macroscopic data for `Q`
  have hQFT : ∀ᶠ n in atTop, FT (Xs n) (mOf (Xs n) (Q n)) (Q n) ∧
      ((r : ℝ) / 2 ≤ (((Q n) - mOf (Xs n) (Q n) : ℤ) : ℝ) / n) := by
    filter_upwards [hQev, eventually_ge_atTop (⌈2 / (r : ℝ)⌉₊ + 1)] with n hn hn1
    obtain ⟨-, hF, m, hm, harea⟩ := hn.1
    have hmat := isMatch_of_phi hF hm
    rw [mOf_eq hmat]
    refine ⟨⟨hF, hmat⟩, ?_⟩
    have hn0 : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_add_le_right hn1)
      linarith
    rw [le_div_iff₀ hn0]
    have h2 : 2 / (r : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_add_le_left hn1)
    rw [div_le_iff₀ (by exact_mod_cast hr0)] at h2
    have : ((r : ℝ)) * n - 1 ≤ ((Q n - m : ℤ) : ℝ) := harea
    nlinarith
  obtain ⟨-, hQv, hQdir, -⟩ := G.seqk strictMono_id (by positivity : (0 : ℝ) < (r : ℝ) / 2)
    hQFT hQlim
  have hσ0 : (r : ℝ) < σ - vZ Z σ := hrσ
  -- the main claim: eventually `Q` is the successor of `I`
  have hI0 : ∀ᶠ n in atTop, I n ∈ RootD (Xs n) := by
    filter_upwards [hIev] with n hn
    exact rootD_of_FT hn.1.1 hn.2.1 hn.2.2
  have hQ0 : ∀ᶠ n in atTop, Q n ∈ RootD (Xs n) := by
    filter_upwards [hQev, hQFT, hQv.eventually (gt_mem_nhds hσR.2.1), eventually_ge_atTop 1]
      with n hn hFT hm hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (mOf (Xs n) (Q n) : ℝ) < 0 := by
      have := (div_neg_iff.1 hm); rcases this with h | h
      · exact absurd h.2 (not_lt.2 hn0.le)
      · exact h.1
    refine rootD_of_FT hFT.1 (by exact_mod_cast this.le) ?_
    have := hn.1.1; simp only [zero_mul] at this; exact_mod_cast this
  have hIQ : ∀ᶠ n in atTop, I n < Q n := by
    have := (hQlim.sub hIlim).eventually (lt_mem_nhds (sub_pos.2 hτσ))
    filter_upwards [this, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (I n : ℝ) / n < (Q n : ℝ) / n := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hn0).1 this
  have hnext : ∀ᶠ n in atTop, ∀ k ∈ RootD (Xs n), I n < k → Q n ≤ k := by
    by_contra hfr
    rw [not_eventually] at hfr
    have hfr' := (hfr.and_eventually ((((hIev.and hI0).and hQ0).and hQev).and
      (eventually_ge_atTop 1)))
    obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hfr'
    have hP' : ∀ j, ∃ k, k ∈ RootD (Xs (ψ j)) ∧ I (ψ j) < k ∧ k < Q (ψ j) := by
      intro j
      obtain ⟨hno, -⟩ := hP j
      push Not at hno
      obtain ⟨k, hk, h1, h2⟩ := hno
      exact ⟨k, hk, h1, h2⟩
    choose kf hkR hk1 hk2 using hP'
    -- bounded
    obtain ⟨B, hB⟩ := (hQlim.comp hψ.tendsto_atTop).bddAbove_range
    have hbd : ∀ j, (kf j : ℝ) / ψ j ∈ Icc 0 B := by
      intro j
      have hn0 : (0 : ℝ) < ψ j := by exact_mod_cast (hP j).2.2
      refine ⟨div_nonneg (by exact_mod_cast (hkR j).2.2) hn0.le, le_trans ?_ (hB ⟨j, rfl⟩)⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hk2 j).le) hn0.le
    obtain ⟨s, -, ψ2, hψ2, hks⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 B) hbd
    set ν := ψ ∘ ψ2
    have hν : StrictMono ν := hψ.comp hψ2
    have hks' : Tendsto (fun j => (kf (ψ2 j) : ℝ) / ν j) atTop (𝓝 s) := hks
    -- the area of `k` is at least that of `I`
    have hIFTν := hν.tendsto_atTop.eventually hIFT
    have hFTk : ∀ᶠ j in atTop, FT (Xs (ν j)) (mOf (Xs (ν j)) (kf (ψ2 j))) (kf (ψ2 j)) ∧
        τ / 2 ≤ ((kf (ψ2 j) - mOf (Xs (ν j)) (kf (ψ2 j)) : ℤ) : ℝ) / ν j := by
      filter_upwards [hIFTν] with j hj
      refine ⟨(hkR (ψ2 j)).1.ft, le_trans hj.2 ?_⟩
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      have hm : mOf (Xs (ν j)) (I (ν j)) = (Ip (ν j)).1 := mOf_eq hj.1.2
      have := chain_area (hP (ψ2 j)).2.1.1.1.2 (hkR (ψ2 j)) (hk1 (ψ2 j)).le
      rw [show (ν j) = ψ (ψ2 j) from rfl] at hm
      rw [hm] at this
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) hn0.le
    obtain ⟨hsc, hsv, -⟩ := G.seqk hν (by linarith [hτR.2.2] : (0 : ℝ) < τ / 2) hFTk hks'
    -- limits
    have hIν := hIlim.comp hν.tendsto_atTop
    have hIvν := hIv.comp hν.tendsto_atTop
    have hQν := hQlim.comp hν.tendsto_atTop
    have hsτ : τ ≤ s := le_of_tendsto_of_tendsto' hIν hks' (fun j => by
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hk1 (ψ2 j)).le) hn0.le)
    have hsσ : s ≤ σ := le_of_tendsto_of_tendsto' hks' hQν (fun j => by
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hk2 (ψ2 j)).le) hn0.le)
    have hvs : vZ Z s ≤ vZ Z τ := le_of_tendsto_of_tendsto hsv hIvν (by
      filter_upwards [hν.tendsto_atTop.eventually hIev] with j hj
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      refine div_le_div_of_nonneg_right ?_ hn0.le
      have h1 := chain_nested (hP (ψ2 j)).2.1.1.1.2 (hkR (ψ2 j)) (hk1 (ψ2 j))
      have h2 : mOf (Xs (ψ (ψ2 j))) (I (ψ (ψ2 j))) = (Ip (ψ (ψ2 j))).1 := mOf_eq hj.1.1.2
      rw [h2] at h1
      exact_mod_cast h1.le)
    -- `k` is not inside `n(α, β)`
    have hout : vZ Z s ≤ α ∨ (β : ℝ) ≤ s := by
      by_contra hno
      push Not at hno
      have e1 := hsv.eventually (lt_mem_nhds hno.1)
      have e2 := hks'.eventually (gt_mem_nhds hno.2)
      obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and (hν.tendsto_atTop.eventually hIev))).exists
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      rw [lt_div_iff₀ hn0] at hj1
      rw [div_lt_iff₀ hn0] at hj2
      apply hj3.1.2.2
      refine ⟨mOf (Xs (ν j)) (kf (ψ2 j)), kf (ψ2 j), (hkR (ψ2 j)).1.ft, ⟨by linarith, by linarith⟩,
        ?_, hk1 (ψ2 j)⟩
      have := chain_nested (hP (ψ2 j)).2.1.1.1.2 (hkR (ψ2 j)) (hk1 (ψ2 j))
      have h2 : mOf (Xs (ψ (ψ2 j))) (I (ψ (ψ2 j))) = (Ip (ψ (ψ2 j))).1 := mOf_eq hj3.1.1.2
      rw [h2] at this
      exact this
    have hsR : RootC Z s := ⟨hsc, by linarith [hτR.2.1], by linarith [hτR.2.2]⟩
    have hsne : s ≠ τ := by
      rintro rfl
      rcases hout with h | h
      · linarith
      · linarith
    have hsσ' : s = σ := le_antisymm hsσ (hpred s hsR (lt_of_le_of_ne hsτ (Ne.symm hsne)))
    -- the area of `k` is below `rn − 1`
    have harea : ∀ j, ((kf (ψ2 j) - mOf (Xs (ν j)) (kf (ψ2 j)) : ℤ) : ℝ) / ν j < r := by
      intro j
      have hn0 : (0 : ℝ) < ν j := by exact_mod_cast (hP (ψ2 j)).2.2
      have hnot : kf (ψ2 j) ∉ PS.Iset (ν j) (Xs (ν j)) 0 r := fun hmem =>
        absurd ((hP (ψ2 j)).2.1.2.2 hmem) (not_le.2 (hk2 (ψ2 j)))
      rw [div_lt_iff₀ hn0]
      by_contra hge
      push Not at hge
      apply hnot
      refine ⟨by simp only [zero_mul]; exact_mod_cast (hkR (ψ2 j)).2.2, (hkR (ψ2 j)).1.1,
        mOf (Xs (ν j)) (kf (ψ2 j)), (Sheffield.Proved.AM.phi_of_isMatch (hkR (ψ2 j)).1.match).2,
        by linarith⟩
    have hlim : Tendsto (fun j => ((kf (ψ2 j) - mOf (Xs (ν j)) (kf (ψ2 j)) : ℤ) : ℝ) / ν j)
        atTop (𝓝 (s - vZ Z s)) := by
      refine (hks'.sub hsv).congr fun j => ?_
      push_cast; ring
    have := le_of_tendsto' hlim (fun j => (harea j).le)
    rw [hsσ'] at this
    linarith
  refine ⟨I, Q, ⟨?_, hIlim, ?_, hQlim, ?_⟩⟩
  · filter_upwards [hI0, hQ0, hIQ, hnext, hIdir, hQdir, hIev] with n h1 h2 h3 h4 h5 h6 h7
    have hmI : mOf (Xs n) (I n) = (Ip n).1 := mOf_eq h7.1.1.2
    have hfI : fdir (Xs n) (I n) = bdir Z τ := by simp only [fdir, hmI]; exact h5
    have hfQ : fdir (Xs n) (Q n) = bdir Z σ := h6
    refine ⟨⟨h1, Q n, ⟨h2, h3, h4⟩, ?_⟩, ⟨h2, h3, h4⟩, hfI, hfQ⟩
    rw [hfI, hfQ]
    exact (bdir_ne G.cont G.reg hτR.1 hσR.1 hdir).symm
  · refine hIv.congr' ?_
    filter_upwards [hIev] with n hn
    rw [mOf_eq hn.1.1.2]
    rfl
  · exact hQv

end LP
end GMS
