import GMSConeTimes.LoopInner

/-!
# §2.4: the index shift `bⁿ` (Lemmas `prop-inner-conv`, `prop-outer-conv`)

* `Good.no_switch_between`: eventually no switch time lies strictly between the switch times
  approximating `τⱼ` and `τⱼ₊₁`.
* `cnt X i`: the number of switch times in `[0, i)`, so that `ι_{cnt X i} = i` for a switch
  time `i`.
* **`Good.inner_outer`**: for the paper's ordered run starts `σ : ℤ → ℝ`, there is `bⁿ` such that
  for each `j`, the switch time `ι_{j+bⁿ}` and its successor `θ_{j+bⁿ}` approximate `τⱼ` and
  `σⱼ`. This contains Lemma `prop-inner-conv` (`ι_{j+bⁿ}/n → τⱼ`) and Lemma `prop-outer-conv`
  (`θ_{j+bⁿ}/n → σⱼ`), with also `θ̃_{j+bⁿ}/n → v(σⱼ)`.

FAITHFULNESS: `bⁿ` is the number of switch times in `[0, ι)` for the switch time `ι`
approximating `τ₀`. The paper's `bⁿ` (the least `j` with `τⱼⁿ ≥ (τ₀ + τ₋₁)/2`) differs from it
by an eventually constant amount, and only its existence is claimed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-- An enumeration of the run starts, as in §1.3. -/
structure StartEnum (Z : ℝ → ℝ × ℝ) (σ : ℤ → ℝ) : Prop where
  mono : StrictMono σ
  start : ∀ j, IsStart Z (σ j)
  onto : ∀ s, IsStart Z s → ∃ j, σ j = s

lemma left_iff_of_bdir_ne {s t : ℝ} (h : bdir Z s ≠ bdir Z t) :
    IsLeftConeTime Z s ↔ ¬ IsLeftConeTime Z t := by
  unfold bdir at h
  by_cases hs : IsLeftConeTime Z s <;> by_cases ht : IsLeftConeTime Z t <;> simp_all

lemma StartEnum.pred_ge {σ : ℤ → ℝ} (E : StartEnum Z σ) (j : ℤ) : σ j ≤ predC Z (σ (j + 1)) := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := (E.start (j + 1)).pred
  by_contra h
  push Not at h
  have := h2 (σ j) (E.start j).1 h
  exact absurd (E.mono (show j < j + 1 by omega)) (not_lt.2 this)

lemma area_tendsto {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t v : ℝ}
    (h1 : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t))
    (h2 : Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 v)) :
    Tendsto (fun k => ((ik k - mk k : ℤ) : ℝ) / nk k) atTop (𝓝 (t - v)) :=
  (h1.sub h2).congr fun k => by push_cast; ring

set_option maxHeartbeats 2000000 in
theorem Good.no_switch_between (G : Good Z Xs) {σ : ℤ → ℝ} (E : StartEnum Z σ) {j : ℤ}
    {I Q I' Q' : ℕ → ℤ} (S : SwitchApprox Z Xs (predC Z (σ j)) (σ j) I Q)
    (S' : SwitchApprox Z Xs (predC Z (σ (j + 1))) (σ (j + 1)) I' Q') :
    ∀ᶠ n in atTop, ∀ w, IsSwitchD (Xs n) w → I n < w → w < I' n → False := by
  classical
  have hσR := (E.start j).1
  have hτ'R := (E.start (j + 1)).pred.1.1
  have hge := E.pred_ge j
  have hδ : 0 < (σ j - vZ Z (σ j)) / 2 := by linarith [hσR.2.1, hσR.2.2]
  have hQa := area_tendsto S.limQ S.limQm
  have hQbig : ∀ᶠ n in atTop, (σ j - vZ Z (σ j)) / 2 ≤
      ((Q n - mOf (Xs n) (Q n) : ℤ) : ℝ) / n :=
    hQa.eventually (le_mem_nhds (by linarith))
  by_contra hfr
  rw [not_eventually] at hfr
  have hfr' := hfr.and_eventually ((((S.ev.and S'.ev).and hQbig).and (eventually_ge_atTop 1)))
  obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hfr'
  have hP' : ∀ i, ∃ w w', IsSwitchD (Xs (ψ i)) w ∧ I (ψ i) < w ∧ w < I' (ψ i) ∧
      IsNextD (Xs (ψ i)) w w' ∧ fdir (Xs (ψ i)) w' ≠ fdir (Xs (ψ i)) w := by
    intro i
    obtain ⟨hno, -⟩ := hP i
    have hno' : ∃ w, IsSwitchD (Xs (ψ i)) w ∧ I (ψ i) < w ∧ w < I' (ψ i) := by
      by_contra hc
      exact hno fun w h1 h2 h3 => hc ⟨w, h1, h2, h3⟩
    obtain ⟨w, hw, h1, h2⟩ := hno'
    obtain ⟨-, w', hw', hd⟩ := id hw
    exact ⟨w, w', hw, h1, h2, hw', hd⟩
  choose wf wf' hsw hw1 hw2 hnx hdf using hP'
  -- the basic inequalities
  have hQw : ∀ i, Q (ψ i) ≤ wf i := fun i =>
    (hP i).2.1.1.1.2.1.2.2 (wf i) (hsw i).1 (hw1 i)
  have hw'I : ∀ i, wf' i ≤ I' (ψ i) := fun i =>
    (hnx i).2.2 (I' (ψ i)) (hP i).2.1.1.2.1.1 (hw2 i)
  have hn0 : ∀ i, (0 : ℝ) < ψ i := fun i => by exact_mod_cast (hP i).2.2
  -- boundedness
  obtain ⟨B, hB⟩ := (S'.limI.comp hψ.tendsto_atTop).bddAbove_range
  have hbd : ∀ i, (((wf i : ℝ) / ψ i), ((wf' i : ℝ) / ψ i)) ∈ Icc 0 B ×ˢ Icc 0 B := by
    intro i
    have h1 : (0 : ℝ) ≤ wf i := by exact_mod_cast (hsw i).1.2.2
    have h2 : (0 : ℝ) ≤ wf' i := by exact_mod_cast (hnx i).1.2.2
    have h3 : (wf i : ℝ) ≤ I' (ψ i) := by exact_mod_cast (hw2 i).le
    have h4 : (wf' i : ℝ) ≤ I' (ψ i) := by exact_mod_cast hw'I i
    have hBi := hB ⟨i, rfl⟩
    simp only [Function.comp_apply] at hBi
    refine ⟨⟨div_nonneg h1 (hn0 i).le, le_trans ?_ hBi⟩, ⟨div_nonneg h2 (hn0 i).le, le_trans ?_ hBi⟩⟩
    · exact div_le_div_of_nonneg_right h3 (hn0 i).le
    · exact div_le_div_of_nonneg_right h4 (hn0 i).le
  obtain ⟨⟨s1, s2⟩, -, ψ2, hψ2, hlim⟩ := tendsto_subseq_of_bounded
    ((Metric.isBounded_Icc 0 B).prod (Metric.isBounded_Icc 0 B)) hbd
  have hl1 : Tendsto (fun i => (wf (ψ2 i) : ℝ) / ψ (ψ2 i)) atTop (𝓝 s1) :=
    (continuous_fst.tendsto _).comp hlim
  have hl2 : Tendsto (fun i => (wf' (ψ2 i) : ℝ) / ψ (ψ2 i)) atTop (𝓝 s2) :=
    (continuous_snd.tendsto _).comp hlim
  have hν : StrictMono (fun i => ψ (ψ2 i)) := hψ.comp hψ2
  -- macroscopic data
  have hbig : ∀ i, (σ j - vZ Z (σ j)) / 2 ≤
      ((Q (ψ i) - mOf (Xs (ψ i)) (Q (ψ i)) : ℤ) : ℝ) / ψ i := fun i => (hP i).2.1.2
  have hQR : ∀ i, Q (ψ i) ∈ RootD (Xs (ψ i)) := fun i => (hP i).2.1.1.1.2.1.1
  have hFT1 : ∀ᶠ i in atTop, FT (Xs (ψ (ψ2 i))) (mOf (Xs (ψ (ψ2 i))) (wf (ψ2 i))) (wf (ψ2 i)) ∧
      (σ j - vZ Z (σ j)) / 2 ≤
        ((wf (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (wf (ψ2 i)) : ℤ) : ℝ) / ψ (ψ2 i) :=
    Eventually.of_forall fun i => by
      have ha := chain_area (hQR (ψ2 i)) (hsw (ψ2 i)).1 (hQw (ψ2 i))
      have ha' : ((Q (ψ (ψ2 i)) - mOf (Xs (ψ (ψ2 i))) (Q (ψ (ψ2 i))) : ℤ) : ℝ) ≤
          ((wf (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (wf (ψ2 i)) : ℤ) : ℝ) := by exact_mod_cast ha
      exact ⟨(hsw (ψ2 i)).1.1.ft, (hbig (ψ2 i)).trans
        (div_le_div_of_nonneg_right ha' (hn0 _).le)⟩
  have hFT2 : ∀ᶠ i in atTop, FT (Xs (ψ (ψ2 i))) (mOf (Xs (ψ (ψ2 i))) (wf' (ψ2 i))) (wf' (ψ2 i)) ∧
      (σ j - vZ Z (σ j)) / 2 ≤
        ((wf' (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (wf' (ψ2 i)) : ℤ) : ℝ) / ψ (ψ2 i) :=
    Eventually.of_forall fun i => by
      have ha := chain_area (hQR (ψ2 i)) (hnx (ψ2 i)).1 ((hQw (ψ2 i)).trans (hnx (ψ2 i)).2.1.le)
      have ha' : ((Q (ψ (ψ2 i)) - mOf (Xs (ψ (ψ2 i))) (Q (ψ (ψ2 i))) : ℤ) : ℝ) ≤
          ((wf' (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (wf' (ψ2 i)) : ℤ) : ℝ) := by exact_mod_cast ha
      exact ⟨(hnx (ψ2 i)).1.1.ft, (hbig (ψ2 i)).trans
        (div_le_div_of_nonneg_right ha' (hn0 _).le)⟩
  obtain ⟨hc1, hv1, hd1, -⟩ := G.seqk hν hδ hFT1 hl1
  obtain ⟨hc2, hv2, hd2, -⟩ := G.seqk hν hδ hFT2 hl2
  -- limits
  have hQν := S.limQ.comp hν.tendsto_atTop
  have hQmν := S.limQm.comp hν.tendsto_atTop
  have hI'ν := S'.limI.comp hν.tendsto_atTop
  have hs1σ : σ j ≤ s1 := le_of_tendsto_of_tendsto' hQν hl1 fun i =>
    div_le_div_of_nonneg_right (by exact_mod_cast hQw (ψ2 i)) (hn0 _).le
  have hs12 : s1 ≤ s2 := le_of_tendsto_of_tendsto' hl1 hl2 fun i =>
    div_le_div_of_nonneg_right (by exact_mod_cast (hnx (ψ2 i)).2.1.le) (hn0 _).le
  have hs2τ : s2 ≤ predC Z (σ (j + 1)) := le_of_tendsto_of_tendsto' hl2 hI'ν fun i =>
    div_le_div_of_nonneg_right (by exact_mod_cast hw'I (ψ2 i)) (hn0 _).le
  have hvs : ∀ (wk : ℕ → ℤ), (∀ i, wk i ∈ RootD (Xs (ψ (ψ2 i)))) →
      (∀ i, Q (ψ (ψ2 i)) ≤ wk i) → ∀ {s : ℝ},
      Tendsto (fun i => (mOf (Xs (ψ (ψ2 i))) (wk i) : ℝ) / ψ (ψ2 i)) atTop (𝓝 (vZ Z s)) →
      vZ Z s ≤ vZ Z (σ j) := by
    intro wk hwk hle s hs
    refine le_of_tendsto_of_tendsto' hs hQmν fun i => ?_
    refine div_le_div_of_nonneg_right ?_ (hn0 _).le
    rcases eq_or_lt_of_le (hle i) with e | e
    · rw [e]
    · exact_mod_cast (chain_nested (hQR (ψ2 i)) (hwk i) e).le
  have hv1' := hvs (fun i => wf (ψ2 i)) (fun i => (hsw (ψ2 i)).1) (fun i => hQw (ψ2 i)) hv1
  have hv2' := hvs (fun i => wf' (ψ2 i)) (fun i => (hnx (ψ2 i)).1)
    (fun i => (hQw (ψ2 i)).trans (hnx (ψ2 i)).2.1.le) hv2
  have hR1 : RootC Z s1 := ⟨hc1, by linarith [hσR.2.1], by linarith [hσR.2.2]⟩
  have hR2 : RootC Z s2 := ⟨hc2, by linarith [hσR.2.1], by linarith [hσR.2.2]⟩
  -- directions
  have hbd' : bdir Z s1 ≠ bdir Z s2 := by
    obtain ⟨i, h1, h2⟩ := (hd1.and hd2).exists
    intro e
    apply hdf (ψ2 i)
    simp only [fdir]
    rw [h1, h2, e]
  have hs12' : s1 < s2 := lt_of_le_of_ne hs12 (fun e => hbd' (by rw [e]))
  obtain ⟨σ', hσ', h1, h2⟩ := G.runs s1 s2 hR1 hR2 hs12' (left_iff_of_bdir_ne hbd')
  obtain ⟨j', rfl⟩ := E.onto σ' hσ'
  have hτ'σ' := (E.start (j + 1)).pred.1.2.1
  have a1 : j < j' := E.mono.lt_iff_lt.1 (by linarith)
  have a2 : j' < j + 1 := E.mono.lt_iff_lt.1 (by linarith)
  omega

/-! ### Counting switch times -/

open scoped Classical in
/-- The number of switch times in `[0, i)`. -/
def cnt (X : Seq) (i : ℤ) : ℕ := Nat.count (fun k : ℕ => IsSwitchD X k) i.toNat

lemma iotaD_cnt {X : Seq} {i : ℤ} (h : IsSwitchD X i) : iotaD X (cnt X i) = i := by
  classical
  have hi : 0 ≤ i := h.1.2.2
  have hp : (fun k : ℕ => IsSwitchD X k) i.toNat := by
    show IsSwitchD X ((i.toNat : ℕ) : ℤ); rw [Int.toNat_of_nonneg hi]; exact h
  unfold iotaD cnt
  rw [if_pos (by positivity), Int.toNat_natCast, Nat.nth_count hp, Int.toNat_of_nonneg hi]

lemma cnt_succ {X : Seq} {a b : ℤ} (ha : IsSwitchD X a) (hab : a < b)
    (hno : ∀ w, IsSwitchD X w → a < w → w < b → False) : cnt X b = cnt X a + 1 := by
  classical
  have ha0 : 0 ≤ a := ha.1.2.2
  have key : ∀ k : ℕ, a.toNat + 1 + k ≤ b.toNat →
      Nat.count (fun k : ℕ => IsSwitchD X k) (a.toNat + 1 + k) =
        Nat.count (fun k : ℕ => IsSwitchD X k) a.toNat + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [add_zero, Nat.count_succ, if_pos (by
        show IsSwitchD X ((a.toNat : ℕ) : ℤ); rw [Int.toNat_of_nonneg ha0]; exact ha)]
    | succ k ih =>
      intro hk
      rw [show a.toNat + 1 + (k + 1) = (a.toNat + 1 + k) + 1 by ring, Nat.count_succ,
        ih (by omega), if_neg]
      intro hw
      exact hno _ hw (by push_cast; omega) (by push_cast; omega)
  unfold cnt
  have := key (b.toNat - a.toNat - 1) (by omega)
  rwa [show a.toNat + 1 + (b.toNat - a.toNat - 1) = b.toNat by omega] at this

lemma IsNextD.unique {X : Seq} {i a b : ℤ} (ha : IsNextD X i a) (hb : IsNextD X i b) : a = b :=
  le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

lemma nextD_eq {X : Seq} {i a : ℤ} (h : IsNextD X i a) : nextD X i = a := by
  classical
  have hex : ∃ i', IsNextD X i i' := ⟨a, h⟩
  simp only [nextD, dif_pos hex]
  exact hex.choose_spec.unique h

/-! ### The index shift -/

theorem Good.inner_outer (G : Good Z Xs) {σ : ℤ → ℝ} (E : StartEnum Z σ) :
    ∃ b : ℕ → ℤ, ∀ j : ℤ, SwitchApprox Z Xs (predC Z (σ j)) (σ j)
      (fun n => iotaD (Xs n) (j + b n)) (fun n => thetaD (Xs n) (j + b n)) ∧
      ∀ᶠ n in atTop, (cnt (Xs n) (iotaD (Xs n) (j + b n)) : ℤ) = j + b n := by
  classical
  have hSA : ∀ j, ∃ I Q : ℕ → ℤ, SwitchApprox Z Xs (predC Z (σ j)) (σ j) I Q :=
    fun j => G.switch_approx (E.start j)
  choose I Q S using hSA
  -- consecutive switch times
  have hlt : ∀ j, ∀ᶠ n in atTop, I j n < I (j + 1) n := by
    intro j
    have hτ := (E.start j).pred.1.2.1
    have hge := E.pred_ge j
    have := ((S (j + 1)).limI.sub (S j).limI).eventually (lt_mem_nhds (show (0 : ℝ) <
      predC Z (σ (j + 1)) - predC Z (σ j) by linarith))
    filter_upwards [this, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (I j n : ℝ) / n < (I (j + 1) n : ℝ) / n := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hn0).1 this
  have hstep : ∀ j, ∀ᶠ n in atTop, cnt (Xs n) (I (j + 1) n) = cnt (Xs n) (I j n) + 1 := by
    intro j
    filter_upwards [(S j).ev, hlt j, G.no_switch_between E (S j) (S (j + 1))] with n h1 h2 h3
    exact cnt_succ h1.1 h2 h3
  set b : ℕ → ℤ := fun n => (cnt (Xs n) (I 0 n) : ℤ)
  have hidx : ∀ j : ℤ, ∀ᶠ n in atTop, (cnt (Xs n) (I j n) : ℤ) = j + b n := by
    intro j
    induction j using Int.induction_on with
    | zero => exact Eventually.of_forall fun n => by simp [b]
    | succ k ih =>
      filter_upwards [ih, hstep k] with n h1 h2
      push_cast [h2, h1]; ring
    | pred k ih =>
      filter_upwards [ih, hstep (-(k : ℤ) - 1)] with n h1 h2
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h2
      have : (cnt (Xs n) (I (-(k : ℤ)) n) : ℤ) = cnt (Xs n) (I (-(k : ℤ) - 1) n) + 1 := by
        exact_mod_cast h2
      linarith
  refine ⟨b, fun j => ?_⟩
  have hI : ∀ᶠ n in atTop, iotaD (Xs n) (j + b n) = I j n := by
    filter_upwards [hidx j, (S j).ev] with n h1 h2
    rw [← h1, iotaD_cnt h2.1]
  have hQ : ∀ᶠ n in atTop, thetaD (Xs n) (j + b n) = Q j n := by
    filter_upwards [hI, (S j).ev] with n h1 h2
    simp only [thetaD, h1]
    exact nextD_eq h2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hI, hQ, (S j).ev] with n h1 h2 h3
    rw [h1, h2]; exact h3
  · refine (S j).limI.congr' ?_
    filter_upwards [hI] with n h; rw [h]
  · refine (S j).limIm.congr' ?_
    filter_upwards [hI] with n h; rw [h]
  · refine (S j).limQ.congr' ?_
    filter_upwards [hQ] with n h; rw [h]
  · refine (S j).limQm.congr' ?_
    filter_upwards [hQ] with n h; rw [h]
  · filter_upwards [hI, hidx j] with n h1 h2
    rw [h1]; exact h2

end LP
end GMS
