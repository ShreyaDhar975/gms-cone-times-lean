import GMSConeTimes.LoopBubble

/-!
# §2.4: Lemma `prop-bubble-sum`

* `Good.hasSum_maxC`: the lengths `t − v(t)` of the maximal cone times in `(v(σ), σ)` sum to
  `σ − v(σ)`. The intervals are disjoint, and by `Imported.LoopRegular.cover` they cover
  `(v(σ), σ)` up to a null set. This is the identity
  `σⱼ − v(σⱼ) − Σ_{Tⱼ} = Σ_{Σⱼ}` of the proof of the theorem.
* `maxSet_area_le`: maximal `F`-times in a window have disjoint excursions, so their areas sum to
  at most the length of the window.
* **`Good.sum_conv`**: for any rule `P` selecting discrete maximal `F`-times and `Q` selecting
  continuum maximal cone times such that `P(Iₜⁿ) ↔ Q(t)` eventually, the normalized area sum over
  `P` converges to the length sum over `Q`. With `P`, `Q` the classifications of
  Lemma `prop-extra-bubbles-discrete` this is `prop-bubble-sum` (for the whole window
  `(θ̃ⁿ, θⁿ)`, the case used in the proof of the theorem).

  The proof is a sandwich. Below: the finitely many approximants of a finite set `F` of large
  cone times. Above: those, plus all the remaining area in the window, which tends to
  `σ − v(σ) − Σ_F (t − v(t))`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-- The lengths of the maximal cone times in `(v(σ), σ)` sum to `σ − v(σ)`. -/
theorem Good.hasSum_maxC (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) :
    HasSum ((MaxC Z σ).indicator (fun t => t - vZ Z t)) (σ - vZ Z σ) := by
  classical
  set M := MaxC Z σ
  have hdisj' : ∀ t t' : M, t ≠ t' →
      Disjoint (Ioo (vZ Z t) (t : ℝ)) (Ioo (vZ Z t') (t' : ℝ)) := by
    intro t t' hne
    have hne' : (t : ℝ) ≠ t' := fun h => hne (Subtype.ext h)
    rcases maxC_disjoint G.cont G.reg G.dv t.2 t'.2 hne' with h | h
    · exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
    · exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]
  -- countability
  have hq : ∀ t : M, ∃ q : ℚ, vZ Z t < q ∧ (q : ℝ) < t := fun t =>
    exists_rat_btwn (vZ_lt' G.reg t.2.1)
  choose q hq1 hq2 using hq
  have hinj : Function.Injective q := by
    intro t t' e
    by_contra hne
    exact Set.disjoint_left.1 (hdisj' t t' hne) ⟨hq1 t, hq2 t⟩ (by rw [e]; exact ⟨hq1 t', hq2 t'⟩)
  haveI : Countable M := hinj.countable
  set U := ⋃ t : M, Ioo (vZ Z t) (t : ℝ)
  have hU : volume U = ∑' t : M, ENNReal.ofReal ((t : ℝ) - vZ Z t) := by
    rw [measure_iUnion (fun t t' hne => hdisj' t t' hne) (fun _ => measurableSet_Ioo)]
    congr 1; ext t; rw [Real.volume_Ioo]
  have hsub : U ⊆ Ioo (vZ Z σ) σ := iUnion_subset fun t x hx => by
    have := maxC_sub G.reg t.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnull : volume (Ioo (vZ Z σ) σ \ U) = 0 := by
    have h := G.cover σ hs
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
    refine measure_mono_null (fun x hx => ?_) h
    simp only [mem_setOf_eq, not_forall, not_exists]
    refine ⟨hx.1, fun t ht => hx.2 (mem_iUnion.2 ⟨⟨t, ht.1⟩, ht.2⟩)⟩
  have heq : volume U = ENNReal.ofReal (σ - vZ Z σ) := by
    rw [← Real.volume_Ioo]
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (Ioo (vZ Z σ) σ) ≤ volume (U ∪ (Ioo (vZ Z σ) σ \ U)) :=
          measure_mono (fun x hx => by by_cases h : x ∈ U; exacts [Or.inl h, Or.inr ⟨hx, h⟩])
      _ ≤ volume U + volume (Ioo (vZ Z σ) σ \ U) := measure_union_le _ _
      _ = volume U := by rw [hnull, add_zero]
  have hnn : ∀ t : M, 0 ≤ (t : ℝ) - vZ Z t := fun t => (sub_pos.2 (vZ_lt' G.reg t.2.1)).le
  set g : M → ℝ≥0 := fun t => ⟨(t : ℝ) - vZ Z t, hnn t⟩
  have hg : ∑' t, (g t : ℝ≥0∞) = ENNReal.ofReal (σ - vZ Z σ) := by
    rw [← heq, hU]
    congr 1; ext t
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (hnn t)]
    rfl
  have hsum : Summable g :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by rw [hg]; exact ENNReal.ofReal_ne_top)
  have hσ0 : 0 ≤ σ - vZ Z σ := (sub_pos.2 (vZ_lt' G.reg hs.1.1)).le
  have h3 : ((tsum g : ℝ≥0) : ℝ) = σ - vZ Z σ := by
    have h2 : ((tsum g : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (σ - vZ Z σ) := by
      rw [ENNReal.coe_tsum hsum, hg]
    have := congrArg ENNReal.toReal h2
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hσ0] at this
  have h4 : HasSum (fun t : M => (t : ℝ) - vZ Z t) (σ - vZ Z σ) := by
    rw [← h3]; exact NNReal.hasSum_coe.2 hsum.hasSum
  exact hasSum_subtype_iff_indicator.1 h4

/-- Maximal `F`-times in a window have disjoint excursions. -/
lemma maxSet_area_le {X : Seq} {a b : ℤ} (hab : a ≤ b) (s : Finset ℤ)
    (hs : ∀ i ∈ s, IsMaxD X a b i) : ∑ i ∈ s, (i - mOf X i) ≤ b - a := by
  classical
  have hdisj : (s : Set ℤ).PairwiseDisjoint (fun i => Finset.Ico (mOf X i) i) := by
    intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico] at hx hx'
    rcases maxD_disjoint (hs i hi) (hs i' hi') hne with h | h <;> omega
  have hsub : s.biUnion (fun i => Finset.Ico (mOf X i) i) ⊆ Finset.Ico a b := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_Ico] at hx ⊢
    obtain ⟨i, hi, h1, h2⟩ := hx
    have := (hs i hi).2.1; have := (hs i hi).2.2.1; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Int.card_Ico] at hc
  have h2 : ((∑ i ∈ s, (Finset.Ico (mOf X i) i).card : ℕ) : ℤ) = ∑ i ∈ s, (i - mOf X i) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Int.card_Ico]; have := (hs i hi).1.lt; omega
  have : ((∑ i ∈ s, (Finset.Ico (mOf X i) i).card : ℕ) : ℤ) ≤ ((b - a).toNat : ℤ) := by
    exact_mod_cast hc
  rw [h2, Int.toNat_of_nonneg (by omega)] at this
  exact this

lemma ev_abs_lt {ι : Type*} {l : Filter ι} {u : ι → ℝ} {a ε : ℝ} (h : Tendsto u l (𝓝 a))
    (hε : 0 < ε) : ∀ᶠ x in l, |u x - a| < ε := by
  have := Metric.tendsto_nhds.1 h ε hε
  simpa [Real.dist_eq] using this

open scoped Classical in
/-- The maximal `F`-times in `(θ̃ⁿ, θⁿ)`. -/
def maxS (Xs : ℕ → Seq) (θ : ℕ → ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.Ioo (mOf (Xs n) (θ n)) (θ n)).filter (fun i => IsMaxD (Xs n) (mOf (Xs n) (θ n)) (θ n) i)

lemma mem_maxS {θ : ℕ → ℤ} {n : ℕ} {i : ℤ} :
    i ∈ maxS Xs θ n ↔ IsMaxD (Xs n) (mOf (Xs n) (θ n)) (θ n) i := by
  classical
  simp only [maxS, Finset.mem_filter, Finset.mem_Ioo, and_iff_right_iff_imp]
  intro h
  exact ⟨h.2.1.trans h.1.lt, h.2.2.1⟩

set_option maxHeartbeats 4000000 in
open scoped Classical in
/-- **Convergence of area sums** (Lemma `prop-bubble-sum`, for the whole window). -/
theorem Good.sum_conv (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ι θ : ℕ → ℤ}
    (S : SwitchApprox Z Xs (predC Z σ) σ ι θ) (It : ℝ → ℕ → ℤ)
    (hIt : ∀ t ∈ MaxC Z σ, MaxApprox Z Xs θ t (It t)) (P : ℕ → ℤ → Prop) (Q : ℝ → Prop)
    (hPQ : ∀ t ∈ MaxC Z σ, ∀ᶠ n in atTop, (P n (It t n) ↔ Q t)) :
    Tendsto (fun n => ∑ i ∈ (maxS Xs θ n).filter (P n), ((i - mOf (Xs n) i : ℤ) : ℝ) / n) atTop
      (𝓝 (∑' t, {t | t ∈ MaxC Z σ ∧ Q t}.indicator (fun t => t - vZ Z t) t)) := by
  set f := (MaxC Z σ).indicator (fun t => t - vZ Z t)
  set g := {t | t ∈ MaxC Z σ ∧ Q t}.indicator (fun t => t - vZ Z t)
  set T := σ - vZ Z σ
  have hf : HasSum f T := G.hasSum_maxC hs
  have hlen0 : ∀ t ∈ MaxC Z σ, 0 ≤ t - vZ Z t := fun t ht => (sub_pos.2 (vZ_lt' G.reg ht.1)).le
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    simp only [g]
    by_cases h : t ∈ {t | t ∈ MaxC Z σ ∧ Q t}
    · rw [Set.indicator_of_mem h]; exact hlen0 t h.1
    · rw [Set.indicator_of_notMem h]
  have hgf : ∀ t, g t ≤ f t := fun t => by
    simp only [g, f]
    by_cases h : t ∈ {t | t ∈ MaxC Z σ ∧ Q t}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
    · rw [Set.indicator_of_notMem h]
      by_cases h' : t ∈ MaxC Z σ
      · rw [Set.indicator_of_mem h']; exact hlen0 t h'
      · rw [Set.indicator_of_notMem h']
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 hgf hf.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := ε / 6 with he_def
  have he : 0 < e := by positivity
  -- a finite set carrying all but `e` of the total length
  have hfT : Tendsto (fun s : Finset ℝ => ∑ t ∈ s, f t) atTop (𝓝 T) := hf
  obtain ⟨s0, hs0⟩ := (ev_abs_lt hfT he).exists
  set F := s0.filter (· ∈ MaxC Z σ)
  have hFM : ∀ t ∈ F, t ∈ MaxC Z σ := fun t ht => (Finset.mem_filter.1 ht).2
  have hFs : ∑ t ∈ F, f t = ∑ t ∈ s0, f t :=
    Finset.sum_filter_of_ne fun t _ h => by
      by_contra hm; exact h (by simp only [f]; exact Set.indicator_of_notMem hm _)
  have htail_f : ∑' t : ↑(↑F : Set ℝ)ᶜ, f t = T - ∑ t ∈ F, f t := by
    have := hf.summable.sum_add_tsum_compl (s := F); rw [hf.tsum_eq] at this; linarith
  have htail_g : ∑' t : ↑(↑F : Set ℝ)ᶜ, g t ≤ ∑' t : ↑(↑F : Set ℝ)ᶜ, f t :=
    Summable.tsum_le_tsum (fun t => hgf t) (hgs.subtype _) (hf.summable.subtype _)
  have hL : ∑' t, g t = ∑ t ∈ F, g t + ∑' t : ↑(↑F : Set ℝ)ᶜ, g t :=
    (hgs.sum_add_tsum_compl (s := F)).symm
  have htail_g0 : 0 ≤ ∑' t : ↑(↑F : Set ℝ)ᶜ, g t := tsum_nonneg fun t => hg0 t
  have hFg : ∑ t ∈ F, g t = ∑ t ∈ F.filter Q, (t - vZ Z t) := by
    have e : ∑ t ∈ F.filter Q, (t - vZ Z t) = ∑ t ∈ F, if Q t then (t - vZ Z t) else 0 :=
      Finset.sum_filter _ _
    rw [e]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [g]
    by_cases hq : Q t
    · rw [if_pos hq, Set.indicator_of_mem (show t ∈ {t | t ∈ MaxC Z σ ∧ Q t} from ⟨hFM t ht, hq⟩)]
    · rw [if_neg hq, Set.indicator_of_notMem
        (show t ∉ {t | t ∈ MaxC Z σ ∧ Q t} from fun h => hq h.2)]
  have hFf : ∑ t ∈ F, f t = ∑ t ∈ F, (t - vZ Z t) :=
    Finset.sum_congr rfl fun t ht => by simp only [f]; exact Set.indicator_of_mem (hFM t ht) _
  set N : ℝ := F.card + 1
  have hN : 0 < N := by positivity
  -- eventual facts about the approximants
  have hev1 : ∀ᶠ n in atTop, ∀ t ∈ F, It t n ∈ maxS Xs θ n ∧ (P n (It t n) ↔ Q t) ∧
      |((It t n - mOf (Xs n) (It t n) : ℤ) : ℝ) / n - (t - vZ Z t)| < e / N := by
    rw [Filter.eventually_all_finset]
    intro t ht
    have M := hIt t (hFM t ht)
    filter_upwards [M.ev, hPQ t (hFM t ht), ev_abs_lt (area_tendsto M.lim M.limm) (div_pos he hN)]
      with n h1 h2 h3
    exact ⟨mem_maxS.2 h1, h2, h3⟩
  have hev2 : ∀ᶠ n in atTop, ∀ p ∈ F ×ˢ F, p.1 ≠ p.2 → It p.1 n ≠ It p.2 n := by
    rw [Filter.eventually_all_finset]
    intro p hp
    by_cases hne : p.1 = p.2
    · exact Eventually.of_forall fun n h => absurd hne h
    · have M1 := hIt p.1 (hFM _ (Finset.mem_product.1 hp).1)
      have M2 := hIt p.2 (hFM _ (Finset.mem_product.1 hp).2)
      have := (M1.lim.sub M2.lim).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hne))
      filter_upwards [this] with n hn _ e'
      apply hn; simp only [e', sub_self]
  have hev3 : ∀ᶠ n in atTop, |((θ n - mOf (Xs n) (θ n) : ℤ) : ℝ) / n - T| < e := by
    exact ev_abs_lt (area_tendsto S.limQ S.limQm) he
  have hev4 : ∀ᶠ n in atTop, mOf (Xs n) (θ n) ≤ θ n := by
    filter_upwards [S.ev] with n hn; exact hn.2.1.1.1.lt.le
  filter_upwards [hev1, hev2, hev3, hev4, eventually_ge_atTop 1] with n h1 h2 h3 h4 hn1
  have hn0 := nat_pos_of_ge hn1
  rw [Real.dist_eq]
  set Mn := maxS Xs θ n
  set a : ℤ → ℝ := fun i => ((i - mOf (Xs n) i : ℤ) : ℝ) / n
  have ha0 : ∀ i ∈ Mn, 0 ≤ a i := fun i hi => by
    have := (mem_maxS.1 hi).1.lt
    exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ i - mOf (Xs n) i by omega)) hn0.le
  set Im := F.image (fun t => It t n)
  have hinj : Set.InjOn (fun t => It t n) (F : Set ℝ) := fun t ht t' ht' e' => by
    by_contra hne
    exact h2 (t, t') (Finset.mem_product.2 ⟨ht, ht'⟩) hne e'
  have hImM : Im ⊆ Mn := fun i hi => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi; exact (h1 t ht).1
  -- the total area bound
  have htot : ∑ i ∈ Mn, a i ≤ ((θ n - mOf (Xs n) (θ n) : ℤ) : ℝ) / n := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have := maxSet_area_le h4 Mn (fun i hi => mem_maxS.1 hi)
    push_cast at this ⊢
    exact_mod_cast this
  -- the image part
  have hImP : ∑ i ∈ Im.filter (P n), a i = ∑ t ∈ F.filter Q, a (It t n) := by
    rw [Finset.filter_image, Finset.sum_image (fun t ht t' ht' => hinj
      (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht').1)]
    refine Finset.sum_congr (Finset.filter_congr fun t ht => (h1 t ht).2.1) fun _ _ => rfl
  have hIm : ∑ i ∈ Im, a i = ∑ t ∈ F, a (It t n) := Finset.sum_image hinj
  have happ : ∀ (F' : Finset ℝ), F' ⊆ F →
      |∑ t ∈ F', a (It t n) - ∑ t ∈ F', (t - vZ Z t)| ≤ e := by
    intro F' hF'
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ F', |a (It t n) - (t - vZ Z t)| ≤ ∑ t ∈ F', e / N :=
          Finset.sum_le_sum fun t ht => (h1 t (hF' ht)).2.2.le
      _ = F'.card * (e / N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ e := by
          rw [mul_div_assoc', div_le_iff₀ hN]
          have : (F'.card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_le_card hF'
          nlinarith
  have hA1 := happ (F.filter Q) (Finset.filter_subset _ _)
  have hA2 := happ F le_rfl
  -- the discrete sum
  set D := ∑ i ∈ Mn.filter (P n), a i
  have hlow : ∑ i ∈ Im.filter (P n), a i ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hImM)
      fun i hi _ => ha0 i (Finset.mem_filter.1 hi).1
  have hup : D ≤ ∑ i ∈ Im.filter (P n), a i + (∑ i ∈ Mn, a i - ∑ i ∈ Im, a i) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Mn.filter (P n)) (· ∈ Im) a
    have e1 : (Mn.filter (P n)).filter (· ∈ Im) = Im.filter (P n) := by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h', h⟩, fun ⟨h', h⟩ => ⟨⟨hImM h', h⟩, h'⟩⟩
    have e2 : ∑ i ∈ (Mn.filter (P n)).filter (· ∉ Im), a i ≤ ∑ i ∈ Mn \ Im, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hi ⊢; exact ⟨hi.1.1, hi.2⟩)
        (fun i hi _ => ha0 i (Finset.mem_sdiff.1 hi).1)
    have e3 := Finset.sum_sdiff hImM (f := a)
    rw [e1] at hsplit
    linarith
  rw [hImP] at hlow hup
  rw [hIm] at hup
  have hT : ∑ t ∈ F, f t = ∑ t ∈ s0, f t := hFs
  rw [hL, hFg]
  rw [abs_lt]
  have hcl1 := (abs_le.1 hA1)
  have hcl2 := (abs_le.1 hA2)
  have hcl3 := abs_lt.1 h3
  have hcl4 := abs_lt.1 hs0
  rw [← hFs, hFf] at hcl4
  rw [hFf] at htail_f
  constructor <;> nlinarith [htail_g, htail_f, htail_g0]

end LP
end GMS
