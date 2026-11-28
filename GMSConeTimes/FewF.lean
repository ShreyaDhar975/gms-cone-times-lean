import GMSConeTimes.InfiniteF
import GMSConeTimes.RenewalFew

/-!
# Lemma `prop-few-F` (unconditional form), from the lower bound of `prop-X-asymp'`

**Lemma `prop-few-F`.** For `ν > μ'`, `P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν) = o^∞(n)`.

Paper's proof: the renewal times `K_m` (no burgers in `X(1,K_m)`) have i.i.d. gaps with
`P(K₁ > n) ≥ n^{−μ'+o(1)}` (from Lemma `prop-X-asymp'`), `N_F(X(1,·))` only increases at
renewal times, and Lemma `prop-few-renewal` applies.

Here we avoid constructing the i.i.d. gap variables (a strong Markov property at the `K_m`).
`IntervalEvents.measure_le_Mc` proves the needed bound
`P(at least m renewals in [1,n]) ≤ P(K₁ ≤ n)^m` directly by induction on `m`, splitting at the
first renewal. The analytic half of the proof of `few_renewal` (`RenewalFew.lean`) then goes
through verbatim (`IntervalEvents.few_renewals`). `count_flex_le_Mc` is the deterministic fact
that `N_F(X(1,·))` increases only at renewal times.

The conditional version (given `X(1,n')` has no burgers) is not formalized.
-/

open MeasureTheory ProbabilityTheory Filter Finset Real
open Sheffield Sheffield.Proved.IS

noncomputable section

namespace GMS.RW.IntervalEvents

open scoped Classical

variable {p : unitInterval} (E : IntervalEvents p)

/-- Number of renewals in `[1, n]` after position `a`. -/
def Mc (a n : ℕ) (X : Seq) : ℕ := ∑ k ∈ Finset.Icc 1 n, if X ∈ E.Ev a k then 1 else 0

/-- No renewal in `[1, n]`. -/
def noRen (n : ℕ) : Set Seq := ⋂ k ∈ Finset.Icc 1 n, (E.Ev 0 k)ᶜ

lemma measurableSet_noRen (n : ℕ) : MeasurableSet (E.noRen n) :=
  Finset.measurableSet_biInter _ fun k _ => (E.measurableSet_Ev 0 k).compl

lemma noRen_anti {n n' : ℕ} (h : n ≤ n') : E.noRen n' ⊆ E.noRen n := by
  intro X hX
  simp only [noRen, Set.mem_iInter] at hX ⊢
  intro k hk
  exact hX k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans h⟩)

lemma depOn_Mc (a n m : ℕ) : DepOn (E.D a n) {X | m ≤ E.Mc a n X} := by
  intro X X' h
  have : E.Mc a n X = E.Mc a n X' := by
    unfold Mc
    refine Finset.sum_congr rfl fun k hk => ?_
    have := E.dep a k X X' (fun i hi => h i (E.monoK a k n (Finset.mem_Icc.1 hk).2 hi))
    simp only [this]
  simp only [Set.mem_ofPred_eq, this]

lemma Mc_shift (a n : ℕ) (X : Seq) : E.Mc a n X = E.Mc 0 n (E.T a X) := by
  unfold Mc
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E.shift a k]; rfl

lemma measure_Mc (a n m : ℕ) : mu p {X | m ≤ E.Mc a n X} = mu p {X | m ≤ E.Mc 0 n X} := by
  have h : {X | m ≤ E.Mc a n X} = E.T a ⁻¹' {X | m ≤ E.Mc 0 n X} := by
    ext X; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E.Mc_shift a n X]
  rw [h]
  exact (E.mp a).measure_preimage (E.depOn_Mc 0 n m).measurableSet.nullMeasurableSet

/-- Splitting at the first renewal: `M_n ≤ 1 + (renewals in (i, n])`. -/
lemma Mc_le_of_first {X : Seq} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hX : X ∈ E.first i) :
    E.Mc 0 n X ≤ 1 + E.Mc i (n - i) X := by
  unfold Mc
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 i ∪ Finset.Icc (i + 1) n := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk hk'; simp only [Finset.mem_Icc] at hk hk'; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ Finset.Icc 1 i, (if X ∈ E.Ev 0 k then 1 else 0) ≤ 1 := by
    calc ∑ k ∈ Finset.Icc 1 i, (if X ∈ E.Ev 0 k then 1 else 0)
        ≤ ∑ k ∈ Finset.Icc 1 i, (if k = i then 1 else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Icc.1 hk
          by_cases hki : k = i
          · simp only [hki, if_true]; split_ifs <;> omega
          · have hlt : k < i := lt_of_le_of_ne hk'.2 hki
            have : X ∉ E.Ev 0 k := by
              have h2 := hX.2
              simp only [Set.mem_iInter, Finset.mem_Ico] at h2
              exact h2 k ⟨hk'.1, hlt⟩
            simp [this, hki]
      _ = 1 := by
          rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc, hi]
  have h2 : ∑ k ∈ Finset.Icc (i + 1) n, (if X ∈ E.Ev 0 k then 1 else 0) =
      ∑ j ∈ Finset.Icc 1 (n - i), (if X ∈ E.Ev i j then 1 else 0) := by
    have hmap : Finset.Icc (i + 1) n = (Finset.Icc 1 (n - i)).map (addLeftEmbedding i) := by
      rw [Finset.map_add_left_Icc]; congr 1; omega
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [addLeftEmbedding_apply]
    rw [show (X ∈ E.Ev 0 (i + j)) = (X ∈ E.Ev i j) from propext (E.concat X i j hX.1)]
  omega

/-- **`P(at least m renewals in [1,n]) ≤ P(K₁ ≤ n)^m`.** -/
theorem measure_le_Mc (m : ℕ) : ∀ n : ℕ,
    (mu p {X | m ≤ E.Mc 0 n X}).toReal ≤ (1 - (mu p (E.noRen n)).toReal) ^ m := by
  induction m with
  | zero =>
    intro n
    simp only [pow_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  | succ m ih =>
    intro n
    set g := 1 - (mu p (E.noRen n)).toReal
    have hg0 : 0 ≤ g := by
      have : (mu p (E.noRen n)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      simp only [g]; linarith
    -- covering by the first renewal
    have hcover : {X | m + 1 ≤ E.Mc 0 n X} ⊆
        ⋃ i ∈ Finset.Ico 1 (n + 1), E.first i ∩ {X | m ≤ E.Mc i (n - i) X} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX
      have hex : ∃ k ∈ Finset.Icc 1 n, X ∈ E.Ev 0 k := by
        by_contra hne
        push Not at hne
        have : E.Mc 0 n X = 0 := by
          unfold Mc; exact Finset.sum_eq_zero fun k hk => by simp [hne k hk]
        omega
      obtain ⟨k, hk, hXk⟩ := hex
      have hk' := Finset.mem_Icc.1 hk
      rw [E.Ev_eq_biUnion hk'.1] at hXk
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hXk
      obtain ⟨i, hi, hXi, -⟩ := hXk
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨i, ⟨hi.1, by omega⟩, hXi, ?_⟩
      have := E.Mc_le_of_first (n := n) hi.1 (by omega) hXi
      omega
    have hterm : ∀ i ∈ Finset.Ico 1 (n + 1),
        (mu p (E.first i ∩ {X | m ≤ E.Mc i (n - i) X})).toReal ≤ (mu p (E.first i)).toReal * g ^ m := by
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      rw [indep_inter p (E.disj i (n - i)) (E.dep_first i) (E.depOn_Mc i (n - i) m),
        ENNReal.toReal_mul, E.measure_Mc]
      refine mul_le_mul_of_nonneg_left ((ih (n - i)).trans ?_) ENNReal.toReal_nonneg
      refine pow_le_pow_left₀ ?_ ?_ m
      · have : (mu p (E.noRen (n - i))).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
        linarith
      · have : (mu p (E.noRen n)).toReal ≤ (mu p (E.noRen (n - i))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (E.noRen_anti (by omega)))
        simp only [g]; linarith
    have hsumf : ∑ i ∈ Finset.Ico 1 (n + 1), (mu p (E.first i)).toReal ≤ g := by
      have hdisj : (↑(Finset.Ico 1 (n + 1)) : Set ℕ).PairwiseDisjoint E.first := by
        intro i hi i' hi' hii'
        have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).1
        have h1' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi')).1
        rcases lt_or_gt_of_ne hii' with h | h
        · exact E.first_disjoint h1 h
        · exact (E.first_disjoint h1' h).symm
      have hU := measureReal_biUnion_finset (μ := mu p) hdisj (fun i _ => E.measurableSet_first i)
      simp only [measureReal_def] at hU
      rw [← hU]
      have hsub : (⋃ i ∈ Finset.Ico 1 (n + 1), E.first i) ⊆ (E.noRen n)ᶜ := by
        intro X hX hN
        simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hX
        obtain ⟨i, hi, hXi⟩ := hX
        simp only [noRen, Set.mem_iInter] at hN
        exact hN i (Finset.mem_Icc.2 ⟨hi.1, by omega⟩) hXi.1
      calc (mu p (⋃ i ∈ Finset.Ico 1 (n + 1), E.first i)).toReal
          ≤ (mu p (E.noRen n)ᶜ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ = g := by
            rw [measure_compl (E.measurableSet_noRen n) (measure_ne_top _ _), measure_univ,
              ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    calc (mu p {X | m + 1 ≤ E.Mc 0 n X}).toReal
        ≤ (mu p (⋃ i ∈ Finset.Ico 1 (n + 1), E.first i ∩ {X | m ≤ E.Mc i (n - i) X})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
      _ ≤ ∑ i ∈ Finset.Ico 1 (n + 1), (mu p (E.first i ∩ {X | m ≤ E.Mc i (n - i) X})).toReal := by
          simpa [measureReal_def] using measureReal_biUnion_finset_le (μ := mu p)
            (Finset.Ico 1 (n + 1)) (fun i => E.first i ∩ {X | m ≤ E.Mc i (n - i) X})
      _ ≤ ∑ i ∈ Finset.Ico 1 (n + 1), (mu p (E.first i)).toReal * g ^ m := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.Ico 1 (n + 1), (mu p (E.first i)).toReal) * g ^ m := (Finset.sum_mul _ _ _).symm
      _ ≤ g * g ^ m := mul_le_mul_of_nonneg_right hsumf (pow_nonneg hg0 m)
      _ = g ^ (m + 1) := by ring

/-- **Lemma `prop-few-renewal` for renewal events** (tail-hypothesis form, `α = 1 − β`): if
`P(K₁ > n) ≥ n^{−β+o(1)}` then for `ν > β`, `P(∃ i ≥ n, M_i ≥ i^ν) = o^∞(n)`. -/
theorem few_renewals (β ν : ℝ) (hβ : 0 ≤ β) (hν : β < ν)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-β - ε) ≤ (mu p (E.noRen n)).toReal)
    (k : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ E.Mc 0 i X} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  set ε := (ν - β) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β' := β + ε with hβ'
  have hδ0 : 0 < ν - β' := by rw [hβ', hε]; linarith
  obtain ⟨c, hc, hcP⟩ := hlow ε hε0
  obtain ⟨C, -, hC⟩ := GMS.Renewal.tsum_exp_rpow_le c (ν - β') hc hδ0 k
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨hsum, hbound⟩ := hC n hn
  have hEi : ∀ i : ℕ, 1 ≤ i →
      mu p {X | ⌈(i : ℝ) ^ ν⌉₊ ≤ E.Mc 0 i X} ≤ ENNReal.ofReal (exp (-(c * (i : ℝ) ^ (ν - β')))) := by
    intro i hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    set q := (mu p (E.noRen i)).toReal
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hq1 : q ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hcq : c * (i : ℝ) ^ (-β') ≤ q := by
      have := hcP i hi; rwa [show -β - ε = -β' by rw [hβ']; ring] at this
    set m := ⌈(i : ℝ) ^ ν⌉₊
    have hm : (i : ℝ) ^ ν ≤ m := Nat.le_ceil _
    have hreal := E.measure_le_Mc m i
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) _)]
    refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
    refine (GMS.Renewal.one_sub_pow_le_exp hq0 hq1 m).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    calc c * (i : ℝ) ^ (ν - β') = c * (i : ℝ) ^ (-β') * (i : ℝ) ^ ν := by
          rw [Real.rpow_sub hi0, Real.rpow_neg hi0.le]; field_simp
      _ ≤ q * m := by gcongr
      _ = m * q := by ring
  have hsub : {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ E.Mc 0 i X} ⊆
      ⋃ i : ℕ, (if n ≤ i then {X | ⌈(i : ℝ) ^ ν⌉₊ ≤ E.Mc 0 i X} else ∅) := by
    rintro X ⟨i, hi, h⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [if_pos hi]
    exact Nat.ceil_le.mpr h
  calc mu p {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ E.Mc 0 i X}
      ≤ ∑' i : ℕ, mu p (if n ≤ i then {X | ⌈(i : ℝ) ^ ν⌉₊ ≤ E.Mc 0 i X} else ∅) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (if n ≤ i then exp (-(c * (i : ℝ) ^ (ν - β'))) else 0) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        split_ifs with hi
        · exact hEi i (le_trans hn hi)
        · simp
    _ = ENNReal.ofReal (∑' i : ℕ, if n ≤ i then exp (-(c * (i : ℝ) ^ (ν - β'))) else 0) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by split_ifs <;> positivity) hsum).symm
    _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hbound

end GMS.RW.IntervalEvents

namespace GMS

open RW RW.IntervalEvents
open scoped Classical

lemma fill_cases (r : Reduced) (o : Demand) :
    (Reduced.fill r o = ⟨r.orders ++ [o], r.burgers⟩ ∧ extractLast o.fills r.burgers = none) ∨
      ∃ s' : List Burger, Reduced.fill r o = ⟨r.orders, s'⟩ := by
  unfold Reduced.fill
  rcases h : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨s', rfl⟩

lemma extractLast_flex_ne_none : ∀ l : List Burger, l ≠ [] → extractLast Demand.flex.fills l ≠ none
  | [], hl => absurd rfl hl
  | a :: l, _ => by
    simp only [extractLast]
    rcases h' : extractLast Demand.flex.fills l with _ | z
    · simp [Demand.fills]
    · simp

/-- One step can add an `F` to the order list only when it leaves no burgers. -/
lemma count_flex_step (r : Reduced) (x : Sym) :
    (Reduced.step r x).orders.count .flex ≤
      r.orders.count .flex + (if (Reduced.step r x).burgers = [] then 1 else 0) := by
  cases x with
  | burger b => simp [Reduced.step]
  | order b =>
    show (r.fill (.ord b)).orders.count .flex ≤
      r.orders.count .flex + (if (r.fill (.ord b)).burgers = [] then 1 else 0)
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp
  | flex =>
    show (r.fill .flex).orders.count .flex ≤
      r.orders.count .flex + (if (r.fill .flex).burgers = [] then 1 else 0)
    rcases fill_cases r .flex with ⟨hf, hnone⟩ | ⟨s', hf⟩
    · have hnil : r.burgers = [] := by
        by_contra hne; exact extractLast_flex_ne_none _ hne hnone
      rw [hf]; simp [hnil]
    · rw [hf]; simp

/-- `N_F(X(1,i)) ≤ M_i`: the number of `F`'s in `X(1,i)` is at most the number of renewal
times in `[1, i]`. -/
theorem count_flex_le_Mc (p : unitInterval) (X : Seq) (i : ℕ) :
    (window X 1 i).orders.count .flex ≤ (noBurgerEvents p).Mc 0 i X := by
  induction i with
  | zero =>
    have : window X 1 0 = Reduced.empty := by
      unfold window; rw [Sheffield.Proved.segment_eq_range, show (0 : ℤ) - 1 + 1 = 0 by ring]; rfl
    simp [this, Reduced.empty]
  | succ i ih =>
    have hstep := window_succ X i
    have h1 := count_flex_step (window X 1 i) (X ((i : ℤ) + 1))
    rw [← hstep] at h1
    have hMc : (noBurgerEvents p).Mc 0 (i + 1) X = (noBurgerEvents p).Mc 0 i X +
        (if X ∈ (noBurgerEvents p).Ev 0 (i + 1) then 1 else 0) := by
      unfold Mc
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hEv : (X ∈ (noBurgerEvents p).Ev 0 (i + 1)) ↔ (window X 1 ((i : ℤ) + 1)).burgers = [] := by
      rw [mem_nb0]; push_cast; rfl
    rw [hMc]
    push_cast
    by_cases hb : (window X 1 ((i : ℤ) + 1)).burgers = []
    · rw [if_pos (hEv.2 hb)]; rw [if_pos hb] at h1; omega
    · rw [if_neg (fun h => hb (hEv.1 h))]; rw [if_neg hb] at h1; omega

/-- **Lemma `prop-few-F`** (unconditional form), from the lower bound
`P(X(1,i) contains a burger for each i ∈ [1,n]) ≥ n^{−μ'+o(1)}` of Lemma `prop-X-asymp'`:
for `ν > μ'`, `P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν) = o^∞(n)`. -/
theorem few_F (p : unitInterval) (ν : ℝ) (hν : coneMu' p < ν)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤
        (mu p {X | ∀ i ∈ Finset.Icc 1 n, (window X 1 i).burgers ≠ []}).toReal)
    (hμ' : 0 ≤ coneMu' p) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  set E := noBurgerEvents p
  have hlow' : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (E.noRen n)).toReal := by
    intro ε hε
    obtain ⟨c, hc, h⟩ := hlow ε hε
    refine ⟨c, hc, fun n hn => (h n hn).trans_eq ?_⟩
    congr 2
    ext X
    simp only [noRen, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact forall₂_congr fun i _ => not_congr (mem_nb0 p X i).symm
  obtain ⟨C, hC⟩ := E.few_renewals (coneMu' p) ν hμ' hν hlow' k
  refine ⟨C, fun n hn => le_trans (measure_mono ?_) (hC n hn)⟩
  rintro X ⟨i, hi, h⟩
  exact ⟨i, hi, h.trans (by exact_mod_cast count_flex_le_Mc p X i)⟩

end GMS
