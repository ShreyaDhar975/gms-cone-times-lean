import GMSConeTimes.MatchWindow

/-!
# Appendix A: ancestor-free times, Lemma `prop-I-af`, and the renewal identity

* `AF X i`: `i ∈ ℕ` is **ancestor free**: `X(k, i)` contains an order for every `k ∈ [1, i]`
  (vacuous for `i = 0`).
* `orders_ne_nil_mono`: orders of `X(a, b)` persist in `X(a, c)`, `c ≥ b`.
* `order_appended`: if `X(a, j−1)` has no orders and `X(a, j)` has one, then `X(k, j)` has an
  order for every `k ∈ [a, j]` (the order `X_j` has its match before `a`).
* **Lemma `prop-I-af`** (`af_of_first`): if `i` is ancestor free and `j > i` is the first time with
  `X(i+1, j)` containing an order, then `j` is ancestor free (and, trivially, no time in `(i, j)` is):
  `I_m` is the `m`-th ancestor free time.
* `renewal_identity_AF`: `Σ_{i ≤ N} P(i is ancestor free) P(I > N − i) = 1` (last ancestor-free time
  `≤ N`, independence and translation invariance).
* `measure_AF`: `P(i ancestor free) = P(P > i)` with `P` the smallest `j` with `X(−j,−1)` free of
  orders.
* **Lemma `prop-P-reg-var`** given `prop-I-reg-var` (`P_reg_var_of_I`), via
  `Imported.RenewalTauberian` (the convolution identity is symmetric in its two factors).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Orders in reduced windows -/

lemma length_orders_step (r : Reduced) (x : Sym) :
    r.orders.length ≤ (Reduced.step r x).orders.length := by
  cases x with
  | burger b => simp [Reduced.step]
  | order b =>
    show r.orders.length ≤ (r.fill (.ord b)).orders.length
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp
  | flex =>
    show r.orders.length ≤ (r.fill .flex).orders.length
    rcases fill_cases r .flex with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp

lemma orders_ne_nil_mono {X : Seq} {a b c : ℤ} (h : (window X a b).orders ≠ []) (hbc : b ≤ c) :
    (window X a c).orders ≠ [] := by
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt
    rw [window_empty X hlt] at h; exact h rfl
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, c = b + d := ⟨(c - b).toNat, by omega⟩
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show b + ((d + 1 : ℕ) : ℤ) = b + d + 1 by push_cast; ring,
      window_succ_gen X (show a ≤ b + d + 1 by omega)]
    intro hnil
    have := length_orders_step (window X a (b + d)) (X (b + d + 1))
    rw [hnil, List.length_nil] at this
    exact ih (by omega) (List.eq_nil_of_length_eq_zero (by omega))

lemma extractLast_some_mem {α : Type*} (P : α → Bool) :
    ∀ (l : List α) (y : α) (l' : List α), extractLast P l = some (y, l') → y ∈ l ∧ P y = true
  | [], _, _, h => by simp [extractLast] at h
  | a :: l, y, l', h => by
    simp only [extractLast] at h
    rcases h' : extractLast P l with _ | ⟨z, l''⟩
    · rw [h'] at h
      simp only at h
      by_cases ha : P a = true
      · rw [if_pos ha] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨List.mem_cons_self .., ha⟩
      · rw [if_neg ha] at h; exact absurd h (by simp)
    · rw [h'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨h1, h2⟩ := extractLast_some_mem P l z l'' h'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- Burgers of a suffix window are, type by type, at most those of the longer window. -/
lemma cB_suffix_le (X : Seq) {a k c : ℤ} (hak : a ≤ k) (b : Burger) :
    cB (window X k c) b ≤ cB (window X a c) b := by
  rcases lt_or_ge c k with hc | hc
  · rw [window_empty X hc]; simp [cB, Reduced.empty]
  rcases eq_or_lt_of_le hak with rfl | hak'
  · exact le_rfl
  have hseg : window X a c = reduce (Sheffield.segment X a (k - 1) ++ Sheffield.segment X k c) := by
    unfold window
    rw [Sheffield.Proved.segment_append X a (k - 1) c (by omega) (by omega)]
    rw [show k - 1 + 1 = k by ring]
  rw [hseg]
  exact cB_le_uv _ _ b

/-- An order that survives in `X(a, j)` survives in every `X(k, j)`, `k ∈ [a, j]`. -/
theorem order_appended {X : Seq} {a j : ℤ} (haj : a ≤ j) (h0 : (window X a (j - 1)).orders = [])
    (h1 : (window X a j).orders ≠ []) {k : ℤ} (hk1 : a ≤ k) (hk2 : k ≤ j) :
    (window X k j).orders ≠ [] := by
  have hs := window_succ_gen X (a := a) (b := j - 1) (by omega)
  have hs' := window_succ_gen X (a := k) (b := j - 1) (by omega)
  rw [show j - 1 + 1 = j by ring] at hs hs'
  rw [hs] at h1
  rw [hs']
  set r := window X a (j - 1)
  set r' := window X k (j - 1)
  have hcB : ∀ b, cB r' b ≤ cB r b := fun b => cB_suffix_le X hk1 b
  -- the order `o = X_j` is not filled in `r`
  have key : ∀ o : Demand, (r.fill o).orders ≠ [] → (r'.fill o).orders ≠ [] := by
    intro o ho
    unfold Reduced.fill at ho ⊢
    rcases hr : extractLast o.fills r.burgers with _ | ⟨y, s⟩
    · have hnone := extractLast_none_imp o.fills r.burgers hr
      rcases hr' : extractLast o.fills r'.burgers with _ | ⟨y', s'⟩
      · simp
      · exfalso
        obtain ⟨hy', hfy'⟩ := extractLast_some_mem o.fills r'.burgers y' s' hr'
        have hpos : 0 < cB r' y' := List.count_pos_iff.2 hy'
        have hpos' : 0 < cB r y' := lt_of_lt_of_le hpos (hcB y')
        have hy : y' ∈ r.burgers := List.count_pos_iff.1 hpos'
        have := hnone y' hy
        rw [hfy'] at this
        exact Bool.noConfusion this
    · rw [hr] at ho; exact absurd h0 ho
  cases hx : X j with
  | burger b =>
    rw [hx] at h1
    exact absurd (by simpa [Reduced.step] using h0) h1
  | order b => rw [hx] at h1; exact key (.ord b) h1
  | flex => rw [hx] at h1; exact key .flex h1

/-! ### Ancestor-free times -/

/-- `i` is ancestor free: `X(k, i)` contains an order for every `k ∈ [1, i]`. -/
def AF (X : Seq) (i : ℕ) : Prop := ∀ k : ℤ, 1 ≤ k → k ≤ i → (window X k i).orders ≠ []

/-- **Lemma `prop-I-af`**: the first `j > i` with `X(i+1, j)` containing an order is ancestor free
when `i` is. -/
theorem af_of_first {X : Seq} {i j : ℕ} (hAF : AF X i) (hij : i < j)
    (hj : (window X ((i : ℤ) + 1) j).orders ≠ [])
    (hmin : ∀ j' : ℕ, i < j' → j' < j → (window X ((i : ℤ) + 1) j').orders = []) : AF X j := by
  have h0 : (window X ((i : ℤ) + 1) ((j : ℤ) - 1)).orders = [] := by
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
    · rw [window_empty X (by omega)]; rfl
    · have := hmin (j - 1) (by omega) (by omega)
      rwa [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega] at this
  intro k hk1 hk2
  by_cases hki : k ≤ i
  · exact orders_ne_nil_mono (hAF k hk1 hki) (by exact_mod_cast hij.le)
  · push Not at hki
    exact order_appended (by omega) h0 hj (by omega) hk2

/-- No time in `(i, j)` is ancestor free if `X(i+1, j')` has no orders there. -/
lemma not_af_of_noOrd {X : Seq} {i j : ℕ} (hij : i < j)
    (h : (window X ((i : ℤ) + 1) j).orders = []) : ¬ AF X j := fun hAF =>
  hAF ((i : ℤ) + 1) (by omega) (by exact_mod_cast hij) h

lemma af_zero (X : Seq) : AF X 0 := fun k hk1 hk2 => absurd (hk1.trans hk2) (by norm_num)

lemma depOn_AF (i : ℕ) : DepOn (Finset.Icc 1 (i : ℤ)) {X | AF X i} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, AF]
  refine forall₂_congr fun k hk1 => forall_congr' fun hk2 => ?_
  rw [Sheffield.Proved.window_congr (X' := X') (fun l h1 h2 => h l (by
    simp only [Finset.mem_Icc]; omega)) le_rfl]

/-- The no-order window `X(a, b)`. -/
def NoOrdE (a b : ℤ) : Set Seq := {X | (window X a b).orders = []}

lemma depOn_NoOrdE (a b : ℤ) : DepOn (Finset.Icc a b) (NoOrdE a b) :=
  depOn_window (fun r => r.orders = [])

/-! ### The renewal identity -/

variable (p : unitInterval)

lemma measure_NoOrdE_shift (i N : ℕ) (h : i ≤ N) :
    mu p (NoOrdE ((i : ℤ) + 1) N) = mu p (NoOrdE 1 ((N - i : ℕ) : ℤ)) := by
  have e := measure_window_shift (p := p) (fun r => r.orders = []) 1 ((N - i : ℕ) : ℤ) (i : ℤ)
  rw [show (1 : ℤ) + i = i + 1 by ring, show ((N - i : ℕ) : ℤ) + i = N by rw [Nat.cast_sub h]; ring] at e
  exact e

/-- **The last-renewal identity** for ancestor-free times. -/
theorem renewal_identity_AF (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (mu p {X | AF X i}).toReal *
      (mu p (NoOrdE 1 ((N - i : ℕ) : ℤ))).toReal = 1 := by
  classical
  set A : ℕ → Set Seq := fun i => {X | AF X i} ∩ NoOrdE ((i : ℤ) + 1) N
  have hcov : (⋃ i ∈ Finset.range (N + 1), A i) = Set.univ := by
    refine Set.eq_univ_of_forall fun X => ?_
    set L := Nat.findGreatest (fun i => AF X i) N
    have hL : AF X L := Nat.findGreatest_spec (P := fun i => AF X i) (Nat.zero_le N) (af_zero X)
    have hLN : L ≤ N := Nat.findGreatest_le N
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨L, by omega, hL, ?_⟩
    show (window X ((L : ℤ) + 1) N).orders = []
    by_contra hne
    -- the first `j ∈ (L, N]` with an order is ancestor free
    have hex : ∃ j : ℕ, L < j ∧ (window X ((L : ℤ) + 1) j).orders ≠ [] := ⟨N, by
      by_contra hLN'; push Not at hLN'
      rw [window_empty X (by omega)] at hne; exact hne rfl, hne⟩
    set j := Nat.find hex
    obtain ⟨hLj, hj⟩ := Nat.find_spec hex
    have hmin : ∀ j' : ℕ, L < j' → j' < j → (window X ((L : ℤ) + 1) j').orders = [] :=
      fun j' h1 h2 => by
        by_contra h; exact Nat.find_min hex h2 ⟨h1, h⟩
    have hjN : j ≤ N := Nat.find_min' hex ⟨by
      by_contra hLN'; push Not at hLN'
      rw [window_empty X (by omega)] at hne; exact hne rfl, hne⟩
    have hAFj := af_of_first hL hLj hj hmin
    exact absurd (Nat.le_findGreatest hjN hAFj) (not_le.2 hLj)
  have hdisjA : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) A := by
    intro i hi i' hi' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have hord : (window X ((i : ℤ) + 1) i').orders ≠ [] :=
        hX'.1 ((i : ℤ) + 1) (by omega) (by exact_mod_cast h)
      exact orders_ne_nil_mono hord (by exact_mod_cast (show i' ≤ N by omega)) hX.2
    · have hord : (window X ((i' : ℤ) + 1) i).orders ≠ [] :=
        hX.1 ((i' : ℤ) + 1) (by omega) (by exact_mod_cast h)
      exact orders_ne_nil_mono hord (by exact_mod_cast (show i ≤ N by omega)) hX'.2
  have hmA : ∀ i ∈ Finset.range (N + 1), MeasurableSet (A i) := fun i _ =>
    (depOn_AF i).measurableSet.inter (depOn_NoOrdE _ _).measurableSet
  have h1 : (mu p).real (⋃ i ∈ Finset.range (N + 1), A i) =
      ∑ i ∈ Finset.range (N + 1), (mu p).real (A i) := measureReal_biUnion_finset hdisjA hmA
  rw [hcov, probReal_univ] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := by simp only [Finset.mem_range] at hi; omega
  simp only [A, measureReal_def]
  rw [indep_inter p ?_ (depOn_AF i) (depOn_NoOrdE _ _), ENNReal.toReal_mul,
    measure_NoOrdE_shift p i N hiN]
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy; omega

/-! ### `P(i` ancestor free`) = P(P > i)` -/

/-- `{P > i}`: `X(−j, −1)` contains an order for every `j ∈ [1, i]`. -/
def Pgt (i : ℕ) : Set Seq := {X | ∀ j : ℤ, 1 ≤ j → j ≤ i → (window X (-j) (-1)).orders ≠ []}

lemma measurableSet_Pgt (i : ℕ) : MeasurableSet (Pgt i) := by
  have : Pgt i = ⋂ j ∈ Finset.Icc (1 : ℤ) i, {X : Seq | (window X (-j) (-1)).orders ≠ []} := by
    ext X; simp [Pgt]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ =>
    ((depOn_window (a := -j) (b := -1) (fun r => r.orders = [])).measurableSet).compl

lemma Pgt_anti : Antitone Pgt := fun i i' h X hX j hj1 hj2 =>
  hX j hj1 (hj2.trans (by exact_mod_cast h))

lemma measure_AF (i : ℕ) : mu p {X | AF X i} = mu p (Pgt i) := by
  rw [← measure_tr_eq p ((i : ℤ) + 1) (measurableSet_Pgt i)]
  congr 1
  ext X
  simp only [Set.mem_ofPred_eq, Pgt, AF, window_tr]
  constructor
  · intro h j hj1 hj2
    have := h ((i : ℤ) + 1 - j) (by omega) (by omega)
    rwa [show -j + ((i : ℤ) + 1) = (i : ℤ) + 1 - j by ring,
      show (-1 : ℤ) + ((i : ℤ) + 1) = i by ring]
  · intro h k hk1 hk2
    have := h ((i : ℤ) + 1 - k) (by omega) (by omega)
    rwa [show -((i : ℤ) + 1 - k) + ((i : ℤ) + 1) = k by ring,
      show (-1 : ℤ) + ((i : ℤ) + 1) = i by ring] at this

/-- **Lemma `prop-P-reg-var`**, given `prop-I-reg-var` (`P(I > ·)` regularly varying with index
`−μ`): `P(P > ·)` is regularly varying with index `μ − 1`. -/
theorem P_reg_var_of_I (RT : Imported.RenewalTauberian) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hpos : ∀ k : ℕ, 0 < (mu p (NoOrdE 1 k)).toReal)
    (hI : ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => (mu p (NoOrdE 1 (⌊c * a⌋₊ : ℕ))).toReal /
      (mu p (NoOrdE 1 (⌊a⌋₊ : ℕ))).toReal) atTop (𝓝 (c ^ (-μ)))) :
    ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => (mu p (Pgt ⌊c * a⌋₊)).toReal /
      (mu p (Pgt ⌊a⌋₊)).toReal) atTop (𝓝 (c ^ (μ - 1))) := by
  set U : ℕ → ℝ := fun k => (mu p (NoOrdE 1 k)).toReal
  set V : ℕ → ℝ := fun k => (mu p (Pgt k)).toReal
  have hV : Antitone V := fun i i' h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Pgt_anti h))
  have hid : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), U i * V (N - i) = 1 := fun N => by
    have h := renewal_identity_AF p N
    rw [← Finset.sum_range_reflect] at h
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h
    simp only [Finset.mem_range] at hi
    simp only [U, V, ← measure_AF p]
    rw [mul_comm, show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega]
  exact RT U V μ hμ0 hμ1 hpos hI hV (fun j => ENNReal.toReal_nonneg) hid

end PS
end GMS
