import GMSConeTimes.Words
import GMSConeTimes.Exponents
import SheffieldHamburger.Proofs.InfStacks
import SheffieldHamburger.Proofs.Easy2

/-!
# Proposition `prop-infinite-F` (first two assertions), from the lower bounds of `prop-X-asymp`

**Proposition `prop-infinite-F`.** Almost surely there are infinitely many `i` for which
`X(1,i)` contains no burgers, and infinitely many `j` for which `X(−j,−1)` contains no orders.

The paper's proof is "elementary renewal theory". Here:
* `IntervalEvents` abstracts a family of events `E(a,k)` attached to blocks of `k` letters after
  position `a`, with the concatenation property
  `X ∈ E(0,i) → (X ∈ E(0,i+k) ↔ X ∈ E(i,k))`, independence of disjoint blocks, and stationarity.
* `IntervalEvents.ae_infinitely_often`: if `Σ_k P(E(0,k)) = ∞` then a.s. `X ∈ E(0,i)` for
  infinitely many `i`. The proof is the renewal equation `u_j = Σ_{i ≤ j} f_i u_{j−i}`
  (`f_i = P(first renewal at i)`), which gives `Σ_{j ≤ n} u_j ≤ q (1 + Σ_{j ≤ n} u_j)` with
  `q = P(some renewal)`. Hence `q = 1`; then stationarity iterates.
* The two instances are the forward no-burger events (`reduce_append_noBurgers`: a burger-free
  prefix does not interact with what follows) and the backward no-order events
  (`reduce_append_noOrders`: an order-free suffix does not interact with what precedes).
* The hypothesis is the lower bound `P(·) ≥ n^{−μ+o(1)}` of Lemma `prop-X-asymp` (the paper's
  `R_n(C)`, `R_n^*(C)` are sub-events), with `μ < 1` (`coneMu_lt_one`).

* The third assertion (infinitely many `F`'s in `X(1,∞)`, `infinite_flex`) uses a finite-horizon
  version of the paper's argument "`P(X_{K_m+1} = F) = p/2` for each `m`". Let `Bad_N` be the
  event that no renewal time `k ≤ N` is followed by an `F`. Splitting at the first renewal gives
  `P(Bad_N) ≤ (1 − p/2) P(Bad_{N−M}) + P(no renewal in [1,M])`, hence `P(⋂_N Bad_N) = 0`.
  Each renewal followed by an `F` adds a permanent `F` to the order list.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open Sheffield Sheffield.Proved.IS
open scoped Topology

noncomputable section

namespace GMS

/-! ### Deterministic concatenation lemmas -/

section Concat

open Reduced

/-- Prepending orders commutes with a step. -/
lemma step_prepend (O : List Demand) (r : Reduced) (x : Sym) :
    Reduced.step ⟨O ++ r.orders, r.burgers⟩ x =
      ⟨O ++ (Reduced.step r x).orders, (Reduced.step r x).burgers⟩ := by
  cases x with
  | burger b => rfl
  | order b =>
    simp only [Reduced.step, Reduced.fill]
    cases extractLast (Demand.ord b).fills r.burgers with
    | none => simp
    | some y => rfl
  | flex =>
    simp only [Reduced.step, Reduced.fill]
    cases extractLast Demand.flex.fills r.burgers with
    | none => simp
    | some y => rfl

lemma foldl_prepend (O : List Demand) (v : List Sym) (r : Reduced) :
    v.foldl Reduced.step ⟨O ++ r.orders, r.burgers⟩ =
      ⟨O ++ (v.foldl Reduced.step r).orders, (v.foldl Reduced.step r).burgers⟩ := by
  induction v generalizing r with
  | nil => rfl
  | cons x v ih => simp only [List.foldl_cons]; rw [step_prepend, ih]

/-- A burger-free prefix does not interact with what follows. -/
theorem reduce_append_noBurgers {u : List Sym} (hu : (reduce u).burgers = []) (v : List Sym) :
    (reduce (u ++ v)).burgers = (reduce v).burgers := by
  unfold reduce
  rw [List.foldl_append]
  have : u.foldl Reduced.step Reduced.empty =
      ⟨(u.foldl Reduced.step Reduced.empty).orders ++ Reduced.empty.orders,
        Reduced.empty.burgers⟩ := by
    unfold reduce at hu
    rcases h : u.foldl Reduced.step Reduced.empty with ⟨o, b⟩
    rw [h] at hu
    simp only at hu
    simp [hu, Reduced.empty]
  rw [this, foldl_prepend]

lemma orders_prefix_step (r : Reduced) (x : Sym) : r.orders <+: (Reduced.step r x).orders := by
  cases x with
  | burger b => exact List.prefix_refl _
  | order b =>
    simp only [Reduced.step, Reduced.fill]
    cases extractLast (Demand.ord b).fills r.burgers with
    | none => exact List.prefix_append _ _
    | some y => exact List.prefix_refl _
  | flex =>
    simp only [Reduced.step, Reduced.fill]
    cases extractLast Demand.flex.fills r.burgers with
    | none => exact List.prefix_append _ _
    | some y => exact List.prefix_refl _

lemma orders_prefix_foldl (r : Reduced) (v : List Sym) :
    r.orders <+: (v.foldl Reduced.step r).orders := by
  induction v generalizing r with
  | nil => exact List.prefix_refl _
  | cons x v ih => exact (orders_prefix_step r x).trans (ih _)

lemma step_append_burgers (O : List Demand) (R : List Burger) (s : Reduced) (x : Sym)
    (hs : (Reduced.step s x).orders = []) (hs0 : s.orders = []) :
    Reduced.step ⟨O, R ++ s.burgers⟩ x = ⟨O, R ++ (Reduced.step s x).burgers⟩ := by
  cases x with
  | burger b => simp [Reduced.step]
  | order b =>
    simp only [Reduced.step, Reduced.fill] at hs ⊢
    rcases h : extractLast (Demand.ord b).fills s.burgers with _ | ⟨y, s'⟩
    · rw [h] at hs; simp [hs0] at hs
    · rw [Sheffield.Proved.extractLast_append_some _ R s.burgers y s' h]
  | flex =>
    simp only [Reduced.step, Reduced.fill] at hs ⊢
    rcases h : extractLast Demand.flex.fills s.burgers with _ | ⟨y, s'⟩
    · rw [h] at hs; simp [hs0] at hs
    · rw [Sheffield.Proved.extractLast_append_some _ R s.burgers y s' h]

lemma foldl_append_burgers (O : List Demand) (R : List Burger) (v : List Sym) (s : Reduced)
    (hs0 : s.orders = []) (hv : (v.foldl Reduced.step s).orders = []) :
    v.foldl Reduced.step ⟨O, R ++ s.burgers⟩ = ⟨O, R ++ (v.foldl Reduced.step s).burgers⟩ := by
  induction v generalizing s with
  | nil => rfl
  | cons x v ih =>
    simp only [List.foldl_cons] at hv ⊢
    have hx : (Reduced.step s x).orders = [] :=
      List.eq_nil_of_prefix_nil (hv ▸ orders_prefix_foldl (Reduced.step s x) v)
    rw [step_append_burgers O R s x hx hs0, ih _ hx hv]

/-- An order-free suffix does not interact with what precedes. -/
theorem reduce_append_noOrders (u : List Sym) {v : List Sym} (hv : (reduce v).orders = []) :
    (reduce (u ++ v)).orders = (reduce u).orders := by
  unfold reduce at hv ⊢
  rw [List.foldl_append]
  have h0 : u.foldl Reduced.step Reduced.empty =
      ⟨(u.foldl Reduced.step Reduced.empty).orders,
        (u.foldl Reduced.step Reduced.empty).burgers ++ Reduced.empty.burgers⟩ := by
    simp [Reduced.empty]
  rw [h0, foldl_append_burgers _ _ v Reduced.empty rfl hv]

end Concat

/-! ### Abstract renewal argument -/

namespace RW

lemma depOn_compl {T : Finset ℤ} {A : Set Seq} (h : DepOn T A) : DepOn T Aᶜ :=
  fun X X' hX => not_congr (h X X' hX)

lemma depOn_mono {T T' : Finset ℤ} {A : Set Seq} (h : DepOn T A) (hT : T ⊆ T') : DepOn T' A :=
  fun X X' hX => h X X' (fun i hi => hX i (hT hi))

lemma depOn_inter {T : Finset ℤ} {A B : Set Seq} (hA : DepOn T A) (hB : DepOn T B) :
    DepOn T (A ∩ B) := fun X X' h => and_congr (hA X X' h) (hB X X' h)

/-- Translation `X ↦ X(· + c)` preserves `μ`. -/
lemma mp_translate (p : unitInterval) (c : ℤ) :
    MeasurePreserving (fun (X : Seq) (n : ℤ) => X (n + c)) (mu p) (mu p) := by
  refine ⟨measurable_pi_iff.2 (fun n => measurable_pi_apply (n + c)), ?_⟩
  unfold mu
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => symLaw p)
    (f := fun n : ℤ => n + c) (add_left_injective c)

/-- Block events with the renewal structure. `Ev a k` is the event attached to the `k` letters
after position `a` (in the direction of reading). -/
structure IntervalEvents (p : unitInterval) where
  Ev : ℕ → ℕ → Set Seq
  D : ℕ → ℕ → Finset ℤ
  T : ℕ → Seq → Seq
  dep : ∀ a k, DepOn (D a k) (Ev a k)
  mono : ∀ l i, l ≤ i → D 0 l ⊆ D 0 i
  monoK : ∀ a k k', k ≤ k' → D a k ⊆ D a k'
  disj : ∀ i k, Disjoint (D 0 i) (D i k)
  mp : ∀ a, MeasurePreserving (T a) (mu p) (mu p)
  shift : ∀ a k, Ev a k = T a ⁻¹' Ev 0 k
  zero : ∀ a, Ev a 0 = Set.univ
  concat : ∀ X i k, X ∈ Ev 0 i → (X ∈ Ev 0 (i + k) ↔ X ∈ Ev i k)

namespace IntervalEvents

variable {p : unitInterval} (E : IntervalEvents p)

/-- First renewal at `i ≥ 1`. -/
def first (i : ℕ) : Set Seq := E.Ev 0 i ∩ ⋂ l ∈ Finset.Ico 1 i, (E.Ev 0 l)ᶜ

lemma dep_first (i : ℕ) : DepOn (E.D 0 i) (E.first i) := by
  refine depOn_inter (E.dep 0 i) ?_
  intro X X' h
  simp only [Set.mem_iInter]
  exact forall₂_congr fun l hl =>
    (depOn_compl (depOn_mono (E.dep 0 l) (E.mono l i (Finset.mem_Ico.1 hl).2.le))) X X' h

lemma measurableSet_Ev (a k : ℕ) : MeasurableSet (E.Ev a k) := (E.dep a k).measurableSet

lemma measurableSet_first (i : ℕ) : MeasurableSet (E.first i) := (E.dep_first i).measurableSet

lemma measure_Ev (a k : ℕ) : mu p (E.Ev a k) = mu p (E.Ev 0 k) := by
  rw [E.shift a k]; exact (E.mp a).measure_preimage (E.measurableSet_Ev 0 k).nullMeasurableSet

lemma measure_first_inter (i k : ℕ) :
    mu p (E.first i ∩ E.Ev 0 (i + k)) = mu p (E.first i) * mu p (E.Ev 0 k) := by
  have : E.first i ∩ E.Ev 0 (i + k) = E.first i ∩ E.Ev i k := by
    ext X; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (E.concat X i k h1.1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (E.concat X i k h1.1).2 h2⟩
  rw [this, indep_inter p (E.disj i k) (E.dep_first i) (E.dep i k), measure_Ev]

lemma first_disjoint {i i' : ℕ} (hi : 1 ≤ i) (h : i < i') : Disjoint (E.first i) (E.first i') := by
  rw [Set.disjoint_left]
  rintro X ⟨h1, -⟩ ⟨-, h2⟩
  simp only [Set.mem_iInter] at h2
  exact h2 i (Finset.mem_Ico.2 ⟨hi, h⟩) h1

/-- Decomposition by the first renewal: `E(0,j) = ⋃_{1 ≤ i ≤ j} (first i ∩ E(0,j))`. -/
lemma Ev_eq_biUnion {j : ℕ} (hj : 1 ≤ j) :
    E.Ev 0 j = ⋃ i ∈ Finset.Ico 1 (j + 1), (E.first i ∩ E.Ev 0 j) := by
  classical
  ext X
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Ico, exists_prop]
  constructor
  · intro hX
    have hex : ∃ i, 1 ≤ i ∧ X ∈ E.Ev 0 i := ⟨j, hj, hX⟩
    set i := Nat.find hex
    have hi := Nat.find_spec hex
    have hij : i ≤ j := Nat.find_min' hex ⟨hj, hX⟩
    refine ⟨i, ⟨hi.1, by omega⟩, ⟨hi.2, ?_⟩, hX⟩
    simp only [Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff]
    intro l hl hlX
    exact Nat.find_min hex hl.2 ⟨hl.1, hlX⟩
  · rintro ⟨i, -, -, hX⟩; exact hX

/-- The renewal equation `u_j = Σ_{1 ≤ i ≤ j} f_i u_{j−i}`. -/
lemma renewal_eq {j : ℕ} (hj : 1 ≤ j) :
    (mu p (E.Ev 0 j)).toReal =
      ∑ i ∈ Finset.Ico 1 (j + 1), (mu p (E.first i)).toReal * (mu p (E.Ev 0 (j - i))).toReal := by
  rw [E.Ev_eq_biUnion hj, ← measureReal_def, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j = i + (j - i) := by have := Finset.mem_Ico.1 hi; omega
    have h := E.measure_first_inter i (j - i)
    rw [← hij] at h
    rw [measureReal_def, h, ENNReal.toReal_mul]
  · intro i hi i' hi' hii'
    have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).1
    have h1' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi')).1
    rcases lt_or_gt_of_ne hii' with h | h
    · exact (E.first_disjoint h1 h).mono Set.inter_subset_left Set.inter_subset_left
    · exact ((E.first_disjoint h1' h).mono Set.inter_subset_left Set.inter_subset_left).symm
  · exact fun i _ => (E.measurableSet_first i).inter (E.measurableSet_Ev 0 j)

/-- The event that some renewal happens. -/
def R : Set Seq := ⋃ k ∈ Set.Ici 1, E.Ev 0 k

lemma sum_first_le (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 (n + 1), (mu p (E.first i)).toReal ≤ (mu p E.R).toReal := by
  have hU : ⋃ i ∈ Finset.Ico 1 (n + 1), E.first i ⊆ E.R := by
    intro X hX
    simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hX
    obtain ⟨i, hi, hX⟩ := hX
    exact Set.mem_biUnion (Set.mem_Ici.2 hi.1) hX.1
  have := measureReal_mono (μ := mu p) hU
  rw [measureReal_biUnion_finset] at this
  · simpa [measureReal_def] using this
  · intro i hi i' hi' hii'
    have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).1
    have h1' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi')).1
    rcases lt_or_gt_of_ne hii' with h | h
    · exact E.first_disjoint h1 h
    · exact (E.first_disjoint h1' h).symm
  · exact fun i _ => E.measurableSet_first i

/-- Partial sums `U_n = Σ_{1 ≤ j ≤ n} u_j` satisfy `U_n ≤ q (1 + U_n)`. -/
lemma partial_le (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), (mu p (E.Ev 0 j)).toReal ≤
      (mu p E.R).toReal * (1 + ∑ j ∈ Finset.Ico 1 (n + 1), (mu p (E.Ev 0 j)).toReal) := by
  set u : ℕ → ℝ := fun k => (mu p (E.Ev 0 k)).toReal
  set f : ℕ → ℝ := fun i => (mu p (E.first i)).toReal
  have hu0 : u 0 = 1 := by simp [u, E.zero]
  have hunn : ∀ k, 0 ≤ u k := fun k => ENNReal.toReal_nonneg
  have hfnn : ∀ i, 0 ≤ f i := fun i => ENNReal.toReal_nonneg
  have h1 : ∑ j ∈ Finset.Ico 1 (n + 1), u j =
      ∑ j ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.Ico 1 (j + 1), f i * u (j - i) :=
    Finset.sum_congr rfl fun j hj => E.renewal_eq (Finset.mem_Ico.1 hj).1
  have h2 : ∑ j ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.Ico 1 (j + 1), f i * u (j - i) =
      ∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico i (n + 1), f i * u (j - i) := by
    apply Finset.sum_comm'
    intro j i
    simp only [Finset.mem_Ico]
    omega
  have h3 : ∀ i ∈ Finset.Ico 1 (n + 1),
      ∑ j ∈ Finset.Ico i (n + 1), f i * u (j - i) ≤ f i * (1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j) := by
    intro i hi
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hfnn i)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    have hsub : Finset.range (n + 1 - i) ⊆ Finset.range (n + 1) := by
      intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    calc ∑ k ∈ Finset.range (n + 1 - i), u k ≤ ∑ k ∈ Finset.range (n + 1), u k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hunn k)
      _ = 1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hu0]
  have hS : 0 ≤ 1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j :=
    by have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.Ico 1 (n + 1)) => hunn j); linarith
  calc ∑ j ∈ Finset.Ico 1 (n + 1), u j
      = ∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico i (n + 1), f i * u (j - i) := h1.trans h2
    _ ≤ ∑ i ∈ Finset.Ico 1 (n + 1), f i * (1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j) :=
        Finset.sum_le_sum h3
    _ = (∑ i ∈ Finset.Ico 1 (n + 1), f i) * (1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (mu p E.R).toReal * (1 + ∑ j ∈ Finset.Ico 1 (n + 1), u j) :=
        mul_le_mul_of_nonneg_right (E.sum_first_le n) hS

/-- **Recurrence**: if `Σ_k P(E(0,k)) = ∞` then some renewal happens a.s. -/
theorem measure_R_eq_one (hdiv : ¬ Summable fun k => (mu p (E.Ev 0 k)).toReal) :
    mu p E.R = 1 := by
  set q := (mu p E.R).toReal
  have hq1 : q ≤ 1 := by
    have := prob_le_one (μ := mu p) (s := E.R)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  by_contra hne
  have hqlt : q < 1 := by
    rcases hq1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      have hfin : mu p E.R ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]; change ENNReal.ofReal q = 1; rw [h, ENNReal.ofReal_one]
  apply hdiv
  refine summable_of_sum_range_le (c := 1 + q / (1 - q)) (fun k => ENNReal.toReal_nonneg) ?_
  intro m
  have hunn : ∀ k, 0 ≤ (mu p (E.Ev 0 k)).toReal := fun k => ENNReal.toReal_nonneg
  have hbound : ∀ n, ∑ j ∈ Finset.Ico 1 (n + 1), (mu p (E.Ev 0 j)).toReal ≤ q / (1 - q) := by
    intro n
    have h := E.partial_le n
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  calc ∑ k ∈ Finset.range m, (mu p (E.Ev 0 k)).toReal
      ≤ ∑ k ∈ Finset.range (m + 1), (mu p (E.Ev 0 k)).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun k _ _ => hunn k)
    _ = (mu p (E.Ev 0 0)).toReal + ∑ j ∈ Finset.Ico 1 (m + 1), (mu p (E.Ev 0 j)).toReal := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    _ ≤ 1 + q / (1 - q) := by
        have : (mu p (E.Ev 0 0)).toReal = 1 := by simp [E.zero]
        rw [this]; linarith [hbound m]

/-- **Infinitely many renewals**: if `Σ_k P(E(0,k)) = ∞`, then a.s. `X ∈ E(0,i)` for infinitely
many `i`. -/
theorem ae_infinitely_often (hdiv : ¬ Summable fun k => (mu p (E.Ev 0 k)).toReal) :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ i > n, X ∈ E.Ev 0 i := by
  have hR := E.measure_R_eq_one hdiv
  have hRa : ∀ a : ℕ, ∀ᵐ X ∂(mu p), ∃ k ≥ 1, X ∈ E.Ev a k := by
    intro a
    have hmeasR : MeasurableSet E.R :=
      MeasurableSet.biUnion (Set.to_countable _) fun k _ => E.measurableSet_Ev 0 k
    have hpre : mu p (E.T a ⁻¹' E.R) = 1 := by
      rw [(E.mp a).measure_preimage hmeasR.nullMeasurableSet, hR]
    have hae : ∀ᵐ X ∂(mu p), X ∈ E.T a ⁻¹' E.R := by
      rw [ae_iff, ← Set.compl_def, measure_compl ((E.mp a).measurable hmeasR) (measure_ne_top _ _),
        hpre, measure_univ, tsub_self]
    filter_upwards [hae] with X hX
    simp only [Set.mem_preimage, R, Set.mem_iUnion, Set.mem_Ici, exists_prop] at hX
    obtain ⟨k, hk, hX⟩ := hX
    exact ⟨k, hk, by rw [E.shift]; exact hX⟩
  rw [← ae_all_iff] at hRa
  filter_upwards [hRa] with X hX n
  induction n with
  | zero =>
    obtain ⟨k, hk, hXk⟩ := hX 0
    exact ⟨k, by omega, hXk⟩
  | succ n ih =>
    obtain ⟨i, hi, hXi⟩ := ih
    obtain ⟨k, hk, hXk⟩ := hX i
    exact ⟨i + k, by omega, (E.concat X i k hXi).2 hXk⟩

end IntervalEvents

end RW

/-! ### The two instances -/

open RW

lemma segment_shift (X : Seq) (c a b : ℤ) :
    Sheffield.segment (fun n => X (n + c)) a b = Sheffield.segment X (a + c) (b + c) := by
  unfold Sheffield.segment
  rw [show b + c - (a + c) + 1 = b - a + 1 by ring]
  refine List.map_congr_left fun l _ => ?_
  congr 1; ring

lemma depOn_window {a b : ℤ} (f : Reduced → Prop) :
    DepOn (Finset.Icc a b) {X | f (window X a b)} := by
  intro X X' h
  have : Sheffield.segment X a b = Sheffield.segment X' a b := by
    rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range]
    refine List.map_congr_left fun l hl => h _ ?_
    have := List.mem_range.1 hl
    simp only [Finset.mem_Icc]; omega
  simp only [Set.mem_ofPred_eq, window, this]

/-- Forward no-burger blocks: `E(a,k) = {X(a+1, a+k) has no burgers}`. -/
def noBurgerEvents (p : unitInterval) : IntervalEvents p where
  Ev a k := {X | (window X ((a : ℤ) + 1) ((a : ℤ) + k)).burgers = []}
  D a k := Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + k)
  T a := fun X n => X (n + a)
  dep a k := depOn_window (fun r => r.burgers = [])
  mono l i h := by intro x; simp only [Finset.mem_Icc]; omega
  monoK a k k' h := by intro x; simp only [Finset.mem_Icc]; omega
  disj i k := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  mp a := mp_translate p a
  shift a k := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, window, segment_shift, Nat.cast_zero, zero_add]
    rw [show (1 : ℤ) + a = a + 1 by ring, show (k : ℤ) + a = a + k by ring]
  zero a := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero, add_zero]
    have : Sheffield.segment X ((a : ℤ) + 1) (a : ℤ) = [] := by simp [Sheffield.segment]
    rw [window, this]; rfl
  concat X i k hX := by
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_add, Nat.cast_add] at hX ⊢
    rw [window, Sheffield.Proved.segment_append X 1 i (i + k) (by omega) (by omega)]
    rw [reduce_append_noBurgers hX]
    rfl

/-- Backward no-order blocks: `E(a,k) = {X(−a−k, −a−1) has no orders}`. -/
def noOrderEvents (p : unitInterval) : IntervalEvents p where
  Ev a k := {X | (window X (-(a : ℤ) - k) (-(a : ℤ) - 1)).orders = []}
  D a k := Finset.Icc (-(a : ℤ) - k) (-(a : ℤ) - 1)
  T a := fun X n => X (n + -(a : ℤ))
  dep a k := depOn_window (fun r => r.orders = [])
  mono l i h := by intro x; simp only [Finset.mem_Icc]; omega
  monoK a k k' h := by intro x; simp only [Finset.mem_Icc]; omega
  disj i k := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  mp a := mp_translate p (-(a : ℤ))
  shift a k := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, window, segment_shift, Nat.cast_zero, neg_zero,
      zero_sub]
    rw [show -(k : ℤ) + -(a : ℤ) = -a - k by ring, show (-1 : ℤ) + -(a : ℤ) = -a - 1 by ring]
  zero a := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero, sub_zero]
    have : Sheffield.segment X (-(a : ℤ)) (-(a : ℤ) - 1) = [] := by
      rw [Sheffield.Proved.segment_eq_range, show -(a : ℤ) - 1 - -(a : ℤ) + 1 = 0 by ring]; rfl
    rw [window, this]; rfl
  concat X i k hX := by
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, neg_zero, zero_sub, Nat.cast_add] at hX ⊢
    rw [window, Sheffield.Proved.segment_append X (-(i + k : ℤ)) (-(i : ℤ) - 1) (-1)
      (by omega) (by omega)]
    rw [reduce_append_noOrders _ (by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact hX)]
    rw [show -((i : ℤ) + k) = -(i : ℤ) - k by ring]
    rfl

/-! ### Proposition `prop-infinite-F` -/

lemma coneMu_lt_one {p : ℝ} (hp : 0 < p) : coneMu p < 1 := by
  unfold coneMu coneAngle
  have h1 : Real.arctan (√(1 - 2 * p) / p) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h0 : 0 ≤ Real.arctan (√(1 - 2 * p) / p) :=
    Real.arctan_nonneg.2 (div_nonneg (Real.sqrt_nonneg _) hp.le)
  rw [div_lt_one (by nlinarith [Real.pi_pos])]
  nlinarith [Real.pi_pos]

lemma not_summable_of_lower {u : ℕ → ℝ} {c β : ℝ} (hc : 0 < c) (hβ : β ≤ 1)
    (h : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-β) ≤ u n) : ¬ Summable u := by
  intro hs
  have hs1 : Summable fun n : ℕ => u (n + 1) := (summable_nat_add_iff 1).2 hs
  have h2 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-β) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs1.div_const c)
    rw [le_div_iff₀ hc, mul_comm]
    exact h (n + 1) (by omega)
  have h3 : Summable fun n : ℕ => (n : ℝ) ^ (-β) := (summable_nat_add_iff 1).1 h2
  have := Real.summable_nat_rpow.1 h3
  linarith

/-- Stationarity: `X(−n,−1)` and `X(1,n)` have the same law. -/
lemma measure_window_back (p : unitInterval) (f : Reduced → Prop) (n : ℕ) :
    mu p {X | f (window X (-(n : ℤ)) (-1))} = mu p {X | f (window X 1 n)} := by
  have hm : MeasurableSet {X : Seq | f (window X 1 n)} := (depOn_window f).measurableSet
  have h := (mp_translate p (-(n : ℤ) - 1)).measure_preimage hm.nullMeasurableSet
  rw [← h]
  congr 1
  ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, window, segment_shift]
  rw [show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring, show (n : ℤ) + (-(n : ℤ) - 1) = -1 by ring]

/-- **Proposition `prop-infinite-F`, first assertion** (from the lower bound
`P(X(−n,−1) has no burgers) ≥ n^{−μ+o(1)}` of Lemma `prop-X-asymp`, `μ = coneMu p`):
a.s. there are infinitely many `i` for which `X(1,i)` contains no burgers. -/
theorem infinite_noBurger (p : unitInterval) (hp : 0 < (p : ℝ))
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p {X | (window X (-(n : ℤ)) (-1)).burgers = []}).toReal) :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ i > n, (window X 1 i).burgers = [] := by
  have hμ := coneMu_lt_one hp
  obtain ⟨c, hc, h⟩ := hlow (1 - coneMu p) (by linarith)
  have hdiv : ¬ Summable fun k => (mu p ((noBurgerEvents p).Ev 0 k)).toReal := by
    refine not_summable_of_lower (β := 1) hc le_rfl (fun n hn => ?_)
    have := h n hn
    rw [measure_window_back p (fun r => r.burgers = []) n] at this
    convert this using 2
    · ring_nf
    · simp [noBurgerEvents]
  filter_upwards [(noBurgerEvents p).ae_infinitely_often hdiv] with X hX n
  obtain ⟨i, hi, hXi⟩ := hX n
  exact ⟨i, hi, by simpa [noBurgerEvents] using hXi⟩

/-- **Proposition `prop-infinite-F`, second assertion** (from the lower bound
`P(X(1,n) has no orders) ≥ n^{−μ+o(1)}` of Lemma `prop-X-asymp`): a.s. there are infinitely
many `j` for which `X(−j,−1)` contains no orders. -/
theorem infinite_noOrder (p : unitInterval) (hp : 0 < (p : ℝ))
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p {X | (window X 1 n).orders = []}).toReal) :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ j > n, (window X (-(j : ℤ)) (-1)).orders = [] := by
  have hμ := coneMu_lt_one hp
  obtain ⟨c, hc, h⟩ := hlow (1 - coneMu p) (by linarith)
  have hdiv : ¬ Summable fun k => (mu p ((noOrderEvents p).Ev 0 k)).toReal := by
    refine not_summable_of_lower (β := 1) hc le_rfl (fun n hn => ?_)
    have := h n hn
    rw [← measure_window_back p (fun r => r.orders = []) n] at this
    convert this using 2
    · ring_nf
    · simp [noOrderEvents]
  filter_upwards [(noOrderEvents p).ae_infinitely_often hdiv] with X hX n
  obtain ⟨j, hj, hXj⟩ := hX n
  exact ⟨j, hj, by simpa [noOrderEvents] using hXj⟩

/-! ### Third assertion: infinitely many `F`'s in `X(1,∞)` -/

section Flex

variable (p : unitInterval)

lemma mem_nb0 (X : Seq) (k : ℕ) :
    X ∈ (noBurgerEvents p).Ev 0 k ↔ (window X 1 k).burgers = [] := by
  simp [noBurgerEvents]

lemma window_congr {X X' : Seq} {a b : ℤ} (h : ∀ i ∈ Finset.Icc a b, X i = X' i) :
    window X a b = window X' a b := by
  unfold window
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range]
  congr 1
  refine List.map_congr_left fun l hl => h _ ?_
  have := List.mem_range.1 hl
  simp only [Finset.mem_Icc]; omega

lemma window_one_zero (X : Seq) : (window X 1 0).burgers = [] := by
  unfold window
  rw [Sheffield.Proved.segment_eq_range, show (0 : ℤ) - 1 + 1 = 0 by ring]
  rfl

lemma window_succ (X : Seq) (n : ℕ) :
    window X 1 ((n : ℤ) + 1) = Reduced.step (window X 1 n) (X ((n : ℤ) + 1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X 1 n ((n : ℤ) + 1) (by omega) (by omega)]
  have : Sheffield.segment X ((n : ℤ) + 1) ((n : ℤ) + 1) = [X ((n : ℤ) + 1)] := by
    rw [Sheffield.Proved.segment_eq_range, show (n : ℤ) + 1 - ((n : ℤ) + 1) + 1 = 1 by ring]
    simp
  rw [this]
  unfold reduce
  rw [List.foldl_append]
  rfl

lemma window_orders_prefix (X : Seq) (i k : ℕ) :
    (window X 1 i).orders <+: (window X 1 ((i : ℤ) + k)).orders := by
  unfold window
  rw [Sheffield.Proved.segment_append X 1 i ((i : ℤ) + k) (by omega) (by omega)]
  unfold reduce
  rw [List.foldl_append]
  exact orders_prefix_foldl _ _

lemma measurableSet_coord (S : Set Sym) : MeasurableSet {X : Seq | X 1 ∈ S} :=
  measurable_pi_apply (1 : ℤ) MeasurableSet.of_discrete

/-- No renewal time `k ≤ N` is followed by an `F`. -/
def BadN (N : ℕ) : Set Seq :=
  {X | ∀ k ≤ N, (window X 1 k).burgers = [] → X ((k : ℤ) + 1) ≠ .flex}

lemma depOn_BadN (N : ℕ) : DepOn (Finset.Icc 1 ((N : ℤ) + 1)) (BadN N) := by
  intro X X' h
  simp only [BadN, Set.mem_ofPred_eq]
  refine forall₂_congr fun k hk => ?_
  rw [window_congr (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)),
    h ((k : ℤ) + 1) (by simp only [Finset.mem_Icc]; omega)]

lemma measurableSet_BadN (N : ℕ) : MeasurableSet (BadN N) := (depOn_BadN N).measurableSet

lemma BadN_anti : Antitone BadN := fun N N' hN X hX k hk => hX k (hk.trans hN)

lemma BadN_subset (N : ℕ) : BadN N ⊆ {X | X 1 ≠ .flex} := by
  intro X hX
  have := hX 0 (Nat.zero_le _) (window_one_zero X)
  simpa using this

lemma depOn_translate {S S' : Finset ℤ} {B : Set Seq} (h : DepOn S B) (c : ℤ)
    (hS : ∀ n ∈ S, n + c ∈ S') : DepOn S' ((fun (X : Seq) (n : ℤ) => X (n + c)) ⁻¹' B) := by
  intro X X' hX
  exact h _ _ (fun n hn => hX _ (hS n hn))

/-- No renewal in `[1, M]`. -/
def Nore (M : ℕ) : Set Seq := ⋂ k ∈ Finset.Icc 1 M, ((noBurgerEvents p).Ev 0 k)ᶜ

lemma BadN_first_subset {i M N : ℕ} (hiM : i ≤ M) (hMN : M ≤ N) :
    BadN N ∩ (noBurgerEvents p).first i ⊆
      ({X | X 1 ≠ .flex} ∩ (noBurgerEvents p).first i) ∩
        (fun (X : Seq) (n : ℤ) => X (n + i)) ⁻¹' BadN (N - M) := by
  set E := noBurgerEvents p
  rintro X ⟨hB, hf⟩
  refine ⟨⟨BadN_subset N hB, hf⟩, ?_⟩
  intro k hk hw
  have hEv : X ∈ E.Ev i k := by rw [E.shift]; exact (mem_nb0 p _ _).2 hw
  have h0 : X ∈ E.Ev 0 (i + k) := (E.concat X i k hf.1).2 hEv
  have := hB (i + k) (by omega) (by simpa using (mem_nb0 p _ _).1 h0)
  show X ((k : ℤ) + 1 + i) ≠ .flex
  convert this using 2; push_cast; ring

lemma measure_BadN_le {M N : ℕ} (hMN : M ≤ N) :
    (mu p (BadN N)).toReal ≤
      (mu p {X | X 1 ≠ .flex}).toReal * (mu p (BadN (N - M))).toReal + (mu p (Nore p M)).toReal := by
  set E := noBurgerEvents p
  have hF : MeasurableSet {X : Seq | X 1 ≠ .flex} := measurableSet_coord {s | s ≠ .flex}
  have hcover : BadN N ⊆ (⋃ i ∈ Finset.Ico 1 (M + 1), BadN N ∩ E.first i) ∪ Nore p M := by
    intro X hX
    by_cases hn : X ∈ Nore p M
    · exact Or.inr hn
    · left
      simp only [Nore, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hn
      obtain ⟨k, hk, hXk⟩ := hn
      have hk' := Finset.mem_Icc.1 hk
      rw [E.Ev_eq_biUnion hk'.1] at hXk
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hXk ⊢
      obtain ⟨i, hi, hXi, -⟩ := hXk
      exact ⟨i, ⟨hi.1, by omega⟩, hX, hXi⟩
  have hdisj : (↑(Finset.Ico 1 (M + 1)) : Set ℕ).PairwiseDisjoint
      fun i => {X : Seq | X 1 ≠ .flex} ∩ E.first i := by
    intro i hi i' hi' hii'
    have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).1
    have h1' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi')).1
    rcases lt_or_gt_of_ne hii' with h | h
    · exact (E.first_disjoint h1 h).mono Set.inter_subset_right Set.inter_subset_right
    · exact ((E.first_disjoint h1' h).mono Set.inter_subset_right Set.inter_subset_right).symm
  have hterm : ∀ i ∈ Finset.Ico 1 (M + 1), (mu p (BadN N ∩ E.first i)).toReal ≤
      (mu p ({X : Seq | X 1 ≠ .flex} ∩ E.first i)).toReal * (mu p (BadN (N - M))).toReal := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have hdepF : DepOn (E.D 0 i) ({X : Seq | X 1 ≠ .flex} ∩ E.first i) := by
      refine depOn_inter (fun X X' h => ?_) (E.dep_first i)
      simp only [Set.mem_ofPred_eq]
      rw [h 1 (by simp [E, noBurgerEvents]; omega)]
    have hdepB : DepOn (E.D i (N - M + 1))
        ((fun (X : Seq) (n : ℤ) => X (n + i)) ⁻¹' BadN (N - M)) :=
      depOn_translate (depOn_BadN (N - M)) i (fun n hn => by
        simp only [E, noBurgerEvents, Finset.mem_Icc] at hn ⊢; push_cast; omega)
    have hmeq := indep_inter p (E.disj i (N - M + 1)) hdepF hdepB
    have hpres : mu p ((fun (X : Seq) (n : ℤ) => X (n + i)) ⁻¹' BadN (N - M)) =
        mu p (BadN (N - M)) :=
      (E.mp i).measure_preimage (measurableSet_BadN _).nullMeasurableSet
    rw [← ENNReal.toReal_mul, ← hpres, ← hmeq]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (BadN_first_subset p (by omega) hMN))
  have hsumF : ∑ i ∈ Finset.Ico 1 (M + 1), (mu p ({X : Seq | X 1 ≠ .flex} ∩ E.first i)).toReal ≤
      (mu p {X : Seq | X 1 ≠ .flex}).toReal := by
    have := measureReal_biUnion_finset (μ := mu p) hdisj
      (fun i _ => hF.inter (E.measurableSet_first i))
    simp only [measureReal_def] at this
    rw [← this]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_left))
  have hB0 : 0 ≤ (mu p (BadN (N - M))).toReal := ENNReal.toReal_nonneg
  calc (mu p (BadN N)).toReal
      ≤ (mu p ((⋃ i ∈ Finset.Ico 1 (M + 1), BadN N ∩ E.first i) ∪ Nore p M)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
    _ ≤ (mu p (⋃ i ∈ Finset.Ico 1 (M + 1), BadN N ∩ E.first i)).toReal +
          (mu p (Nore p M)).toReal := by
        rw [← measureReal_def, ← measureReal_def, ← measureReal_def]
        exact measureReal_union_le _ _
    _ ≤ (∑ i ∈ Finset.Ico 1 (M + 1), (mu p (BadN N ∩ E.first i)).toReal) +
          (mu p (Nore p M)).toReal := by
        gcongr
        rw [← measureReal_def]
        simpa [measureReal_def] using measureReal_biUnion_finset_le (μ := mu p)
          (Finset.Ico 1 (M + 1)) (fun i => BadN N ∩ E.first i)
    _ ≤ (∑ i ∈ Finset.Ico 1 (M + 1), (mu p ({X : Seq | X 1 ≠ .flex} ∩ E.first i)).toReal *
          (mu p (BadN (N - M))).toReal) + (mu p (Nore p M)).toReal := by
        gcongr with i hi; exact hterm i hi
    _ ≤ (mu p {X | X 1 ≠ .flex}).toReal * (mu p (BadN (N - M))).toReal +
          (mu p (Nore p M)).toReal := by
        rw [← Finset.sum_mul]; gcongr

lemma measure_flex_ne (hp : 0 < (p : ℝ)) : (mu p {X : Seq | X 1 ≠ .flex}).toReal < 1 := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℤ => symLaw p) 1
  have hmeas : MeasurableSet {s : Sym | s ≠ .flex} := MeasurableSet.of_discrete
  have hmeas' : MeasurableSet {s : Sym | s = .flex} := MeasurableSet.of_discrete
  have hF : mu p {X : Seq | X 1 = .flex} = ENNReal.ofReal (p / 2) := by
    calc mu p {X : Seq | X 1 = .flex}
        = (mu p).map (fun X : Seq => X 1) {s : Sym | s = .flex} := by
          rw [Measure.map_apply (measurable_pi_apply 1) hmeas']; rfl
      _ = symLaw p {Sym.flex} := by unfold mu; rw [hmap]; rfl
      _ = ENNReal.ofReal (p / 2) := by
          rw [Sheffield.Proved.SE.symLaw_singleton]; rfl
  have hc : {X : Seq | X 1 ≠ .flex} = {X : Seq | X 1 = .flex}ᶜ := by ext; simp
  have hle : ENNReal.ofReal ((p : ℝ) / 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [p.2.2])
  have hm1 : MeasurableSet {X : Seq | X 1 = .flex} := measurableSet_coord {s | s = .flex}
  rw [hc, measure_compl hm1 (measure_ne_top _ _), measure_univ, hF,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity)]
  linarith

/-- `P(⋂_N Bad_N) = 0`: a.s. some renewal time is followed by an `F`. -/
theorem measure_Bad_eq_zero (hp : 0 < (p : ℝ))
    (hdiv : ¬ Summable fun k => (mu p ((noBurgerEvents p).Ev 0 k)).toReal) :
    mu p (⋂ N, BadN N) = 0 := by
  set E := noBurgerEvents p
  set a := (mu p {X : Seq | X 1 ≠ .flex}).toReal
  have ha := measure_flex_ne p hp
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  set r := (mu p (⋂ N, BadN N)).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  -- convergence of `P(Bad_N)` and of `P(no renewal in [1,M])`
  have hBt : Tendsto (fun N => (mu p (BadN N)).toReal) atTop (𝓝 r) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun N => (measurableSet_BadN N).nullMeasurableSet)
        BadN_anti ⟨0, measure_ne_top (mu p) _⟩)
  have hNanti : Antitone (Nore p) := by
    intro M M' hM X hX
    simp only [Nore, Set.mem_iInter] at hX ⊢
    intro k hk; exact hX k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans hM⟩)
  have hNmeas : ∀ M, MeasurableSet (Nore p M) := fun M =>
    Finset.measurableSet_biInter _ fun k _ => (E.measurableSet_Ev 0 k).compl
  have hN0 : mu p (⋂ M, Nore p M) = 0 := by
    have hsub : (⋂ M, Nore p M) ⊆ E.Rᶜ := by
      intro X hX hR
      simp only [IntervalEvents.R, Set.mem_iUnion, Set.mem_Ici, exists_prop] at hR
      obtain ⟨k, hk, hXk⟩ := hR
      simp only [Nore, Set.mem_iInter] at hX
      exact hX k k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩) hXk
    have hRm : MeasurableSet E.R :=
      MeasurableSet.biUnion (Set.to_countable _) fun k _ => E.measurableSet_Ev 0 k
    refine measure_mono_null hsub ?_
    rw [measure_compl hRm (measure_ne_top _ _), E.measure_R_eq_one hdiv, measure_univ, tsub_self]
  have hNt : Tendsto (fun M => (mu p (Nore p M)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun M => (hNmeas M).nullMeasurableSet) hNanti
        ⟨0, measure_ne_top (mu p) _⟩)
    rwa [hN0, ENNReal.toReal_zero] at this
  -- `(1 − a) r ≤ 2ε` for all `ε > 0`
  have key : ∀ ε > 0, (1 - a) * r ≤ 2 * ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (hBt.eventually (gt_mem_nhds (by linarith : r < r + ε))).exists
    obtain ⟨M₀, hM₀⟩ := (hNt.eventually (gt_mem_nhds hε)).exists
    have h1 : r ≤ (mu p (BadN (N₀ + M₀))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.iInter_subset _ _))
    have h2 := measure_BadN_le p (M := M₀) (N := N₀ + M₀) (by omega)
    rw [show N₀ + M₀ - M₀ = N₀ by omega] at h2
    have h3 : a * (mu p (BadN N₀)).toReal ≤ a * (r + ε) := mul_le_mul_of_nonneg_left hN₀.le ha0
    nlinarith
  have hle : (1 - a) * r ≤ 0 := by
    by_contra h; push Not at h
    have := key ((1 - a) * r / 4) (by positivity)
    linarith
  have hr : r = 0 := by
    have : 0 < 1 - a := by linarith
    nlinarith
  exact (ENNReal.toReal_eq_zero_iff _).1 hr |>.resolve_right (measure_ne_top _ _)

/-- **Proposition `prop-infinite-F`, third assertion** (from the lower bound of Lemma
`prop-X-asymp`): a.s. the order list of `X(1,i)` contains arbitrarily many `F`'s, i.e.
`X(1,∞)` contains infinitely many `F`-symbols. (Orders of `X(1,i)` are never removed as `i`
grows: `window_orders_prefix`.) -/
theorem infinite_flex (hp : 0 < (p : ℝ))
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p {X | (window X (-(n : ℤ)) (-1)).burgers = []}).toReal) :
    ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex := by
  set E := noBurgerEvents p
  have hμ := coneMu_lt_one hp
  obtain ⟨c, hc, h⟩ := hlow (1 - coneMu p) (by linarith)
  have hdiv : ¬ Summable fun k => (mu p (E.Ev 0 k)).toReal := by
    refine not_summable_of_lower (β := 1) hc le_rfl (fun n hn => ?_)
    have := h n hn
    rw [measure_window_back p (fun r => r.burgers = []) n] at this
    convert this using 2
    · ring_nf
    · simp [E, noBurgerEvents]
  have hBad := measure_Bad_eq_zero p hp hdiv
  have hGood : ∀ a : ℕ, ∀ᵐ X ∂(mu p), (fun (n : ℤ) => X (n + a)) ∉ ⋂ N, BadN N := by
    intro a
    have hm : MeasurableSet (⋂ N, BadN N) := MeasurableSet.iInter fun N => measurableSet_BadN N
    rw [ae_iff]
    simp only [not_not]
    have := (E.mp a).measure_preimage hm.nullMeasurableSet
    rw [hBad] at this
    exact this
  rw [← ae_all_iff] at hGood
  filter_upwards [hGood] with X hX
  have claim : ∀ m : ℕ, ∃ i : ℕ, (window X 1 i).burgers = [] ∧
      m ≤ (window X 1 i).orders.count .flex := by
    intro m
    induction m with
    | zero => exact ⟨0, window_one_zero X, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨i, hi, hcount⟩ := ih
      have hXi := hX i
      simp only [Set.mem_iInter, not_forall] at hXi
      obtain ⟨N, hN⟩ := hXi
      simp only [BadN, Set.mem_ofPred_eq, not_forall, not_not, exists_prop] at hN
      obtain ⟨k, -, hwk, hFk⟩ := hN
      have hEv : X ∈ E.Ev i k := by rw [E.shift]; exact (mem_nb0 p _ _).2 hwk
      have h0 : (window X 1 ((i + k : ℕ) : ℤ)).burgers = [] :=
        (mem_nb0 p _ _).1 ((E.concat X i k ((mem_nb0 p _ _).2 hi)).2 hEv)
      have hF : X (((i + k : ℕ) : ℤ) + 1) = .flex := by
        convert hFk using 2; push_cast; ring
      have hstep := window_succ X (i + k)
      rw [hF] at hstep
      have hfill : Reduced.step (window X 1 ((i + k : ℕ) : ℤ)) .flex =
          ⟨(window X 1 ((i + k : ℕ) : ℤ)).orders ++ [.flex], []⟩ := by
        simp only [Reduced.step, Reduced.fill, h0]
        rfl
      rw [hfill] at hstep
      refine ⟨i + k + 1, ?_, ?_⟩
      · rw [show ((i + k + 1 : ℕ) : ℤ) = ((i + k : ℕ) : ℤ) + 1 by push_cast; ring, hstep]
      · rw [show ((i + k + 1 : ℕ) : ℤ) = ((i + k : ℕ) : ℤ) + 1 by push_cast; ring, hstep]
        simp only [List.count_append, List.count_singleton_self]
        have hpre := window_orders_prefix X i k
        have := hpre.sublist.count_le Demand.flex
        simp only [Nat.cast_add] at this hcount ⊢
        omega
  intro m
  obtain ⟨i, -, hi⟩ := claim m
  exact ⟨i, hi⟩

end Flex

end GMS
