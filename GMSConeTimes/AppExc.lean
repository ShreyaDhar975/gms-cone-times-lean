import GMSConeTimes.AppAF
import GMSConeTimes.FSymMain

/-!
# Appendix A: pre-burger intervals (Definition `def-ancestor`)

* `PreB X k`: `X_{k+1}` is a burger (`k` is a pre-burger time); `φ̄(k) = phiB X k`, the smallest
  `j ≥ k+1` with `X(k+1, j)` containing an order (`HasPhiB`: it exists).
* `AppB X i k`: `k` is a pre-burger time and `X(k+1, i−1)` has no orders, i.e. `i ≤ φ̄(k)`
  (`appB_iff`).
* `laminarB` (observation 3): for pre-burger times `k < k' < φ̄(k)`, `φ̄(k') ≤ φ̄(k)` (the right
  endpoints may coincide).
* `dB_le_of_appB` (observation 4): `n⁻¹ k` is a weak forward cone time of the walk on
  `[k, φ̄(k) − 1]`.
* `KinB X i n`: the smallest `k ∈ [i − n, i − 1]` with `AppB X i k` (the outermost pre-burger
  interval straddling `i`), else `i`. Then `P_n` of Lemma `prop-ancestor-symmetry` is `−KinB X 0 n`
  up to the shift by one (`X(−P_n, −1)` has no orders iff `AppB X 0 (−P_n − 1)`).
* `count_badB`: the counting lemma behind `prop-ancestor-symmetry`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

/-! ### Pre-burger times and `φ̄` -/

def PreB (X : Seq) (k : ℤ) : Prop := ∃ b, X (k + 1) = .burger b

def AppB (X : Seq) (i k : ℤ) : Prop := PreB X k ∧ (window X (k + 1) (i - 1)).orders = []

def HasPhiB (X : Seq) (k : ℤ) : Prop := ∃ j, k + 1 ≤ j ∧ (window X (k + 1) j).orders ≠ []

/-- `φ̄(k)`. -/
def phiB (X : Seq) (k : ℤ) : ℤ := sInf {j : ℤ | k + 1 ≤ j ∧ (window X (k + 1) j).orders ≠ []}

lemma phiB_spec {X : Seq} {k : ℤ} (h : HasPhiB X k) :
    k + 1 ≤ phiB X k ∧ (window X (k + 1) (phiB X k)).orders ≠ [] ∧
      ∀ j, k + 1 ≤ j → j < phiB X k → (window X (k + 1) j).orders = [] := by
  have hbdd : BddBelow {j : ℤ | k + 1 ≤ j ∧ (window X (k + 1) j).orders ≠ []} :=
    ⟨k + 1, fun j hj => hj.1⟩
  obtain ⟨j, hj⟩ := h
  have hmem := Int.csInf_mem ⟨j, hj⟩ hbdd
  refine ⟨hmem.1, hmem.2, fun j' h1 h2 => ?_⟩
  by_contra hne
  have := csInf_le hbdd ⟨h1, hne⟩
  exact absurd h2 (not_lt.2 this)

/-- `AppB X i k ↔ i ≤ φ̄(k)`. -/
theorem appB_iff {X : Seq} {i k : ℤ} (hk : k < i) (hP : PreB X k) (hφ : HasPhiB X k) :
    AppB X i k ↔ i ≤ phiB X k := by
  obtain ⟨h1, h2, h3⟩ := phiB_spec hφ
  constructor
  · rintro ⟨-, hw⟩
    by_contra hc; push Not at hc
    exact orders_ne_nil_mono h2 (by omega) hw
  · intro hle
    refine ⟨hP, ?_⟩
    rcases lt_or_ge (i - 1) (k + 1) with hlt | hge
    · rw [PS.window_empty X hlt]; rfl
    · exact h3 _ hge (by omega)

/-- **Laminarity** (observation 3). -/
theorem laminarB {X : Seq} {k k' : ℤ} (hkk : k < k') (hφ : HasPhiB X k) (hφ' : HasPhiB X k')
    (hk' : k' < phiB X k) : phiB X k' ≤ phiB X k := by
  obtain ⟨h1, h2, h3⟩ := phiB_spec hφ
  have h0 : (window X (k + 1) (phiB X k - 1)).orders = [] := by
    rcases lt_or_ge (phiB X k - 1) (k + 1) with hlt | hge
    · rw [PS.window_empty X hlt]; rfl
    · exact h3 _ hge (by omega)
  have hord := order_appended (by omega) h0 h2 (k := k' + 1) (by omega) (by omega)
  have hbdd : BddBelow {j : ℤ | k' + 1 ≤ j ∧ (window X (k' + 1) j).orders ≠ []} :=
    ⟨k' + 1, fun j hj => hj.1⟩
  exact csInf_le hbdd ⟨by omega, hord⟩

/-- **Observation 4**: the walk does not go below its value at a pre-burger time `k` before
`φ̄(k)`. -/
lemma dB_le_of_noOrd {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {a t : ℤ}
    (hat : a ≤ t + 1) (h : (window X a t).orders = []) : dB X b (a - 1) ≤ dB X b t := by
  have h1 := cO_add_cF_ge hX b a (t - a + 1).toNat
  rw [show a + ((t - a + 1).toNat : ℤ) - 1 = t by omega] at h1
  have hO : cO (window X a t) b = 0 := by simp [cO, h]
  have hF : cF (window X a t) = 0 := by simp [cF, h]
  simp only [hO, hF, Nat.cast_zero, add_zero] at h1
  have : dB X b (a - 1) - dB X b t ≤ 0 := by exact_mod_cast h1
  omega

lemma dB_le_of_appB {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {i k s : ℤ}
    (h : AppB X i k) (hs1 : k ≤ s) (hs2 : s ≤ i - 1) : dB X b k ≤ dB X b s := by
  have hw : (window X (k + 1) s).orders = [] := by
    by_contra hne
    exact orders_ne_nil_mono hne hs2 h.2
  have := dB_le_of_noOrd hX b (show k + 1 ≤ s + 1 by omega) hw
  rwa [show k + 1 - 1 = k by ring] at this

/-! ### `K_i^n` for pre-burger intervals -/

open scoped Classical in
/-- The smallest `k ∈ [i − n, i − 1]` with `AppB X i k`, else `i`. -/
def KinB (X : Seq) (i : ℤ) (n : ℕ) : ℤ :=
  if h : ((Finset.Icc (i - n) (i - 1)).filter (AppB X i)).Nonempty then
    ((Finset.Icc (i - n) (i - 1)).filter (AppB X i)).min' h
  else i

lemma KinB_spec {X : Seq} {i : ℤ} {n : ℕ} (h : KinB X i n ≠ i) :
    i - n ≤ KinB X i n ∧ KinB X i n ≤ i - 1 ∧ AppB X i (KinB X i n) ∧
      ∀ k, i - n ≤ k → k ≤ i - 1 → AppB X i k → KinB X i n ≤ k := by
  classical
  unfold KinB at h ⊢
  split_ifs at h ⊢ with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨hmem.1.1, hmem.1.2, hmem.2, fun k hk1 hk2 hk => ?_⟩
    exact Finset.min'_le _ k (by simp [hk1, hk2, hk])
  · exact absurd rfl h

lemma KinB_ne_of {X : Seq} {i k : ℤ} {n : ℕ} (hk1 : i - n ≤ k) (hk2 : k ≤ i - 1)
    (hk : AppB X i k) : KinB X i n ≠ i := by
  classical
  unfold KinB
  rw [dif_pos ⟨k, by simp [hk1, hk2, hk]⟩]
  have := Finset.min'_le ((Finset.Icc (i - n) (i - 1)).filter (AppB X i)) k
    (by simp [hk1, hk2, hk])
  omega

/-! ### The events `A_i^n(ε)` -/

variable (X : Seq) (n : ℕ)

def A0B (i : ℤ) : Prop := KinB X i n ≠ i ∧ HasPhiB X (KinB X i n)

/-- `A_i^n(ε)`: the right part of the interval is at least `ε` times its length. -/
def AεB (ε : ℝ) (i : ℤ) : Prop :=
  A0B X n i ∧ ε * ((phiB X (KinB X i n) : ℝ) - KinB X i n) ≤ (phiB X (KinB X i n) : ℝ) - i

def ShB (L : ℕ) (i : ℤ) : Prop := A0B X n i ∧ phiB X (KinB X i n) - KinB X i n < L

variable {X n}

lemma A0B_facts {i : ℤ} (h : A0B X n i) :
    i - n ≤ KinB X i n ∧ KinB X i n ≤ i - 1 ∧ PreB X (KinB X i n) ∧
      i ≤ phiB X (KinB X i n) ∧ HasPhiB X (KinB X i n) := by
  obtain ⟨h1, h2, h3, h4⟩ := KinB_spec h.1
  exact ⟨h1, h2, h3.1, (appB_iff (by omega) h3.1 h.2).1 h3, h.2⟩

/-- Distinct values of `KinB` give disjoint intervals `(k, φ̄(k)]`. -/
lemma disjointB_of_ne {i i' : ℤ} (hi : i ≤ -1) (hi' : i' ≤ -1) (hA : A0B X n i) (hA' : A0B X n i')
    (hK : -(n : ℤ) ≤ KinB X i n) (hlt : KinB X i n < KinB X i' n) :
    phiB X (KinB X i n) ≤ KinB X i' n := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0B_facts hA
  obtain ⟨b1, b2, b3, b4, b5⟩ := A0B_facts hA'
  by_contra hc
  push Not at hc
  have hle := laminarB hlt a5 b5 hc
  have happ : AppB X i' (KinB X i n) := (appB_iff (by omega) a3 a5).2 (b4.trans hle)
  have := (KinB_spec hA'.1).2.2.2 _ (by omega) (by omega) happ
  omega

open scoped Classical in
/-- **Counting lemma** for pre-burger intervals. -/
theorem count_badB {M : ℕ} (hMn : M ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {L : ℕ} (hL : 1 ≤ L)
    (hK : ∀ i ∈ Finset.Icc (-(M : ℤ)) (-1), -(n : ℤ) ≤ KinB X i n) :
    (((Finset.Icc (-(M : ℤ)) (-1)).filter (A0B X n)).card : ℝ) ≤
      ((Finset.Icc (-(M : ℤ)) (-1)).filter (AεB X n ε)).card +
        ((Finset.Icc (-(M : ℤ)) (-1)).filter (ShB X n L)).card + (2 * ε + 1 / L) * n + 1 := by
  set R := Finset.Icc (-(M : ℤ)) (-1)
  set S := R.filter (fun i => A0B X n i ∧ ¬ AεB X n ε i ∧ ¬ ShB X n L i)
  have hsplit : (R.filter (A0B X n)).card ≤
      (R.filter (AεB X n ε)).card + (R.filter (ShB X n L)).card + S.card := by
    have h1 : R.filter (A0B X n) ⊆ R.filter (AεB X n ε) ∪ R.filter (ShB X n L) ∪ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union, S] at hi ⊢
      by_cases ha : AεB X n ε i
      · exact Or.inl (Or.inl ⟨hi.1, ha⟩)
      · by_cases hs : ShB X n L i
        · exact Or.inl (Or.inr ⟨hi.1, hs⟩)
        · exact Or.inr ⟨hi.1, hi.2, ha, hs⟩
    refine (Finset.card_le_card h1).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  set K : ℤ → ℤ := fun i => KinB X i n
  set φ : ℤ → ℤ := fun k => phiB X k
  set V := S.image K
  have hSfacts : ∀ i ∈ S, -(M : ℤ) ≤ i ∧ i ≤ -1 ∧ A0B X n i ∧
      (φ (K i) : ℝ) - i < ε * ((φ (K i) : ℝ) - K i) ∧ (L : ℤ) ≤ φ (K i) - K i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, S, R] at hi
    obtain ⟨⟨h1, h2⟩, hA, hnA, hnS⟩ := hi
    refine ⟨h1, h2, hA, ?_, ?_⟩
    · by_contra hc; push Not at hc; exact hnA ⟨hA, hc⟩
    · by_contra hc; push Not at hc; exact hnS ⟨hA, hc⟩
  have hVfacts : ∀ k ∈ V, ∃ i ∈ S, K i = k := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk; exact ⟨i, hi, rfl⟩
  have hdisj : ∀ k ∈ V, ∀ k' ∈ V, k < k' → φ k ≤ k' := by
    intro k hk k' hk' hlt
    obtain ⟨i, hi, rfl⟩ := hVfacts k hk
    obtain ⟨i', hi', rfl⟩ := hVfacts k' hk'
    obtain ⟨h1, h2, hA, -⟩ := hSfacts i hi
    obtain ⟨h1', h2', hA', -⟩ := hSfacts i' hi'
    exact disjointB_of_ne h2 h2' hA hA' (hK i (by simp [R]; omega)) hlt
  have hVle : ∀ k ∈ V, -(n : ℤ) ≤ k ∧ k < φ k ∧ (L : ℤ) ≤ φ k - k ∧ k ≤ -2 := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := hVfacts k hk
    obtain ⟨h1, h2, hA, -, hL'⟩ := hSfacts i hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := A0B_facts hA
    exact ⟨hK i (by simp [R]; omega), by change KinB X i n < phiB X (KinB X i n); omega, hL',
      by change KinB X i n ≤ -2; omega⟩
  -- fibers
  have hfib : ∀ k ∈ V, S.filter (fun i => K i = k) ⊆
      Finset.Ioc (⌊(φ k : ℝ) - ε * ((φ k : ℝ) - k)⌋) (min (φ k) (-1)) := by
    intro k hk i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiS, rfl⟩ := hi
    obtain ⟨h1, h2, hA, hbad, -⟩ := hSfacts i hiS
    obtain ⟨a1, a2, a3, a4, a5⟩ := A0B_facts hA
    simp only [Finset.mem_Ioc]
    refine ⟨?_, le_min a4 h2⟩
    rw [Int.floor_lt]
    linarith
  have hIoc : ∀ (x : ℝ) (b : ℤ), (((Finset.Ioc ⌊x⌋ b).card : ℕ) : ℝ) ≤ max 0 (b - x + 1) := by
    intro x b
    rw [Int.card_Ioc]
    rcases le_or_gt (b - ⌊x⌋) 0 with h0 | h0
    · rw [Int.toNat_of_nonpos h0]; simp
    · rw [show (((b - ⌊x⌋).toNat : ℕ) : ℝ) = ((b - ⌊x⌋ : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0.le]]
      push_cast
      have := Int.lt_floor_add_one x
      exact le_max_of_le_right (by linarith)
  have hcard1 : ∀ k ∈ V, φ k ≤ -1 →
      ((S.filter (fun i => K i = k)).card : ℝ) ≤ (ε + 1 / L) * ((φ k : ℝ) - k) := by
    intro k hk hφ
    have h1 := Finset.card_le_card (hfib k hk)
    rw [min_eq_left hφ] at h1
    have h2 := hIoc ((φ k : ℝ) - ε * ((φ k : ℝ) - k)) (φ k)
    have hLk : (L : ℝ) ≤ (φ k : ℝ) - k := by exact_mod_cast (hVle k hk).2.2.1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hkφ : (0 : ℝ) ≤ (φ k : ℝ) - k := le_trans hL0.le hLk
    have h3 : (1 : ℝ) ≤ 1 / L * ((φ k : ℝ) - k) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL0]; linarith
    calc ((S.filter (fun i => K i = k)).card : ℝ)
        ≤ (((Finset.Ioc ⌊(φ k : ℝ) - ε * ((φ k : ℝ) - k)⌋ (φ k)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ max 0 ((φ k : ℝ) - ((φ k : ℝ) - ε * ((φ k : ℝ) - k)) + 1) := h2
      _ = ε * ((φ k : ℝ) - k) + 1 := by
          rw [max_eq_right (by nlinarith)]; ring
      _ ≤ _ := by nlinarith
  have hcard0 : ∀ k ∈ V, ¬ φ k ≤ -1 → ((S.filter (fun i => K i = k)).card : ℝ) ≤ ε * n := by
    intro k hk hφ
    push Not at hφ
    have h1 := Finset.card_le_card (hfib k hk)
    rw [min_eq_right (by omega : (-1 : ℤ) ≤ φ k)] at h1
    have h2 := hIoc ((φ k : ℝ) - ε * ((φ k : ℝ) - k)) (-1)
    have hφ' : (0 : ℝ) ≤ φ k := by exact_mod_cast (show (0 : ℤ) ≤ φ k by omega)
    have hkn : -(n : ℝ) ≤ k := by exact_mod_cast (hVle k hk).1
    calc ((S.filter (fun i => K i = k)).card : ℝ)
        ≤ (((Finset.Ioc ⌊(φ k : ℝ) - ε * ((φ k : ℝ) - k)⌋ (-1)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ max 0 (((-1 : ℤ) : ℝ) - ((φ k : ℝ) - ε * ((φ k : ℝ) - k)) + 1) := h2
      _ ≤ max 0 (ε * (-(k : ℝ))) := by
          refine max_le_max le_rfl ?_
          push_cast
          nlinarith
      _ ≤ ε * n := max_le (by positivity) (by nlinarith)
  set V1 := V.filter (fun k => φ k ≤ -1)
  set V0 := V.filter (fun k => ¬ φ k ≤ -1)
  have hV0 : V0.card ≤ 1 := by
    refine Finset.card_le_one.2 fun k hk k' hk' => ?_
    simp only [Finset.mem_filter, V0] at hk hk'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdisj k hk.1 k' hk'.1 h
      have := (hVle k' hk'.1).2.2.2
      omega
    · have := hdisj k' hk'.1 k hk.1 h
      have := (hVle k hk.1).2.2.2
      omega
  have hsumI : (∑ k ∈ V1, ((φ k : ℝ) - k)) ≤ n := by
    have hpw : (V1 : Set ℤ).PairwiseDisjoint (fun k => Finset.Ioc k (φ k)) := by
      intro k hk k' hk' hne
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, V1] at hk hk'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Ioc] at hx hx'
      rcases lt_or_gt_of_ne hne with h | h
      · have := hdisj k hk.1 k' hk'.1 h; omega
      · have := hdisj k' hk'.1 k hk.1 h; omega
    have hsub : V1.biUnion (fun k => Finset.Ioc k (φ k)) ⊆ Finset.Ioc (-(n : ℤ)) (-1) := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_filter, V1] at hx ⊢
      obtain ⟨k, ⟨hkV, hφ⟩, h1, h2⟩ := hx
      have := (hVle k hkV).1
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpw, Int.card_Ioc] at hc
    have heq : ∀ k ∈ V1, ((φ k : ℝ) - k) = (((Finset.Ioc k (φ k)).card : ℕ) : ℝ) := by
      intro k hk
      rw [Int.card_Ioc]
      have := (hVle k (Finset.mem_filter.1 hk).1).2.1
      rw [show (((φ k - k).toNat : ℕ) : ℝ) = ((φ k - k : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast; ring
    rw [Finset.sum_congr rfl heq]
    have : ((∑ k ∈ V1, (Finset.Ioc k (φ k)).card : ℕ) : ℝ) ≤ ((-1 - -(n : ℤ)).toNat : ℝ) := by
      exact_mod_cast hc
    push_cast at this
    refine this.trans ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [show ((-1 - -(n : ℤ)).toNat : ℝ) = ((n : ℤ) - 1 : ℤ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; ring_nf]
      push_cast; linarith
  have hS : (S.card : ℝ) ≤ (2 * ε + 1 / L) * n := by
    rw [Finset.card_eq_sum_card_image K S]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not V (fun k => φ k ≤ -1)]
    have h1 : ∑ k ∈ V1, ((S.filter (fun i => K i = k)).card : ℝ) ≤
        ∑ k ∈ V1, (ε + 1 / L) * ((φ k : ℝ) - k) :=
      Finset.sum_le_sum fun k hk => hcard1 k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2
    have h0 : ∑ k ∈ V0, ((S.filter (fun i => K i = k)).card : ℝ) ≤ ∑ k ∈ V0, ε * n :=
      Finset.sum_le_sum fun k hk => hcard0 k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2
    rw [← Finset.mul_sum] at h1
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    have hV0' : (V0.card : ℝ) ≤ 1 := by exact_mod_cast hV0
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hεn : 0 ≤ ε * n := by positivity
    have : (V0.card : ℝ) * (ε * n) ≤ ε * n := by nlinarith
    have hpos : 0 ≤ ε + 1 / (L : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsumI hpos
    change ∑ k ∈ V1, _ + ∑ k ∈ V0, _ ≤ _
    nlinarith
  have hsplit' : (((R.filter (A0B X n)).card : ℕ) : ℝ) ≤
      (R.filter (AεB X n ε)).card + (R.filter (ShB X n L)).card + S.card := by
    exact_mod_cast hsplit
  linarith

end AO
end GMS
