import GMSConeTimes.XAsymp

/-!
# `F`-excursions, in terms of reduced windows

The paper works with the match function `φ` of an `F`. Here everything is phrased through
reduced windows of the word, which is what the probabilistic arguments use.

* `Present X p t`: the burger at `p` has not been consumed by time `t ≥ p`, i.e. no order and no
  `F` of `X(p+1, t)` can take it.
* `window_burger_iff`: `X(a,t)` has a burger iff some `p ∈ [a,t]` carries a burger present at `t`.
* `AppF X i j`: `X_j = F` and `X(i+1, j−1)` has no burgers, i.e. the `F` at `j` is added to the
  order stack of `X(i+1, ·)` (its match lies at or before `i`).
* `phiF X j`: for an `F` at `j`, the largest `p < j` whose burger is present at `j − 1` (the top of
  the burger stack), which is `φ(j)`.
* `appF_iff`: `AppF X i j ↔ φ(j) ≤ i` (for `i < j`).
* `noncross`: the intervals `[φ(j), j]` of two `F`'s are nested or disjoint.

FAITHFULNESS NOTE: `phiF X j` is the paper's `φ(j)` for `X_j = F` (the `F` consumes the most recent
burger still present); we do not identify it with Sheffield's `phi`, since only the window
characterization is used.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace GMS
namespace FS

open XA

/-! ### Present burgers -/

/-- The burger at `p` is still present at time `t`. -/
def Present (X : Seq) (p t : ℤ) : Prop :=
  ∃ b, X p = .burger b ∧ cO (window X (p + 1) t) b = 0 ∧ cF (window X (p + 1) t) = 0

lemma reduce_cons (x : Sym) (w : List Sym) : reduce (x :: w) = Reduced.stepLeft x (reduce w) :=
  (Sheffield.Proved.stepLeft_reduce x w).symm

lemma window_cons (X : Seq) {a t : ℤ} (h : a ≤ t) :
    window X a t = Reduced.stepLeft (X a) (window X (a + 1) t) := by
  unfold window; rw [Sheffield.Proved.segment_cons X a t h, reduce_cons]

lemma extractFirst_none_iff_counts (r : Reduced) (b : Burger) :
    extractFirst (fun o : Demand => o.fills b) r.orders = none ↔ cO r b = 0 ∧ cF r = 0 := by
  constructor
  · intro h
    have hall := Sheffield.Proved.extractFirst_none _ _ h
    constructor
    · exact List.count_eq_zero.2 fun hm => by have := hall _ hm; simp [Demand.fills] at this
    · exact List.count_eq_zero.2 fun hm => by have := hall _ hm; simp [Demand.fills] at this
  · rintro ⟨h1, h2⟩
    rcases he : extractFirst (fun o : Demand => o.fills b) r.orders with _ | ⟨o, l'⟩
    · rfl
    · exfalso
      obtain ⟨l1, l2, hl, -, hP, -⟩ := Sheffield.Proved.extractFirst_spec _ _ _ _ he
      have hmem : o ∈ r.orders := by rw [hl]; simp
      rcases o with c | _
      · have : c = b := by simpa [Demand.fills] using hP
        subst this
        exact absurd h1 (by simp only [cO]; exact (List.count_pos_iff.2 hmem).ne')
      · exact absurd h2 (by simp only [cF]; exact (List.count_pos_iff.2 hmem).ne')

/-- `X(a, t)` has a burger iff some burger in `[a, t]` is still present at `t`. -/
theorem window_burger_iff (X : Seq) (m : ℕ) (a : ℤ) :
    (window X a (a + m - 1)).burgers ≠ [] ↔
      ∃ p, a ≤ p ∧ p ≤ a + m - 1 ∧ Present X p (a + m - 1) := by
  induction m generalizing a with
  | zero =>
    have : window X a (a + (0 : ℕ) - 1) = Reduced.empty := by
      simp [window, Sheffield.segment]; rfl
    rw [this]
    simp only [Reduced.empty, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro p h1 h2; push_cast at h2; omega
  | succ m ih =>
    set t := a + ((m + 1 : ℕ) : ℤ) - 1
    have ht : t = (a + 1) + (m : ℤ) - 1 := by simp only [t]; push_cast; ring
    rw [window_cons X (by simp only [t]; push_cast; omega)]
    rcases hx : X a with b | b | _
    · simp only [Reduced.stepLeft]
      rcases he : extractFirst (fun o : Demand => o.fills b) (window X (a + 1) t).orders with
        _ | ⟨o, l'⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        exact ⟨a, le_rfl, by simp only [t]; push_cast; omega,
          b, hx, (extractFirst_none_iff_counts _ b).1 he⟩
      · simp only
        rw [ht, ih (a + 1), ← ht]
        constructor
        · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, by omega, h2, h3⟩
        · rintro ⟨p, h1, h2, ⟨b', hb', h3⟩⟩
          refine ⟨p, ?_, h2, b', hb', h3⟩
          rcases (lt_or_eq_of_le h1) with h | h
          · omega
          · exfalso
            subst h
            rw [hx] at hb'
            cases hb'
            have := (extractFirst_none_iff_counts _ b).2 h3
            rw [he] at this; cases this
    · simp only [Reduced.stepLeft]
      rw [ht, ih (a + 1), ← ht]
      constructor
      · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, by omega, h2, h3⟩
      · rintro ⟨p, h1, h2, ⟨b', hb', h3⟩⟩
        refine ⟨p, ?_, h2, b', hb', h3⟩
        rcases (lt_or_eq_of_le h1) with h | h
        · omega
        · subst h; rw [hx] at hb'; cases hb'
    · simp only [Reduced.stepLeft]
      rw [ht, ih (a + 1), ← ht]
      constructor
      · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, by omega, h2, h3⟩
      · rintro ⟨p, h1, h2, ⟨b', hb', h3⟩⟩
        refine ⟨p, ?_, h2, b', hb', h3⟩
        rcases (lt_or_eq_of_le h1) with h | h
        · omega
        · subst h; rw [hx] at hb'; cases hb'

/-- Version with arbitrary endpoints `a ≤ t + 1`. -/
theorem window_burger_iff' (X : Seq) {a t : ℤ} (h : a ≤ t + 1) :
    (window X a t).burgers ≠ [] ↔ ∃ p, a ≤ p ∧ p ≤ t ∧ Present X p t := by
  have := window_burger_iff X (t - a + 1).toNat a
  rwa [show a + ((t - a + 1).toNat : ℤ) - 1 = t by omega] at this

lemma window_split (X : Seq) {a c t : ℤ} (h1 : a ≤ c + 1) (h2 : c ≤ t) :
    window X a t = reduce (segment X a c ++ segment X (c + 1) t) := by
  unfold window; rw [Sheffield.Proved.segment_append X a c t h1 h2]

/-- Presence is monotone in time. -/
lemma present_mono {X : Seq} {p t t' : ℤ} (h : Present X p t') (hpt : p ≤ t) (htt : t ≤ t') :
    Present X p t := by
  obtain ⟨b, hb, h1, h2⟩ := h
  refine ⟨b, hb, ?_, ?_⟩
  · have := cO_le_uv (segment X (p + 1) t) (segment X (t + 1) t') b
    rw [← window_split X (by omega) htt] at this
    exact Nat.eq_zero_of_le_zero (this.trans h1.le)
  · have := cF_le_uv (segment X (p + 1) t) (segment X (t + 1) t')
    rw [← window_split X (by omega) htt] at this
    exact Nat.eq_zero_of_le_zero (this.trans h2.le)

/-- Burgers of a later sub-window survive in a longer window. -/
lemma burgers_ne_of_suffix {X : Seq} {a c t : ℤ} (h1 : a ≤ c) (h2 : c ≤ t + 1)
    (h : (window X c t).burgers ≠ []) : (window X a t).burgers ≠ [] := by
  rw [window_split X (show a ≤ (c - 1) + 1 by omega) (show c - 1 ≤ t by omega)]
  rw [show c - 1 + 1 = c by ring]
  rw [XA.reduce_uv]
  simp only [ne_eq, List.append_eq_nil_iff, not_and_or]
  right; exact h

/-! ### Appended `F`'s and `φ` -/

/-- The `F` at `j` is appended to the order stack of `X(i+1, ·)`. -/
def AppF (X : Seq) (i j : ℤ) : Prop := X j = .flex ∧ (window X (i + 1) (j - 1)).burgers = []

/-- Some burger is present at time `j − 1`, at a position `< j`. -/
def HasPhi (X : Seq) (j : ℤ) : Prop := ∃ p, p < j ∧ Present X p (j - 1)

/-- `φ(j)`: the position of the top present burger at time `j − 1`. -/
def phiF (X : Seq) (j : ℤ) : ℤ := sSup {p : ℤ | p < j ∧ Present X p (j - 1)}

lemma phiF_spec {X : Seq} {j : ℤ} (h : HasPhi X j) :
    phiF X j < j ∧ Present X (phiF X j) (j - 1) ∧
      ∀ p, p < j → Present X p (j - 1) → p ≤ phiF X j := by
  have hbdd : BddAbove {p : ℤ | p < j ∧ Present X p (j - 1)} := ⟨j, fun p hp => hp.1.le⟩
  obtain ⟨q, hq⟩ := h
  have hmem := Int.csSup_mem ⟨q, hq⟩ hbdd
  exact ⟨hmem.1, hmem.2, fun p hp hpr => le_csSup hbdd ⟨hp, hpr⟩⟩

/-- `AppF X i j ↔ φ(j) ≤ i`, for an `F` at `j` with `i < j`. -/
theorem appF_iff {X : Seq} {i j : ℤ} (hij : i < j) (hF : X j = .flex) (hφ : HasPhi X j) :
    AppF X i j ↔ phiF X j ≤ i := by
  obtain ⟨h1, h2, h3⟩ := phiF_spec hφ
  constructor
  · rintro ⟨-, hw⟩
    by_contra hc; push Not at hc
    have : (window X (i + 1) (j - 1)).burgers ≠ [] :=
      (window_burger_iff' X (by omega)).2 ⟨phiF X j, by omega, by omega, h2⟩
    exact this hw
  · intro hle
    refine ⟨hF, ?_⟩
    by_contra hw
    obtain ⟨p, hp1, hp2, hp3⟩ := (window_burger_iff' X (by omega)).1 hw
    have := h3 p (by omega) hp3
    omega

/-- **Non-crossing.** For `F`'s at `j < j'`, either `[φ(j), j] ⊂ [φ(j'), j']` or the intervals
are disjoint. -/
theorem noncross {X : Seq} {j j' : ℤ} (hjj : j < j') (hF : X j = .flex) (hφ : HasPhi X j)
    (hφ' : HasPhi X j') : phiF X j' ≤ phiF X j ∨ j < phiF X j' := by
  obtain ⟨h1, h2, h3⟩ := phiF_spec hφ
  obtain ⟨h1', h2', h3'⟩ := phiF_spec hφ'
  by_contra hc
  push Not at hc
  obtain ⟨hlt, hle⟩ := hc
  rcases lt_or_eq_of_le hle with hle | heq
  · have hpres := present_mono h2' (by omega) (by omega : j - 1 ≤ j' - 1)
    have := h3 _ hle hpres
    omega
  · obtain ⟨b, hb, -⟩ := h2'
    rw [heq, hF] at hb
    cases hb

/-! ### `K_i^n` -/

open scoped Classical in
/-- `K_i^n`: the largest `j ∈ [i+1, i+n]` with `X_j = F` and `φ(j) ≤ i` (else `i`). -/
def Kin (X : Seq) (i : ℤ) (n : ℕ) : ℤ :=
  if h : ((Finset.Icc (i + 1) (i + n)).filter (AppF X i)).Nonempty then
    ((Finset.Icc (i + 1) (i + n)).filter (AppF X i)).max' h
  else i

lemma Kin_spec {X : Seq} {i : ℤ} {n : ℕ} (h : Kin X i n ≠ i) :
    i + 1 ≤ Kin X i n ∧ Kin X i n ≤ i + n ∧ AppF X i (Kin X i n) ∧
      ∀ j, i + 1 ≤ j → j ≤ i + n → AppF X i j → j ≤ Kin X i n := by
  classical
  unfold Kin at h ⊢
  split_ifs at h ⊢ with hne
  · have hmem := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨hmem.1.1, hmem.1.2, hmem.2, fun j hj1 hj2 hj => ?_⟩
    exact Finset.le_max' _ j (by simp [hj1, hj2, hj])
  · exact absurd rfl h

lemma Kin_eq_self {X : Seq} {i : ℤ} {n : ℕ}
    (h : ∀ j, i + 1 ≤ j → j ≤ i + n → ¬ AppF X i j) : Kin X i n = i := by
  classical
  unfold Kin
  rw [dif_neg]
  rintro ⟨j, hj⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  exact h j hj.1.1 hj.1.2 hj.2

end FS
end GMS
