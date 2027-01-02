import GMSConeTimes.MapLink4Inf1

/-!
# Infinite volume and genuine cycles, part 2: vertices and faces of the word map

For a burger type `c`, let `gmse_sig Z c k = mate (k + 1)` if the quadrilateral of the symbol
`k + 1` has type `c`, and `k + 1` otherwise. For `c = H` this is the rotation `σ` of the word map
(`wSigma`); for `c = C` it is the rotation `σ α` of the dual map. Matches of quadrilaterals of the
same type do not cross (`gmse_noncross`), so an orbit of `gmse_sig` is "increasing except for one
wrap". This gives an intrinsic, *local* description of vertices (`c = H`) and faces (`c = C`):

* `gmse_Bal Z c x y` (`x ≤ y`): every type-`c` symbol in `(x, y]` is matched inside `(x, y]`;
* `gmse_SV Z c x y`: the symmetrized version.

Main results:
* `gmse_word_sameV` / `gmse_word_sameV_dual`: in the infinite word map (all-matched `X`), two
  darts are at the same vertex (face) iff `gmse_SV X H` (`gmse_SV X C`).
* `gmse_win_sameV`: the same for Sheffield's finite map of a closed window, on the window
  (the orbit wrap through the root `b ≡ a − 1` is handled by `gmse_Bal (a − 1) b`).
* `gmse_SV_congr`, `gmse_loc`: `gmse_SV` only depends on the matches inside `(x, y]`.
-/

open Sheffield Sheffield.Proved Set Relation

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

section Bal
variable (Z : Seq) (c : Burger)

/-- The quadrilateral of the symbol `j` has type `c`. -/
def gmse_HT (j : ℤ) : Prop := btype Z (quadB Z (j - 1)) = c

/-- Every type-`c` symbol in `(x, y]` is matched inside `(x, y]`. -/
def gmse_Bal (x y : ℤ) : Prop :=
  ∀ j, x < j → j ≤ y → gmse_HT Z c j → x < mate Z j ∧ mate Z j ≤ y

/-- Symmetrized `gmse_Bal`. -/
def gmse_SV (x y : ℤ) : Prop := (x ≤ y ∧ gmse_Bal Z c x y) ∨ (y ≤ x ∧ gmse_Bal Z c y x)

/-- The rotation of type `c`. -/
def gmse_sig (k : ℤ) : ℤ := if gmse_HT Z c (k + 1) then mate Z (k + 1) else k + 1

/-- `j` is matched. -/
def gmse_Mt (j : ℤ) : Prop := Matched Z j (mate Z j)

end Bal

section Facts
variable {Z : Seq} {c : Burger}

lemma gmse_mt_of {j l : ℤ} (h : Matched Z j l) : gmse_Mt Z j := by
  unfold gmse_Mt; rw [gmsl_mate_of_matched h]; exact h

lemma gmse_mt_mate {j : ℤ} (hj : gmse_Mt Z j) : mate Z (mate Z j) = j :=
  gmsl_mate_of_matched (Or.symm hj)

lemma gmse_mt_mate' {j : ℤ} (hj : gmse_Mt Z j) : gmse_Mt Z (mate Z j) := gmse_mt_of (Or.symm hj)

lemma gmse_mt_ne {j : ℤ} (hj : gmse_Mt Z j) : mate Z j ≠ j := by
  intro h
  unfold gmse_Mt at hj; rw [h] at hj
  rcases hj with h' | h' <;> exact lt_irrefl _ h'.1

lemma gmse_quadB_mate {j : ℤ} (hj : gmse_Mt Z j) : quadB Z (mate Z j - 1) = quadB Z (j - 1) := by
  unfold quadB
  simp only [sub_add_cancel]
  by_cases hb : ∃ c, Z j = .burger c
  · obtain ⟨c, hc⟩ := hb
    have hm := matched_burger hc hj
    rw [(mate_of_match hm).2]
    have : ¬ ∃ c, Z (mate Z j) = .burger c := fun ⟨c', h⟩ => not_burger_of_isMatch hm c' h
    rw [if_neg this, if_pos ⟨c, hc⟩]
  · have hm := matched_order (fun c h => hb ⟨c, h⟩) hj
    rw [(mate_of_match hm).1, if_neg hb, if_pos (burger_of_isMatch hm)]

lemma gmse_HT_mate {j : ℤ} (hj : gmse_Mt Z j) : gmse_HT Z c (mate Z j) ↔ gmse_HT Z c j := by
  unfold gmse_HT; rw [gmse_quadB_mate hj]

lemma gmse_mt_cases {j : ℤ} (hj : gmse_Mt Z j) :
    (j < mate Z j ∧ IsMatch Z j (mate Z j) ∧ (gmse_HT Z c j ↔ btype Z j = c)) ∨
    (mate Z j < j ∧ IsMatch Z (mate Z j) j ∧ (gmse_HT Z c j ↔ btype Z (mate Z j) = c)) := by
  rcases hj with h | h
  · left
    refine ⟨h.1, h, ?_⟩
    obtain ⟨b, hb⟩ := burger_of_isMatch h
    unfold gmse_HT quadB; rw [sub_add_cancel, if_pos ⟨b, hb⟩]
  · right
    refine ⟨h.1, h, ?_⟩
    have : ¬ ∃ b, Z j = .burger b := fun ⟨b, hb⟩ => not_burger_of_isMatch h b hb
    unfold gmse_HT quadB; rw [sub_add_cancel, if_neg this]

/-- Matches of quadrilaterals of the same type do not cross. -/
lemma gmse_noncross {m o m' o' : ℤ} (h : IsMatch Z m o) (h' : IsMatch Z m' o')
    (hb : btype Z m = btype Z m') (h1 : m < m') (h2 : m' < o) (h3 : o < o') : False := by
  obtain ⟨-, b, hb1, hb2, -⟩ := h
  obtain ⟨-, b', hb1', -, hb3'⟩ := h'
  have hbb : b = b' := by rw [btype_eq hb1, btype_eq hb1'] at hb; exact hb
  subst hbb
  have hin := hb3' o h2 h3
  apply hb2
  unfold window at hin ⊢
  rw [Sheffield.Proved.segment_append Z m (m' - 1) o (by omega) (by omega), sub_add_cancel]
  exact (burgers_suffix_reduce_append _ _).subset hin

lemma gmse_lam {m o j : ℤ} (h : IsMatch Z m o) (hc : btype Z m = c) (hj : gmse_Mt Z j)
    (hHT : gmse_HT Z c j) (h1 : m < j) (h2 : j < o) : m < mate Z j ∧ mate Z j < o := by
  have hmo := mate_of_match h
  rcases gmse_mt_cases (c := c) hj with ⟨hlt, hm, hT⟩ | ⟨hlt, hm, hT⟩
  · have hb : btype Z j = c := hT.1 hHT
    refine ⟨by omega, ?_⟩
    by_contra hc'
    rcases lt_or_eq_of_le (not_lt.1 hc') with h' | h'
    · exact gmse_noncross h hm (by rw [hc, hb]) h1 h2 h'
    · have := (mate_of_match hm).2
      rw [← h', hmo.2] at this; omega
  · have hb : btype Z (mate Z j) = c := hT.1 hHT
    refine ⟨?_, by omega⟩
    by_contra hc'
    rcases lt_or_eq_of_le (not_lt.1 hc') with h' | h'
    · exact gmse_noncross hm h (by rw [hb, hc]) h' h1 h2
    · have := (mate_of_match hm).1
      rw [h', hmo.1] at this; omega

lemma gmse_bal_burger {k o : ℤ} (h : IsMatch Z (k + 1) o) (hc : btype Z (k + 1) = c)
    (hS : ∀ j, k < j → j ≤ o → gmse_Mt Z j) : gmse_Bal Z c k o := by
  have hmo := mate_of_match h
  have := h.1
  intro j hj1 hj2 hHT
  rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with rfl | hlt
  · rw [hmo.1]; omega
  rcases eq_or_lt_of_le hj2 with rfl | hlt'
  · rw [hmo.2]; omega
  have := gmse_lam h hc (hS j hj1 hj2) hHT hlt hlt'
  omega

lemma gmse_bal_order {k m : ℤ} (h : IsMatch Z m (k + 1)) (hc : btype Z m = c)
    (hS : ∀ j, m < j → j ≤ k → gmse_Mt Z j) : gmse_Bal Z c m k := by
  intro j hj1 hj2 hHT
  have := gmse_lam h hc (hS j hj1 hj2) hHT hj1 (by omega)
  omega

lemma gmse_bal_trans {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) (h1 : gmse_Bal Z c x y)
    (h2 : gmse_Bal Z c y z) : gmse_Bal Z c x z := by
  intro j hj1 hj2 hHT
  by_cases hj : j ≤ y
  · have := h1 j hj1 hj hHT; omega
  · have := h2 j (by omega) hj2 hHT; omega

lemma gmse_bal_right {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) (hS : ∀ j, x < j → j ≤ z → gmse_Mt Z j)
    (hxz : gmse_Bal Z c x z) (h1 : gmse_Bal Z c x y) : gmse_Bal Z c y z := by
  intro j hj1 hj2 hHT
  have hm := hxz j (by omega) hj2 hHT
  refine ⟨?_, hm.2⟩
  by_contra hc
  have hj := hS j (by omega) hj2
  have := h1 (mate Z j) hm.1 (by omega) ((gmse_HT_mate hj).2 hHT)
  rw [gmse_mt_mate hj] at this; omega

lemma gmse_bal_left {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) (hS : ∀ j, x < j → j ≤ z → gmse_Mt Z j)
    (hxz : gmse_Bal Z c x z) (h2 : gmse_Bal Z c y z) : gmse_Bal Z c x y := by
  intro j hj1 hj2 hHT
  have hm := hxz j hj1 (by omega) hHT
  refine ⟨hm.1, ?_⟩
  by_contra hc
  have hj := hS j hj1 (by omega)
  have := h2 (mate Z j) (by omega) hm.2 ((gmse_HT_mate hj).2 hHT)
  rw [gmse_mt_mate hj] at this; omega

lemma gmse_SV_refl (x : ℤ) : gmse_SV Z c x x :=
  Or.inl ⟨le_rfl, fun j h1 h2 _ => by omega⟩

lemma gmse_SV_symm {x y : ℤ} (h : gmse_SV Z c x y) : gmse_SV Z c y x := Or.symm h

lemma gmse_SV_trans {lo hi x y z : ℤ} (hS : ∀ j, lo < j → j ≤ hi → gmse_Mt Z j)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hz : lo ≤ z ∧ z ≤ hi)
    (h1 : gmse_SV Z c x y) (h2 : gmse_SV Z c y z) : gmse_SV Z c x z := by
  have S : ∀ u v, lo ≤ u → v ≤ hi → ∀ j, u < j → j ≤ v → gmse_Mt Z j :=
    fun u v hu hv j h1 h2 => hS j (by omega) (by omega)
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact Or.inl ⟨le_trans a1 a2, gmse_bal_trans a1 a2 b1 b2⟩
  · rcases le_total x z with h | h
    · exact Or.inl ⟨h, gmse_bal_left h a2 (S _ _ hx.1 hy.2) b1 b2⟩
    · exact Or.inr ⟨h, gmse_bal_left h a1 (S _ _ hz.1 hy.2) b2 b1⟩
  · rcases le_total x z with h | h
    · exact Or.inl ⟨h, gmse_bal_right a1 h (S _ _ hy.1 hz.2) b2 b1⟩
    · exact Or.inr ⟨h, gmse_bal_right a2 h (S _ _ hy.1 hx.2) b1 b2⟩
  · exact Or.inr ⟨le_trans a2 a1, gmse_bal_trans a2 a1 b2 b1⟩

/-- One rotation step stays in the same class. -/
lemma gmse_SV_sig {k : ℤ} (hk : gmse_Mt Z (k + 1))
    (hS : ∀ j, min k (gmse_sig Z c k) < j → j ≤ max k (gmse_sig Z c k) → gmse_Mt Z j) :
    gmse_SV Z c k (gmse_sig Z c k) := by
  unfold gmse_sig at hS ⊢
  split_ifs with hH
  · rw [if_pos hH] at hS
    rcases gmse_mt_cases (c := c) hk with ⟨hlt, hm, hT⟩ | ⟨hlt, hm, hT⟩
    · exact Or.inl ⟨by omega, gmse_bal_burger hm (hT.1 hH)
        (fun j h1 h2 => hS j (by omega) (by omega))⟩
    · exact Or.inr ⟨by omega, gmse_bal_order hm (hT.1 hH)
        (fun j h1 h2 => hS j (by omega) (by omega))⟩
  · refine Or.inl ⟨by omega, fun j h1 h2 hj => ?_⟩
    have : j = k + 1 := by omega
    subst this; exact absurd hj hH

/-- Walking along the rotation from `x` to `y` when `gmse_Bal x y`. -/
lemma gmse_walk {A : Type*} (π : Equiv.Perm A) (ι : ℤ → A) {x y : ℤ}
    (hπ : ∀ k, x ≤ k → k < y → π (ι k) = ι (gmse_sig Z c k))
    (hS : ∀ j, x < j → j ≤ y → gmse_Mt Z j) (hxy : x ≤ y) (hB : gmse_Bal Z c x y) :
    ∃ n : ℕ, (π ^ n) (ι x) = ι y := by
  induction hN : (y - x).toNat using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact ⟨0, by simp⟩
    have step : ∀ x', x < x' → x' ≤ y → π (ι x) = ι x' → gmse_Bal Z c x' y →
        ∃ n : ℕ, (π ^ n) (ι x) = ι y := by
      intro x' h1 h2 he hB'
      obtain ⟨n, hn⟩ := ih (y - x').toNat (by omega)
        (fun k h1' h2' => hπ k (by omega) h2') (fun j h1' h2' => hS j (by omega) h2') h2 hB' rfl
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply, he, hn]
    have hx1 := hS (x + 1) (by omega) (by omega)
    have hsx := hπ x le_rfl hlt
    unfold gmse_sig at hsx
    by_cases hH : gmse_HT Z c (x + 1)
    · rw [if_pos hH] at hsx
      have hb := hB (x + 1) (by omega) (by omega) hH
      have hne := gmse_mt_ne hx1
      rcases gmse_mt_cases (c := c) hx1 with ⟨hl, hm, hT⟩ | ⟨hl, hm, hT⟩
      · have hxo : gmse_Bal Z c x (mate Z (x + 1)) :=
          gmse_bal_burger hm (hT.1 hH) (fun j h1 h2 => hS j h1 (by omega))
        exact step _ (by omega) hb.2 hsx
          (gmse_bal_right (by omega) hb.2 (fun j h1 h2 => hS j h1 h2) hB hxo)
      · omega
    · rw [if_neg hH] at hsx
      refine step _ (by omega) (by omega) hsx (fun j h1 h2 hj => ?_)
      have hb := hB j (by omega) h2 hj
      refine ⟨?_, hb.2⟩
      by_contra hc
      have he : mate Z j = x + 1 := by omega
      have := (gmse_HT_mate (c := c) (hS j (by omega) h2)).2 hj
      rw [he] at this; exact hH this

/-- `gmse_SV` is local. -/
lemma gmse_bal_congr {Z' : Seq} {x y : ℤ}
    (h : ∀ j, x < j → j ≤ y → (gmse_HT Z c j ↔ gmse_HT Z' c j) ∧ mate Z j = mate Z' j) :
    gmse_Bal Z c x y ↔ gmse_Bal Z' c x y := by
  constructor
  · intro hB j h1 h2 hj
    rw [← (h j h1 h2).2]; exact hB j h1 h2 ((h j h1 h2).1.2 hj)
  · intro hB j h1 h2 hj
    rw [(h j h1 h2).2]; exact hB j h1 h2 ((h j h1 h2).1.1 hj)

lemma gmse_SV_congr {Z' : Seq} {x y : ℤ}
    (h : ∀ j, min x y < j → j ≤ max x y → (gmse_HT Z c j ↔ gmse_HT Z' c j) ∧ mate Z j = mate Z' j) :
    gmse_SV Z c x y ↔ gmse_SV Z' c x y := by
  unfold gmse_SV
  rcases le_total x y with hxy | hxy
  · rw [gmse_bal_congr (Z' := Z') (fun j h1 h2 => h j (by omega) (by omega))]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact Or.inl ⟨a, b⟩
      · have : x = y := le_antisymm hxy a
        subst this; exact Or.inl ⟨le_rfl, fun j h1 h2 _ => by omega⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact Or.inl ⟨a, b⟩
      · have : x = y := le_antisymm hxy a
        subst this; exact Or.inl ⟨le_rfl, fun j h1 h2 _ => by omega⟩
  · rw [gmse_bal_congr (Z' := Z') (x := y) (y := x) (fun j h1 h2 => h j (by omega) (by omega))]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · have : x = y := le_antisymm a hxy
        subst this; exact Or.inl ⟨le_rfl, fun j h1 h2 _ => by omega⟩
      · exact Or.inr ⟨a, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · have : x = y := le_antisymm a hxy
        subst this; exact Or.inl ⟨le_rfl, fun j h1 h2 _ => by omega⟩
      · exact Or.inr ⟨a, b⟩

end Facts

/-! ### Locality of matches -/

section Loc
variable {X Y : Seq} {a0 b0 : ℤ}

lemma gmse_seg_congr (hXY : ∀ m, a0 ≤ m → m ≤ b0 → Y m = X m) {m o : ℤ} (h1 : a0 ≤ m)
    (h2 : o ≤ b0) : IsMatch X m o ↔ IsMatch Y m o :=
  Sheffield.isMatch_congr (fun k hk1 hk2 => (hXY k (by omega) (by omega)).symm)

/-- Matches inside the window where `X = Y` are the same. -/
lemma gmse_loc (hA : AllM X) (hXY : ∀ m, a0 ≤ m → m ≤ b0 → Y m = X m) {j : ℤ}
    (h1 : a0 ≤ j) (h2 : j ≤ b0) (h3 : a0 ≤ mate X j) (h4 : mate X j ≤ b0) (c : Burger) :
    mate Y j = mate X j ∧ gmse_Mt Y j ∧ (gmse_HT X c j ↔ gmse_HT Y c j) ∧
      quadB Y (j - 1) = quadB X (j - 1) := by
  obtain ⟨l, hl⟩ := hA j
  have hmj := gmsl_mate_of_matched hl
  rw [hmj] at h3 h4
  have hY : Matched Y j l := by
    rcases hl with h | h
    · exact Or.inl ((gmse_seg_congr hXY h1 h4).1 h)
    · exact Or.inr ((gmse_seg_congr hXY h3 h2).1 h)
  have hmY := gmsl_mate_of_matched hY
  have hq : quadB Y (j - 1) = quadB X (j - 1) := by
    unfold quadB; rw [sub_add_cancel, hXY j h1 h2, hmY, hmj]
  refine ⟨by rw [hmY, hmj], gmse_mt_of hY, ?_, hq⟩
  unfold gmse_HT; rw [hq]
  have hqm : quadB X (j - 1) = j ∨ quadB X (j - 1) = l := by
    unfold quadB; rw [sub_add_cancel, hmj]; split_ifs <;> simp
  have : btype Y (quadB X (j - 1)) = btype X (quadB X (j - 1)) := by
    unfold btype
    rcases hqm with h | h <;> rw [h]
    · rw [hXY j h1 h2]
    · rw [hXY l h3 h4]
  rw [this]

end Loc

/-! ### The rotations -/

section Rot
variable {X : Seq}

lemma gmse_wSigma_eq (X : Seq) (k : ℤ) : wSigma X k = gmse_sig X .H k := by
  unfold wSigma gmse_sig gmse_HT
  by_cases h : btype X (quadB X k) = .H <;> simp [h]

/-- `σ α` is the rotation of type `C` (for a matched `k + 1`). -/
lemma gmse_wSigma_partner {Z : Seq} {k : ℤ} (hk : gmse_Mt Z (k + 1)) :
    wSigma Z (FK.partner Z k) = gmse_sig Z .C k := by
  unfold wSigma gmse_sig FK.partner
  have hq : quadB Z (mate Z (k + 1) - 1) = quadB Z k := by
    have := gmse_quadB_mate hk; rwa [add_sub_cancel_right] at this
  have hHT : gmse_HT Z .C (k + 1) ↔ ¬ btype Z (quadB Z k) = .H := by
    unfold gmse_HT; rw [add_sub_cancel_right]
    cases btype Z (quadB Z k) <;> simp
  rw [hq, sub_add_cancel, gmse_mt_mate hk]
  by_cases h : btype Z (quadB Z k) = .H
  · rw [if_pos h, if_neg (fun h' => (hHT.1 h') h)]
  · rw [if_neg h, if_pos (hHT.2 h)]

lemma gmse_all_mt (hA : AllM X) (j : ℤ) : gmse_Mt X j := by
  obtain ⟨l, hl⟩ := hA j; exact gmse_mt_of hl

lemma gmse_word_dual_sigma (hA : AllM X) (k : ℤ) :
    (wordMap X).dual.σ k = gmse_sig X .C k := by
  show ((wordMap X).σ * (wordMap X).α) k = _
  rw [Equiv.Perm.mul_apply, gmsl_word_alpha hA, gmsl_word_sigma hA,
    gmse_wSigma_partner (gmse_all_mt hA _)]

/-- SameV for a rotation of type `c` on an all-matched word. -/
lemma gmse_sameV_sig (hA : AllM X) (N : CombMap ℤ) (c : Burger)
    (hN : ∀ k, N.σ k = gmse_sig X c k) (x y : ℤ) : gmse_SameV N x y ↔ gmse_SV X c x y := by
  have hS : ∀ j, (-(1 : ℤ) : ℤ) < j ∨ True → gmse_Mt X j := fun j _ => gmse_all_mt hA j
  constructor
  · intro h
    have hE : Equivalence (gmse_SV X c) :=
      ⟨gmse_SV_refl, gmse_SV_symm, fun {x y z} h1 h2 =>
        gmse_SV_trans (lo := min x (min y z)) (hi := max x (max y z))
          (fun j _ _ => gmse_all_mt hA j) (by omega) (by omega) (by omega) h1 h2⟩
    have := gmse_sameV_eqv N (r := gmse_SV X c)
      (fun k => by rw [hN]; exact gmse_SV_sig (gmse_all_mt hA _) (fun j _ _ => gmse_all_mt hA j)) h
    exact hE.eqvGen_iff.1 this
  · intro h
    have key : ∀ u v, u ≤ v → gmse_Bal X c u v → gmse_SameV N u v := by
      intro u v huv hB
      obtain ⟨n, hn⟩ := gmse_walk (Z := X) (c := c) N.σ id (x := u) (y := v)
        (fun k _ _ => hN k) (fun j _ _ => gmse_all_mt hA j) huv hB
      exact ⟨n, by simpa using hn⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact key x y a b
    · exact gmse_sameV_symm N (key y x a b)

/-- **Vertices of the infinite word map.** -/
theorem gmse_word_sameV (hA : AllM X) (x y : ℤ) :
    gmse_SameV (wordMap X) x y ↔ gmse_SV X .H x y :=
  gmse_sameV_sig hA _ .H (fun k => by rw [gmsl_word_sigma hA, gmse_wSigma_eq]) x y

/-- **Faces of the infinite word map** (vertices of the dual map). -/
theorem gmse_word_sameV_dual (hA : AllM X) (x y : ℤ) :
    gmse_SameV (wordMap X).dual x y ↔ gmse_SV X .C x y :=
  gmse_sameV_sig hA _ .C (gmse_word_dual_sigma hA) x y

end Rot

/-! ### Vertices and faces of the finite map of a closed window -/

section Win
variable {D : Type*} [Fintype D] [DecidableEq D] {Y : Seq} {a b : ℤ} {M : CombMap D} {r : D}
  {T Tt : Finset D} (E : WinEnc Y a b M r T Tt)
include E

lemma WinEnc.mt {j : ℤ} (h1 : a ≤ j) (h2 : j ≤ b) : gmse_Mt Y j := by
  obtain ⟨x, hx, rfl⟩ := E.ofIcc h1 h2
  exact gmse_mt_of (E.matched hx)

lemma WinEnc.bal_all (c : Burger) : gmse_Bal Y c (a - 1) b := by
  intro j h1 h2 _
  have := E.mate_mem (j := j) (by omega) h2; omega

lemma WinEnc.sig_mem (c : Burger) {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    a ≤ gmse_sig Y c k ∧ gmse_sig Y c k ≤ b := by
  have := E.mate_mem (j := k + 1) (by omega) (by omega)
  unfold gmse_sig; split_ifs <;> omega

lemma WinEnc.dual_sigma {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.dual.σ (lab M Tt r a k) = lab M Tt r a (gmse_sig Y .C k) := by
  show (M.σ * M.α) _ = _
  rw [Equiv.Perm.mul_apply, gmsl_lab_alpha E h1 h2,
    gmsl_window_sigma' E (E.partner_mem h1 h2).1 (E.partner_mem h1 h2).2,
    gmse_wSigma_partner (E.mt (by omega) (by omega))]

lemma WinEnc.prim_sigma {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.σ (lab M Tt r a k) = lab M Tt r a (gmse_sig Y .H k) := by
  rw [gmsl_window_sigma' E h1 h2, gmse_wSigma_eq]

/-- SameV in the finite map of a closed window, for a rotation of type `c`. -/
lemma gmse_win_sameV_gen (N : CombMap D) (c : Burger)
    (hN : ∀ k, a - 1 ≤ k → k ≤ b - 1 → N.σ (lab M Tt r a k) = lab M Tt r a (gmse_sig Y c k))
    {x y : ℤ} (hx1 : a - 1 ≤ x) (hx2 : x ≤ b - 1) (hy1 : a - 1 ≤ y) (hy2 : y ≤ b - 1) :
    gmse_SameV N (lab M Tt r a x) (lab M Tt r a y) ↔ gmse_SV Y c x y := by
  have hS : ∀ j, a - 1 < j → j ≤ b → gmse_Mt Y j := fun j h1 h2 => E.mt (by omega) h2
  have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have hc := E.card
  constructor
  · intro h
    let R : D → D → Prop := fun d e => gmse_SV Y c (E.g d) (E.g e)
    have hE : Equivalence R :=
      ⟨fun d => gmse_SV_refl _, fun h => gmse_SV_symm h, fun {d e f} h1 h2 =>
        gmse_SV_trans (lo := a - 1) (hi := b) hS
          ⟨(E.g_mem d).1, by have := (E.g_mem d).2; omega⟩
          ⟨(E.g_mem e).1, by have := (E.g_mem e).2; omega⟩
          ⟨(E.g_mem f).1, by have := (E.g_mem f).2; omega⟩ h1 h2⟩
    have hstep : ∀ d, R d (N.σ d) := by
      intro d
      obtain ⟨k1, k2⟩ := E.g_mem d
      have hd : d = lab M Tt r a (E.g d) := (E.lab_g d).symm
      show gmse_SV Y c (E.g d) (E.g (N.σ d))
      rw [hd, hN _ k1 k2, E.g_lab k1 k2]
      have hsm := E.sig_mem c k1 k2
      have hsv : gmse_SV Y c (E.g d) (gmse_sig Y c (E.g d)) :=
        gmse_SV_sig (E.mt (by omega) (by omega)) (fun j h1 h2 => hS j (by omega) (by omega))
      rcases eq_or_lt_of_le hsm.2 with he | hlt
      · rw [he, E.lab_b, E.g_root]
        rw [he] at hsv
        rcases hsv with ⟨-, hB⟩ | ⟨h', -⟩
        · exact Or.inr ⟨k1, gmse_bal_left k1 (by omega) hS (E.bal_all c) hB⟩
        · omega
      · rw [E.g_lab (by omega) (by omega)]; exact hsv
    have := gmse_sameV_eqv N hstep h
    have h' := hE.eqvGen_iff.1 this
    simpa [R, E.g_lab hx1 hx2, E.g_lab hy1 hy2] using h'
  · intro h
    have key : ∀ u v, a - 1 ≤ u → v ≤ b - 1 → u ≤ v → gmse_Bal Y c u v →
        gmse_SameV N (lab M Tt r a u) (lab M Tt r a v) := by
      intro u v hu hv huv hB
      obtain ⟨n, hn⟩ := gmse_walk (Z := Y) (c := c) N.σ (lab M Tt r a) (x := u) (y := v)
        (fun k h1 h2 => hN k (by omega) (by omega)) (fun j h1 h2 => hS j (by omega) (by omega))
        huv hB
      exact ⟨n, by simpa using hn⟩
    rcases h with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact key x y hx1 hy2 a' b'
    · exact gmse_sameV_symm N (key y x hy1 hx2 a' b')

end Win

end MapLink
end GMS
