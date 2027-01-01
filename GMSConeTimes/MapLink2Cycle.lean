import GMSConeTimes.MapLinkPaper

/-!
# Simple cycles in a combinatorial map, and the bubble structure of an `F`-time

**Simple cycles (definition).** Let `(M, T)` be a map with FK edge set `T`, and `C` an edge set
(an `α`-closed set of darts). *Cut* the triangulation `𝒯 = Q ∪ S ∪ S*` along the diagonals of
the quadrilaterals of `C`: triangles stay adjacent through shared Q-edges (`d — mTour d`) and
through diagonals not in `C` (`d — α d`, `d ∉ C`). `cInside Bd C` is the set of triangles whose
cut component is bounded (`Bd = Set.Finite` in infinite volume; `rootBd r` for a finite map).
`C` is a **simple cycle** (`IsSimpleCycle`) if it is nonempty, the inside and the outside are
both nonempty and each is connected in the cut graph, and every edge of `C` has one triangle on
each side.

FAITHFULNESS: this is the "bond" formulation: `C` is a minimal set of edges of `𝒯` whose
removal disconnects the dual of `𝒯` into a bounded and an unbounded piece. For a planar map this
is equivalent to `C` being (the edge set of) a simple cycle, by planar duality (cycles of a plane
graph ↔ bonds of its dual); that equivalence is not formalized. "`C ⊆ S`" / "`C ⊆ S*`" is
`CycType T .C C` / `CycType T .H C`. The set "of edges of `Q` disconnected from `∞` by `C`" is
`cInside`, and `∂U` is `bdrySet M U`.

Then in the infinite word map (all-matched `X`) we prove, for an `F`-time `i` with
`U = P(i) = Icc φ(i) (i − 1)` and `C = ∂U`:
* `gmsl_bub_inv`: `U` is a union of cut classes;
* `gmsl_bub_conn_in`, `gmsl_bub_conn_out`: `U` and its complement are cut-connected;
* `gmsl_bdry_char`: the boundary darts of `U` inside `U` are `i − 1` and the `q − 1`, `q` an
  outer order of `X(φ(i), i)`;
* `gmsl_bdry_type`: all boundary edges are in `S` iff `X_{φ(i)} = C` (else all in `S*`).
-/

open Sheffield Sheffield.Proved Set

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

section Defs
variable {D : Type*} (M : CombMap D) (T : Set D)

/-- Adjacency of triangles after cutting along the diagonals of the edges of `C`. -/
def cutAdj (C : Set D) (d d' : D) : Prop := d' = mTour M T d ∨ (d' = M.α d ∧ d ∉ C)

/-- The cut component of `d`. -/
def cutComp (C : Set D) (d : D) : Set D := {d' | Relation.EqvGen (cutAdj M T C) d d'}

/-- The triangles (Q-edges) disconnected from `∞` (or from the root) by `C`. -/
def cInside (Bd : Set D → Prop) (C : Set D) : Set D := {d | Bd (cutComp M T C d)}

/-- `C` is a simple cycle (bond formulation, see the module docstring). -/
def IsSimpleCycle (Bd : Set D → Prop) (C : Set D) : Prop :=
  C.Nonempty ∧ (∀ d ∈ C, M.α d ∈ C) ∧ (cInside M T Bd C).Nonempty ∧
    (cInside M T Bd C)ᶜ.Nonempty ∧
    (∀ d ∈ cInside M T Bd C, ∀ d' ∈ cInside M T Bd C, Relation.EqvGen (cutAdj M T C) d d') ∧
    (∀ d ∉ cInside M T Bd C, ∀ d' ∉ cInside M T Bd C, Relation.EqvGen (cutAdj M T C) d d') ∧
    (∀ d ∈ C, (d ∈ cInside M T Bd C ↔ M.α d ∉ cInside M T Bd C))

/-- `C ⊆ S` (for `c = C`) or `C ⊆ S*` (for `c = H`). -/
def CycType (c : Burger) (C : Set D) : Prop := ∀ d ∈ C, (d ∈ T ↔ c = .C)

/-- `∂U`: the darts of the edges with exactly one triangle in `U`. -/
def bdrySet (U : Set D) : Set D := {d | ¬ (d ∈ U ↔ M.α d ∈ U)}

/-- A maximal simple cycle of type `c` (Definition `def-max-cycle`): no other simple cycle of
the same type shares an edge with `C` and disconnects the inside of `C` from `∞`. -/
def IsMaxSimpleCycle (Bd : Set D → Prop) (c : Burger) (C : Set D) : Prop :=
  IsSimpleCycle M T Bd C ∧ CycType T c C ∧
    ∀ C', IsSimpleCycle M T Bd C' → CycType T c C' → (C ∩ C').Nonempty →
      cInside M T Bd C ⊆ cInside M T Bd C' → C' = C

end Defs

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

lemma gmsl_cutAdj_iff (hA : AllM X) (C : Set ℤ) (a b : ℤ) :
    cutAdj WM WT C a b ↔ b = loopNext X a ∨ (b = FK.partner X a ∧ a ∉ C) := by
  unfold cutAdj; rw [gmsl_word_tour hA, gmsl_word_alpha hA]

lemma gmsl_cut_tour (hA : AllM X) (C : Set ℤ) (a : ℤ) :
    Relation.EqvGen (cutAdj WM WT C) a (loopNext X a) :=
  Relation.EqvGen.rel _ _ ((gmsl_cutAdj_iff hA C _ _).2 (Or.inl rfl))

lemma gmsl_cut_alpha (hA : AllM X) {C : Set ℤ} {a : ℤ} (ha : a ∉ C) :
    Relation.EqvGen (cutAdj WM WT C) a (FK.partner X a) :=
  Relation.EqvGen.rel _ _ ((gmsl_cutAdj_iff hA C _ _).2 (Or.inr ⟨rfl, ha⟩))

lemma gmsl_mem_bdry (hA : AllM X) {U : Set ℤ} {a : ℤ} :
    a ∈ bdrySet WM U ↔ ¬ (a ∈ U ↔ FK.partner X a ∈ U) := by
  show ¬(a ∈ U ↔ (wordMap X).α a ∈ U) ↔ _
  rw [gmsl_word_alpha hA]

lemma gmsl_mate_isMatch {m o : ℤ} (h : IsMatch X m o) : mate X m = o ∧ mate X o = m :=
  mate_of_match h

section Bub
variable (hA : AllM X) {i : ℤ} (hi : IsFT X i)
include hA hi

/-- Tour steps preserve `P(i)` in both directions. -/
lemma gmsl_bub_next {k : ℤ} :
    loopNext X k ∈ Icc (mOf X i) (i - 1) ↔ k ∈ Icc (mOf X i) (i - 1) := by
  constructor
  · intro h; have := prev_mem hA hi h; rwa [loopPrev_loopNext hA] at this
  · exact next_mem hA hi

/-- `U = P(i)` is a union of cut classes of `∂U`. -/
lemma gmsl_bub_inv {a b : ℤ} (h : cutAdj WM WT (bdrySet WM (Icc (mOf X i) (i - 1))) a b) :
    a ∈ Icc (mOf X i) (i - 1) ↔ b ∈ Icc (mOf X i) (i - 1) := by
  rcases (gmsl_cutAdj_iff hA _ a b).1 h with rfl | ⟨rfl, hc⟩
  · exact (gmsl_bub_next hA hi).symm
  · rw [gmsl_mem_bdry hA] at hc; tauto

/-- `P(i)` is cut-connected. -/
lemma gmsl_bub_conn_in {k : ℤ} (hk : k ∈ Icc (mOf X i) (i - 1)) :
    Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc (mOf X i) (i - 1)))) (mOf X i) k := by
  have h := bubble_connected hA _ i hi rfl (Icc (mOf X i) (i - 1))ᶜ disjoint_compl_right k hk
  refine eqvGen_of_imp (fun u v huv => ?_) h
  obtain ⟨hu, hv, h | h⟩ := huv
  · subst h; exact gmsl_cut_tour hA _ u
  · subst h
    refine gmsl_cut_alpha hA ?_
    rw [gmsl_mem_bdry hA]; simp only [mem_compl_iff, not_not] at hu hv; tauto

/-- Outside `P(i)`, consecutive Q-edges are cut-connected. -/
lemma gmsl_bub_out_step {k : ℤ} (hk : k + 1 ≤ mOf X i - 1 ∨ i ≤ k) :
    Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc (mOf X i) (i - 1)))) k (k + 1) := by
  set m := mOf X i
  have hm := hi.match
  have hmi := hi.lt
  have notU : ∀ j, (j < m ∨ i ≤ j) → j ∉ Icc m (i - 1) := fun j hj h => by
    simp only [mem_Icc] at h; omega
  have two : ∀ n, (n < m + 1 ∨ i < n) → FK.partner X k = n - 1 → loopNext X (n - 1) = k + 1 →
      Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc m (i - 1)))) k (k + 1) := by
    intro n hn hp hl
    have h1 : k ∉ bdrySet WM (Icc m (i - 1)) := by
      rw [gmsl_mem_bdry hA, hp]
      have := notU k (by omega); have := notU (n - 1) (by omega); tauto
    have := gmsl_cut_alpha hA h1
    rw [hp] at this
    exact Relation.EqvGen.trans _ _ _ this (by rw [← hl]; exact gmsl_cut_tour hA _ _)
  by_cases hF : X (k + 1) = .flex
  · obtain ⟨n, hn⟩ := order_matched hA (k := k + 1) (fun c h => by rw [hF] at h; simp at h)
    have hpk : FK.partner X k = n - 1 := by unfold FK.partner; rw [(mate_of_match hn).2]
    refine two n ?_ hpk (loopNext_m hn hF)
    have := hn.1
    rcases hk with hk | hk
    · omega
    · by_contra hc
      obtain ⟨b, hb⟩ := burger_of_isMatch hn
      have hn1 : m < n := by omega
      have hn2 : n < i := by
        rcases eq_or_lt_of_le (show n ≤ i by omega) with h | h
        · rw [h, hi.1] at hb; simp at hb
        · exact h
      obtain ⟨l, hl, hli⟩ := burger_inside hm hi.1 hb hn1 hn2
      have := isMatch_unique X hl hn; omega
  by_cases hf : FictB X (k + 1)
  · obtain ⟨⟨c, hc⟩, hF2⟩ := hf
    obtain ⟨o, ho⟩ := hA (k + 1)
    have hmo := matched_burger hc ho
    rw [(mate_of_match hmo).1] at hF2
    have hpk : FK.partner X k = o - 1 := by unfold FK.partner; rw [(mate_of_match hmo).1]
    refine two o ?_ hpk (loopNext_o hmo hF2)
    have := hmo.1
    rcases hk with hk | hk
    · by_contra hcon
      have ho1 : m < o := by omega
      rcases eq_or_lt_of_le (show o ≤ i by omega) with h | h
      · subst h
        have := isMatch_unique_left X hmo hm; omega
      · have hoF : IsFT X o := ⟨hF2, _, hmo⟩
        have := ft_laminar hi hoF
        rw [mOf_eq hmo] at this
        omega
    · omega
  · exact Relation.EqvGen.rel _ _ ((gmsl_cutAdj_iff hA _ _ _).2
      (Or.inl (loopNext_succ hF hf).symm))

/-- The complement of `P(i)` is cut-connected (to `i`). -/
lemma gmsl_bub_conn_out {k : ℤ} (hk : k ∉ Icc (mOf X i) (i - 1)) :
    Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc (mOf X i) (i - 1)))) i k := by
  set m := mOf X i
  have hmi := hi.lt
  have up : ∀ n : ℕ, Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc m (i - 1)))) i (i + n) := by
    intro n; induction n with
    | zero => simpa using Relation.EqvGen.refl i
    | succ n ih =>
      have := gmsl_bub_out_step hA hi (k := i + n) (Or.inr (by omega))
      rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
      exact Relation.EqvGen.trans _ _ _ ih this
  have jump : Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc m (i - 1)))) (m - 1) i := by
    have := gmsl_cut_tour hA (bdrySet WM (Icc m (i - 1))) (m - 1)
    rwa [loopNext_m hi.match hi.1] at this
  have down : ∀ n : ℕ, Relation.EqvGen (cutAdj WM WT (bdrySet WM (Icc m (i - 1)))) i (m - 1 - n) := by
    intro n; induction n with
    | zero => simpa using Relation.EqvGen.symm _ _ jump
    | succ n ih =>
      have := gmsl_bub_out_step hA hi (k := m - 1 - (n + 1 : ℕ)) (Or.inl (by omega))
      rw [show m - 1 - ((n + 1 : ℕ) : ℤ) + 1 = m - 1 - n by push_cast; ring] at this
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ this)
  simp only [mem_Icc, not_and_or, not_le] at hk
  rcases hk with hk | hk
  · have := down (m - 1 - k).toNat
    rwa [show m - 1 - ((m - 1 - k).toNat : ℤ) = k by omega] at this
  · have := up (k - i).toNat
    rwa [show i + ((k - i).toNat : ℤ) = k by omega] at this

/-- The boundary darts of `P(i)` lying in `P(i)`. -/
lemma gmsl_bdry_char {k : ℤ} (hk : k ∈ Icc (mOf X i) (i - 1)) :
    FK.partner X k ∉ Icc (mOf X i) (i - 1) ↔ (k = i - 1 ∨ k + 1 ∈ outerOrders X i) := by
  set m := mOf X i
  have hm := hi.match
  simp only [mem_Icc] at hk
  unfold FK.partner
  rcases eq_or_lt_of_le (show k + 1 ≤ i by omega) with he | hlt
  · rw [he, (mate_of_match hm).2]
    simp only [mem_Icc]; constructor
    · intro _; left; omega
    · intro _; omega
  · have hne : k ≠ i - 1 := by omega
    by_cases hb : ∃ c, X (k + 1) = .burger c
    · obtain ⟨c, hc⟩ := hb
      obtain ⟨l, hl, hli⟩ := burger_inside hm hi.1 hc (by omega) hlt
      rw [(mate_of_match hl).1]
      have := hl.1
      have hno : k + 1 ∉ outerOrders X i := fun h => by
        obtain ⟨p, hp⟩ := h.2.2.1; exact not_burger_of_isMatch hp c hc
      simp only [mem_Icc]; constructor
      · intro h; exfalso; omega
      · rintro (h | h); exact absurd h hne; exact absurd h hno
    · obtain ⟨n, hn⟩ := order_matched hA (k := k + 1) (fun c h => hb ⟨c, h⟩)
      rw [(mate_of_match hn).2]
      have hnm : n ≠ m := fun h => by
        rw [h] at hn; have := isMatch_unique X hn hm; omega
      have := hn.1
      unfold outerOrders
      simp only [mem_Icc, mem_setOf_eq, mOf_eq hn]
      constructor
      · intro h; right; exact ⟨by omega, hlt, ⟨n, hn⟩, by omega⟩
      · rintro (h | ⟨-, -, -, h⟩); exact absurd h hne; omega

lemma gmsl_bdry_type_in {k : ℤ} (hk : k ∈ Icc (mOf X i) (i - 1))
    (hp : FK.partner X k ∉ Icc (mOf X i) (i - 1)) : (k ∈ WT ↔ btype X (mOf X i) = .C) := by
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
  show InS X (quadB X k) ↔ _
  rcases (gmsl_bdry_char hA hi hk).1 hp with rfl | hq
  · rw [quadB_last hi]; exact inS_fict hi
  · obtain ⟨hq1, hq2, ⟨p, hpq⟩, hpm⟩ := hq
    rw [mOf_eq hpq] at hpm
    have hqt := outer_type hi hb hq1 hq2 hpq hpm
    have hpb := burger_of_order hpq hqt
    rw [show k = k + 1 - 1 by ring, quadB_order hpq, inS_order hpq (by rw [hqt]; simp),
      btype_eq hpb, btype_eq hb, swap_eq_H]

/-- **All boundary edges of `P(i)` have the type of `X_{φ(i)}`**: in `S` iff `X_{φ(i)} = C`. -/
lemma gmsl_bdry_type : CycType WT (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1))) := by
  intro d hd
  rw [gmsl_mem_bdry hA] at hd
  by_cases h : d ∈ Icc (mOf X i) (i - 1)
  · exact gmsl_bdry_type_in hA hi h (by tauto)
  · have h' : FK.partner X d ∈ Icc (mOf X i) (i - 1) := by tauto
    have := gmsl_bdry_type_in hA hi h' (by rw [partner_partner hA]; exact h)
    rw [← this]
    have := gmsl_wT_alpha hA d
    rw [gmsl_word_alpha hA] at this
    exact this.symm

end Bub

end MapLink
end GMS
