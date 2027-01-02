import GMSConeTimes.MapLink2Thm

/-!
# Non-vacuity of `IsMaxSimpleCycle`

* `gmsl_simple_cycle_sub`: every simple cycle `C` of type `c` (`S` or `S*`) in the infinite word
  map has its inside contained in `P(o)` for an `F`-time `o` of type `c` (`X_{φ(o)} = c`), where
  `φ(o)` is the least Q-edge of the inside. (This is the part of `prop-max-cycle` that does not
  use maximality.)
* `gmsl_bdry_eq_of_simple`: a simple cycle is the boundary of its inside.
* **`gmsl_bdry_maximal`**: if `i` is an `F`-time whose bubble `P(i)` is contained in no other
  bubble `P(o)` of the same type, then `∂P(i)` is a maximal simple cycle. So the hypothesis of
  `gmsl_max_cycle` is satisfied by these cycles, and together:
* `gmsl_max_cycle_char`: for such `i`, `∂P(i)` is maximal with inside `P(i)`; conversely every
  maximal simple cycle has inside `P(i)` for some `F`-time `i` of its type.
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

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

theorem gmsl_simple_cycle_sub (hA : AllM X) {c : Burger} {C : Set ℤ}
    (hsc : IsSimpleCycle WM WT Set.Finite C) (htype : CycType WT c C) :
    ∃ o, IsFT X o ∧ X (mOf X o) = .burger c ∧
      cInside WM WT Set.Finite C ⊆ Icc (mOf X o) (o - 1) := by
  obtain ⟨hne, hαC, hin, hout, hcin, hcout, hside⟩ := hsc
  set In := cInside WM WT Set.Finite C with hIn
  have step : ∀ a b, Relation.EqvGen (cutAdj WM WT C) a b → (a ∈ In ↔ b ∈ In) :=
    fun a b h => gmsl_inside_step h
  obtain ⟨d0, hd0⟩ := hin
  have hfin : In.Finite := (show (cutComp WM WT C d0).Finite from hd0).subset
    fun x hx => hcin d0 hd0 x hx
  obtain ⟨u, hu, hmin⟩ := hfin.toFinset.exists_min_image id ⟨d0, hfin.mem_toFinset.2 hd0⟩
  simp only [Finite.mem_toFinset, id] at hu hmin
  have hu1 : u - 1 ∉ In := fun h => by have := hmin _ h; omega
  by_cases hF : X u = .flex
  · exfalso
    obtain ⟨n, hn⟩ := order_matched hA (k := u) (fun c h => by rw [hF] at h; simp at h)
    have := (step _ _ (gmsl_cut_tour hA C (n - 1))).2
    rw [loopNext_m hn hF] at this
    have := hmin _ (this hu); have := hn.1; omega
  by_cases hf : FictB X u
  · obtain ⟨⟨cb, hcb⟩, hF2⟩ := hf
    obtain ⟨o, ho⟩ := hA u
    have hmo := matched_burger hcb ho
    rw [(mate_of_match hmo).1] at hF2
    have hoFT : IsFT X o := ⟨hF2, u, hmo⟩
    have hmO : mOf X o = u := mOf_eq hmo
    have hon : loopNext X (o - 1) = u := loopNext_o hmo hF2
    have ho1In : o - 1 ∈ In := (step _ _ (gmsl_cut_tour hA C (o - 1))).2 (by rwa [hon])
    have hpu : FK.partner X (u - 1) = o - 1 := by
      unfold FK.partner; rw [sub_add_cancel, (mate_of_match hmo).1]
    have hu1C : u - 1 ∈ C := by
      by_contra h
      have := (step _ _ (gmsl_cut_alpha hA h)).2
      rw [hpu] at this; exact hu1 (this ho1In)
    have hty : cb = c := by
      have h1 := htype _ hu1C
      have h2 : u - 1 ∈ WT ↔ btype X u = .C := by
        show InS X (quadB X (u - 1)) ↔ _
        have : quadB X (u - 1) = u := by unfold quadB; rw [sub_add_cancel, if_pos ⟨cb, hcb⟩]
        rw [this, ← hmO]; exact inS_fict hoFT
      rw [btype_eq hcb] at h2
      exact burger_iff_C.1 (h2.symm.trans h1)
    subst hty
    set U' := Icc u (o - 1)
    have hmo' := hmo.1
    have key : ∀ y ∈ U', u ≤ FK.partner X y → FK.partner X y ∈ U' := by
      intro y hy hpy
      simp only [U', mem_Icc] at hy ⊢
      refine ⟨hpy, ?_⟩
      unfold FK.partner at hpy ⊢
      rcases eq_or_lt_of_le (show y + 1 ≤ o by omega) with he | hlt
      · rw [he, (mate_of_match hmo).2] at hpy; omega
      · by_cases hb : ∃ c', X (y + 1) = .burger c'
        · obtain ⟨c', hc'⟩ := hb
          obtain ⟨l, hl, hli⟩ := burger_inside hmo hF2 hc' (by omega) hlt
          rw [(mate_of_match hl).1]; omega
        · obtain ⟨n, hn⟩ := order_matched hA (k := y + 1) (fun c h => hb ⟨c, h⟩)
          rw [(mate_of_match hn).2]; have := hn.1; omega
    refine ⟨o, hoFT, by rw [hmO]; exact hcb, ?_⟩
    rw [hmO]
    intro x hx
    set K := cutComp WM WT C u
    have hxK : x ∈ K := hcin u hu x hx
    have hKIn : ∀ y ∈ K, y ∈ In := fun y hy => (step _ _ hy).1 hu
    have inv := eqvGen_invariant (fun y => y ∈ U' ∧ y ∈ K) (fun a b hab => by
      have hab' := Relation.EqvGen.rel _ _ hab
      have hK : a ∈ K ↔ b ∈ K := ⟨fun h => Relation.EqvGen.trans _ _ _ h hab',
        fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hab')⟩
      by_cases haK : a ∈ K
      · have hbK := hK.1 haK
        simp only [haK, hbK, and_true]
        rcases (gmsl_cutAdj_iff hA C a b).1 hab with rfl | ⟨rfl, -⟩
        · have := gmsl_bub_next hA hoFT (k := a); rw [hmO] at this; exact this.symm
        · have hua := hmin _ (hKIn _ haK)
          have hub := hmin _ (hKIn _ hbK)
          constructor
          · intro ha; exact key _ ha hub
          · intro hb; have := key _ hb (by rw [partner_partner hA]; exact hua)
            rwa [partner_partner hA] at this
      · simp [haK, mt hK.2 haK]) hxK
    have hu' : u ∈ U' := by simp only [U', mem_Icc]; omega
    exact (inv.1 ⟨hu', Relation.EqvGen.refl u⟩).1
  · exfalso
    have := (step _ _ (gmsl_cut_tour hA C (u - 1))).2
    rw [loopNext_succ (by rw [sub_add_cancel]; exact hF) (by rw [sub_add_cancel]; exact hf),
      sub_add_cancel] at this
    exact hu1 (this hu)

/-- A simple cycle is the boundary of its inside. -/
theorem gmsl_bdry_eq_of_simple {D : Type*} {M : CombMap D} {T : Set D} {Bd : Set D → Prop}
    {C : Set D} (hsc : IsSimpleCycle M T Bd C) : bdrySet M (cInside M T Bd C) = C := by
  obtain ⟨-, hαC, -, -, -, -, hside⟩ := hsc
  ext d
  unfold bdrySet
  simp only [mem_setOf_eq]
  constructor
  · intro h
    by_contra hd
    exact h (gmsl_inside_step (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hd⟩)))
  · intro hd; have := hside d hd; tauto

/-- **Non-vacuity.** The boundary of a bubble not contained in a larger bubble of the same
type is a maximal simple cycle. -/
theorem gmsl_bdry_maximal (hA : AllM X) {i : ℤ} (hi : IsFT X i)
    (hmaxi : ∀ o, IsFT X o → X (mOf X o) = X (mOf X i) →
      Icc (mOf X i) (i - 1) ⊆ Icc (mOf X o) (o - 1) → o = i) :
    IsMaxSimpleCycle WM WT Set.Finite (btype X (mOf X i))
      (bdrySet WM (Icc (mOf X i) (i - 1))) := by
  obtain ⟨hsc, hty, hIn, -⟩ := gmsl_cone_loops_discrete hA hi
  refine ⟨hsc, hty, fun C' hsc' hty' _ hsub => ?_⟩
  obtain ⟨o, ho, hXo, hsub'⟩ := gmsl_simple_cycle_sub hA hsc' hty'
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
  have hoi : o = i := hmaxi o ho (by rw [hXo, hb, btype_eq hb])
    (by rw [← hIn]; exact hsub.trans hsub')
  subst hoi
  have heq : cInside WM WT Set.Finite C' = Icc (mOf X o) (o - 1) :=
    le_antisymm hsub' (by rw [← hIn]; exact hsub)
  rw [← gmsl_bdry_eq_of_simple hsc', heq]

/-- Characterization of maximal simple cycles through bubbles. -/
theorem gmsl_max_cycle_char (hA : AllM X) :
    (∀ i, IsFT X i → (∀ o, IsFT X o → X (mOf X o) = X (mOf X i) →
        Icc (mOf X i) (i - 1) ⊆ Icc (mOf X o) (o - 1) → o = i) →
      IsMaxSimpleCycle WM WT Set.Finite (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1)))
        ∧ cInside WM WT Set.Finite (bdrySet WM (Icc (mOf X i) (i - 1))) = Icc (mOf X i) (i - 1))
    ∧ ∀ c C, IsMaxSimpleCycle WM WT Set.Finite c C →
      ∃ i, IsFT X i ∧ X (mOf X i) = .burger c ∧ C = bdrySet WM (Icc (mOf X i) (i - 1)) := by
  refine ⟨fun i hi hm => ⟨gmsl_bdry_maximal hA hi hm, (gmsl_cone_loops_discrete hA hi).2.2.1⟩,
    fun c C hC => ?_⟩
  obtain ⟨i, hi, hX, hIn⟩ := gmsl_max_cycle hA hC
  exact ⟨i, hi, hX, by rw [← hIn, gmsl_bdry_eq_of_simple hC.1]⟩

end MapLink
end GMS
