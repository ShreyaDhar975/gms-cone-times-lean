import GMSConeTimes.MapLink3Max

/-!
# `prop-cone-loops-discrete` and `prop-L-nest` in Sheffield's finite encoded maps

Setting: `X` all-matched, `[a, b]` a closed window encoding `(M, r, T)` (`WinEnc`), and `F`-times
whose excursion `[φ(i), i]` lies in `[a, b]`. Boundedness in the finite map is `rootBd r`.
The cut graph of `M` is transported from the word map through `lab` (`WinEnc.fwd_cut`; outside
the window everything is sent to the root dart).

* **`gmsl_window_cone_loops`**: `∂(lab '' P(i))` is a simple cycle of `M` of the type of
  `X_{φ(i)}`, it disconnects exactly `lab '' P(i)` from the root, `Area = i − φ(i)`,
  `Len = |X(φ(i), i)| + 1`.
* **`gmsl_window_L_nest`**: for `P(i) ⊆ P(i')` in the window,
  `∂(lab '' P(i)) ∩ ∂(lab '' P(i')) ≠ ∅ ↔ φ_*(i) ≤ φ(i')`.

`prop-max-cycle` is not transported to finite maps.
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

section
variable {D : Type*} [Fintype D] [DecidableEq D] {X : Seq} {a b : ℤ} {M : CombMap D} {r : D}
  {T Tt : Finset D} (E : WinEnc X a b M r T Tt)
include E

local notation "WM" => wordMap X
local notation "WT" => wT X

lemma WinEnc.fwd_cut (hA : AllM X) {C : Set ℤ} (hC : C ⊆ Icc (a - 1) (b - 1)) {u v : ℤ}
    (h : cutAdj WM WT C u v) :
    Relation.EqvGen (cutAdj M (↑T : Set D) (lab M Tt r a '' C)) (fOut M Tt r a b u)
      (fOut M Tt r a b v) := by
  rcases (gmsl_cutAdj_iff hA C u v).1 h with rfl | ⟨rfl, hu⟩
  · by_cases hU : a - 1 ≤ u ∧ u ≤ b - 1
    · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      have hm := E.loopNext_mem hU.1 hU.2
      unfold fOut; rw [if_pos hU, E.tour_eq hU.1 hU.2]
      split_ifs with hV
      · rfl
      · rw [show loopNext X u = b by omega, E.lab_b]
    · have hfu : fOut M Tt r a b u = r := by unfold fOut; rw [if_neg hU]
      have hfv : fOut M Tt r a b (loopNext X u) = r := by
        unfold fOut
        split_ifs with hV
        · rw [E.loopNext_out hU hV, E.lab_root]
        · rfl
      rw [hfu, hfv]; exact Relation.EqvGen.refl _
  · by_cases hU : a - 1 ≤ u ∧ u ≤ b - 1
    · have hm := E.partner_mem hU.1 hU.2
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨?_, ?_⟩)
      · unfold fOut; rw [if_pos hU, if_pos hm, gmsl_lab_alpha E hU.1 hU.2]
      · unfold fOut; rw [if_pos hU]; rintro ⟨x, hx, he⟩
        have := hC hx
        exact hu (by rwa [gmsl_lab_inj E this.1 this.2 hU.1 hU.2 he] at hx)
    · have hfu : fOut M Tt r a b u = r := by unfold fOut; rw [if_neg hU]
      have hfv : fOut M Tt r a b (FK.partner X u) = r := by
        unfold fOut; rw [if_neg (E.partner_out hU)]
      rw [hfu, hfv]; exact Relation.EqvGen.refl _

lemma WinEnc.fwd_cut_eqv (hA : AllM X) {C : Set ℤ} (hC : C ⊆ Icc (a - 1) (b - 1)) {u v : ℤ}
    (h : Relation.EqvGen (cutAdj WM WT C) u v) :
    Relation.EqvGen (cutAdj M (↑T : Set D) (lab M Tt r a '' C)) (fOut M Tt r a b u)
      (fOut M Tt r a b v) :=
  eqvGen_map' _ (fun _ _ h => E.fwd_cut hA hC h) h

lemma WinEnc.fOut_W {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    fOut M Tt r a b k = lab M Tt r a k := by unfold fOut; rw [if_pos ⟨h1, h2⟩]

lemma WinEnc.bdry_W (hA : AllM X) {U : Set ℤ} (hU : U ⊆ Icc a (b - 1)) :
    bdrySet WM U ⊆ Icc (a - 1) (b - 1) := by
  intro k hk
  rw [gmsl_mem_bdry hA] at hk
  by_cases h : k ∈ U
  · have := hU h; simp only [mem_Icc] at this ⊢; omega
  · have hp : FK.partner X k ∈ U := by tauto
    by_contra hW
    exact E.partner_out (by simpa using hW) (by have := hU hp; simp only [mem_Icc] at this ⊢; omega)

/-- Boundaries are transported by `lab`. -/
lemma WinEnc.bdry_image (hA : AllM X) {U : Set ℤ} (hU : U ⊆ Icc a (b - 1)) :
    bdrySet M (lab M Tt r a '' U) = lab M Tt r a '' bdrySet WM U := by
  refine (E.image_eq (S := bdrySet WM U) (E.bdry_W hA hU) ?_).symm
  intro k h1 h2
  rw [gmsl_mem_bdry hA]
  show _ ↔ ¬ (lab M Tt r a k ∈ lab M Tt r a '' U ↔ M.α (lab M Tt r a k) ∈ lab M Tt r a '' U)
  have hm := E.partner_mem h1 h2
  rw [gmsl_lab_alpha E h1 h2, E.mem_L_iff hU h1 h2, E.mem_L_iff hU hm.1 hm.2]

/-- **`prop-cone-loops-discrete` in Sheffield's finite map.** -/
theorem gmsl_window_cone_loops (hA : AllM X) {i : ℤ} (hi : IsFT X i) (h1 : a ≤ mOf X i)
    (h2 : i ≤ b) :
    IsSimpleCycle M (↑T : Set D) (rootBd r) (bdrySet M (lab M Tt r a '' Icc (mOf X i) (i - 1))) ∧
    CycType (↑T : Set D) (btype X (mOf X i)) (bdrySet M (lab M Tt r a '' Icc (mOf X i) (i - 1))) ∧
    cInside M (↑T : Set D) (rootBd r) (bdrySet M (lab M Tt r a '' Icc (mOf X i) (i - 1))) =
      lab M Tt r a '' Icc (mOf X i) (i - 1) ∧
    ((lab M Tt r a '' Icc (mOf X i) (i - 1)).ncard : ℤ) = i - mOf X i ∧
    {d ∈ lab M Tt r a '' Icc (mOf X i) (i - 1) | M.α d ∉ lab M Tt r a '' Icc (mOf X i) (i - 1)}.ncard
      = (window X (mOf X i) i).orders.length + 1 := by
  set U := Icc (mOf X i) (i - 1) with hUdef
  have hmi := hi.lt
  have hU : U ⊆ Icc a (b - 1) := fun k hk => by simp only [hUdef, mem_Icc] at hk ⊢; omega
  have hUW : U ⊆ Icc (a - 1) (b - 1) := fun k hk => by
    have := hU hk; simp only [mem_Icc] at this ⊢; omega
  set C := bdrySet WM U
  have hCW : C ⊆ Icc (a - 1) (b - 1) := E.bdry_W hA hU
  have hCM : bdrySet M (lab M Tt r a '' U) = lab M Tt r a '' C := E.bdry_image hA hU
  obtain ⟨⟨⟨c0, hc0⟩, -, -, -, -, -, -⟩, hty, -, harea, hlen, -⟩ :=
    gmsl_cone_loops_discrete hA hi
  have hrU : r ∉ lab M Tt r a '' U := E.root_notin hU
  have hinv : ∀ x y, cutAdj M (↑T : Set D) (lab M Tt r a '' C) x y →
      (x ∈ lab M Tt r a '' U ↔ y ∈ lab M Tt r a '' U) := by
    intro x y hxy
    obtain ⟨g1, g2⟩ := E.g_mem x
    have hx : x = lab M Tt r a (E.g x) := (E.lab_g x).symm
    rcases hxy with rfl | ⟨rfl, hxC⟩
    · rw [hx, E.tour_eq g1 g2, E.mem_L_iff hU g1 g2]
      have hm := E.loopNext_mem g1 g2
      by_cases hb : loopNext X (E.g x) = b
      · rw [hb, E.lab_b]
        have : E.g x ∉ U := fun h => by
          have := (gmsl_bub_next hA hi).2 h; rw [hb] at this; have := hU this
          simp only [mem_Icc] at this; omega
        simp only [this, hrU]
      · rw [E.mem_L_iff hU (by omega) (by omega)]; exact (gmsl_bub_next hA hi).symm
    · rw [hx, gmsl_lab_alpha E g1 g2, E.mem_L_iff hU g1 g2,
        E.mem_L_iff hU (E.partner_mem g1 g2).1 (E.partner_mem g1 g2).2]
      have : E.g x ∉ C := fun h => hxC (by rw [hx]; exact ⟨_, h, rfl⟩)
      rw [show C = bdrySet WM U from rfl, gmsl_mem_bdry hA] at this
      tauto
  have hout : ∀ d, d ∉ lab M Tt r a '' U →
      Relation.EqvGen (cutAdj M (↑T : Set D) (lab M Tt r a '' C)) d r := by
    intro d hd
    obtain ⟨g1, g2⟩ := E.g_mem d
    have hk : E.g d ∉ U := fun h => hd ⟨_, h, E.lab_g d⟩
    have ham : a - 1 ∉ U := fun h => by simp only [hUdef, mem_Icc] at h; omega
    have hz := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (gmsl_bub_conn_out hA hi hk))
      (gmsl_bub_conn_out hA hi ham)
    have := E.fwd_cut_eqv hA hCW hz
    rwa [E.fOut_W g1 g2, E.lab_g, E.fOut_W le_rfl (by omega), E.lab_root] at this
  have hInM : cInside M (↑T : Set D) (rootBd r) (lab M Tt r a '' C) = lab M Tt r a '' U := by
    ext d
    show r ∉ cutComp M (↑T : Set D) (lab M Tt r a '' C) d ↔ _
    constructor
    · intro h; by_contra hd; exact h (hout d hd)
    · intro hd hr
      exact hrU ((eqvGen_invariant _ hinv hr).1 hd)
  rw [hCM]
  refine ⟨⟨⟨_, c0, hc0, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hInM, ?_, ?_⟩
  · rw [← hCM]; intro d hd
    unfold bdrySet at hd ⊢; simp only [mem_setOf_eq] at hd ⊢
    rw [E.planar.2.1]; tauto
  · rw [hInM]; exact ⟨lab M Tt r a (mOf X i), _, by simp only [hUdef, mem_Icc]; omega, rfl⟩
  · rw [hInM]; exact ⟨r, hrU⟩
  · rw [hInM]; rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩
    have := E.fwd_cut_eqv hA hCW (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (gmsl_bub_conn_in hA hi hk)) (gmsl_bub_conn_in hA hi hk'))
    rwa [E.fOut_W (hUW hk).1 (hUW hk).2, E.fOut_W (hUW hk').1 (hUW hk').2] at this
  · rw [hInM]; intro d hd d' hd'
    exact Relation.EqvGen.trans _ _ _ (hout d hd) (Relation.EqvGen.symm _ _ (hout d' hd'))
  · rw [hInM, ← hCM]; intro d hd
    unfold bdrySet at hd; simp only [mem_setOf_eq] at hd; tauto
  · rintro _ ⟨k, hk, rfl⟩
    have := hCW hk
    rw [Finset.mem_coe, gmsl_window_T E this.1 this.2]; exact hty k hk
  · rw [E.ncard_image hUW]; exact harea
  · have hset : {d ∈ lab M Tt r a '' U | M.α d ∉ lab M Tt r a '' U} =
        lab M Tt r a '' {k ∈ U | (wordMap X).α k ∉ U} := by
      ext d
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hα⟩
        have := hUW hk
        rw [gmsl_lab_alpha E this.1 this.2, E.mem_L_iff hU (E.partner_mem this.1 this.2).1
          (E.partner_mem this.1 this.2).2] at hα
        exact ⟨k, ⟨hk, by rw [gmsl_word_alpha hA]; exact hα⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hα⟩, rfl⟩
        have := hUW hk
        rw [gmsl_word_alpha hA] at hα
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rw [gmsl_lab_alpha E this.1 this.2, E.mem_L_iff hU (E.partner_mem this.1 this.2).1
          (E.partner_mem this.1 this.2).2]
        exact hα
    rw [hset, E.ncard_image (S := {k ∈ U | (wordMap X).α k ∉ U}) (fun k hk => hUW hk.1)]; exact hlen

/-- **`prop-L-nest` in Sheffield's finite map.** -/
theorem gmsl_window_L_nest (hA : AllM X) {i i' : ℤ} (hi : IsFT X i) (hi' : IsFT X i')
    (h1 : a ≤ mOf X i') (h2 : i' ≤ b)
    (hsub : Icc (mOf X i) (i - 1) ⊆ Icc (mOf X i') (i' - 1)) :
    (bdrySet M (lab M Tt r a '' Icc (mOf X i) (i - 1)) ∩
        bdrySet M (lab M Tt r a '' Icc (mOf X i') (i' - 1))).Nonempty ↔
      phiStar X i ≤ mOf X i' := by
  have hmi := hi'.lt
  have hU' : Icc (mOf X i') (i' - 1) ⊆ Icc a (b - 1) := fun k hk => by
    simp only [mem_Icc] at hk ⊢; omega
  have hU : Icc (mOf X i) (i - 1) ⊆ Icc a (b - 1) := hsub.trans hU'
  rw [E.bdry_image hA hU, E.bdry_image hA hU', ← gmsl_L_nest hA hi hi' hsub]
  have hinj : InjOn (lab M Tt r a) (Icc (a - 1) (b - 1)) := (gmsl_lab_bijOn E).injOn
  rw [← InjOn.image_inter hinj (E.bdry_W hA hU) (E.bdry_W hA hU'), Set.image_nonempty]

end

end MapLink
end GMS
