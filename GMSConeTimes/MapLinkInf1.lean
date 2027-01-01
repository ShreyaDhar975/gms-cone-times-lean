import GMSConeTimes.MapLinkDefs

/-!
# Infinite volume, part 1: the infinite FK planar map of a bi-infinite word, as a `CombMap ℤ`

Sheffield's library encodes only *finite* maps (`CombMap D` with `Fintype D`), and the
Benjamini–Schramm limit is not formalized there. We build the infinite-volume map directly
from the word, as the paper does (§2.1: "the inverse of the procedure"), as a genuine
combinatorial map on the dart set `ℤ` (dart `k` = Q-edge `λ(k)` = corner visited by the
exploration path `λ` at time `k`, with GMS's index convention):

* `α k = partner X k = φ(k + 1) − 1`: the two darts of an edge are the two visits of `λ` to
  its quadrilateral;
* `σ k = φ(k + 1)` if the quadrilateral of `k` is an `H`-quadrilateral (its diagonal is in the
  Mullin tree `Tt`), and `k + 1` otherwise: this is Sheffield's identity
  `σ x = tour_Tt (α_Tt x)` with `tour_Tt k = k + 1` (the exploration path);
* the FK edge set `wT X = {k | InS X (quadB X k)}`, the Mullin tree `wTt X`.

`MapLinkInf3` proves that on every closed window this is exactly Sheffield's encoded finite
map (`gmsl_window_sigma` etc.). Main result here:

* **`gmsl_word_tour`**: `mTour (wordMap X) (wT X) = loopNext X` — GMS's `π` is the FK loop
  permutation `σ ∘ α_T` of the infinite map.

Junk: if some symbol of `X` is unmatched (a null event), `wordMap X` is the trivial map.
-/

open Sheffield Set

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

variable {X : Seq}

lemma gmsl_quadB_mate (hA : AllM X) (p : ℤ) : quadB X (mate X p - 1) = quadB X (p - 1) := by
  unfold quadB
  simp only [sub_add_cancel]
  obtain ⟨l, hl⟩ := hA p
  by_cases hb : ∃ c, X p = .burger c
  · obtain ⟨c, hc⟩ := hb
    have hm := matched_burger hc hl
    rw [(mate_of_match hm).1]
    have : ¬ ∃ c, X l = .burger c := fun ⟨c', h⟩ => not_burger_of_isMatch hm c' h
    rw [if_neg this, if_pos ⟨c, hc⟩, (mate_of_match hm).2]
  · have hm := matched_order (fun c h => hb ⟨c, h⟩) hl
    rw [(mate_of_match hm).2, if_neg hb, if_pos (burger_of_isMatch hm)]

/-- The rotation of the word map. -/
def wSigma (X : Seq) (k : ℤ) : ℤ := if btype X (quadB X k) = .H then mate X (k + 1) else k + 1

/-- Its inverse. -/
def wSigmaInv (X : Seq) (j : ℤ) : ℤ := if btype X (quadB X (j - 1)) = .H then mate X j - 1 else j - 1

lemma wSigmaInv_wSigma (hA : AllM X) (k : ℤ) : wSigmaInv X (wSigma X k) = k := by
  unfold wSigma
  split_ifs with h
  · unfold wSigmaInv
    rw [gmsl_quadB_mate hA, add_sub_cancel_right, if_pos h, mate_mate hA, add_sub_cancel_right]
  · unfold wSigmaInv
    rw [add_sub_cancel_right, if_neg h]

lemma wSigma_wSigmaInv (hA : AllM X) (j : ℤ) : wSigma X (wSigmaInv X j) = j := by
  unfold wSigmaInv
  split_ifs with h
  · unfold wSigma
    have : quadB X (mate X j - 1) = quadB X (j - 1) := gmsl_quadB_mate hA j
    rw [this, if_pos h, sub_add_cancel, mate_mate hA]
  · unfold wSigma
    rw [if_neg h, sub_add_cancel]

/-- The infinite FK planar map encoded by `X` (trivial junk map if `X` is not all-matched). -/
def wordMap (X : Seq) : CombMap ℤ :=
  if hA : AllM X then
    ⟨⟨wSigma X, wSigmaInv X, wSigmaInv_wSigma hA, wSigma_wSigmaInv hA⟩,
      ⟨FK.partner X, FK.partner X, partner_partner hA, partner_partner hA⟩⟩
  else ⟨1, 1⟩

/-- The FK edge set `S` of the word map. -/
def wT (X : Seq) : Set ℤ := {k | InS X (quadB X k)}

/-- The Mullin spanning tree of the word map (the `H`-quadrilaterals). -/
def wTt (X : Seq) : Set ℤ := {k | btype X (quadB X k) = .H}

lemma gmsl_word_sigma (hA : AllM X) (k : ℤ) : (wordMap X).σ k = wSigma X k := by
  unfold wordMap; rw [dif_pos hA]; rfl

lemma gmsl_word_alpha (hA : AllM X) (k : ℤ) : (wordMap X).α k = FK.partner X k := by
  unfold wordMap; rw [dif_pos hA]; rfl

/-- `α` is a fixed-point-free involution. -/
lemma gmsl_word_alpha_inv (hA : AllM X) (k : ℤ) : (wordMap X).α ((wordMap X).α k) = k := by
  rw [gmsl_word_alpha hA, gmsl_word_alpha hA, partner_partner hA]

lemma gmsl_word_alpha_ne (hA : AllM X) (k : ℤ) : (wordMap X).α k ≠ k := by
  rw [gmsl_word_alpha hA]
  unfold FK.partner
  intro h
  have he : mate X (k + 1) = k + 1 := by omega
  obtain ⟨l, hl⟩ := hA (k + 1)
  have := gmsl_mate_of_matched' hl
  rw [he] at this
  subst this
  rcases hl with h | h <;> exact absurd h.1 (lt_irrefl _)
where
  gmsl_mate_of_matched' {j l : ℤ} (h : Matched X j l) : mate X j = l := by
    unfold mate; rw [PS.phi_eq_some_iff.2 h]; rfl

/-- `T` is a union of edges. -/
lemma gmsl_wT_alpha (hA : AllM X) (k : ℤ) : (wordMap X).α k ∈ wT X ↔ k ∈ wT X := by
  rw [gmsl_word_alpha hA]
  unfold wT FK.partner
  simp only [mem_setOf_eq]
  rw [gmsl_quadB_mate hA, add_sub_cancel_right]

/-- The exploration path: `tour_Tt k = k + 1` (the Mullin tour visits the darts in time order). -/
theorem gmsl_word_tourTt (hA : AllM X) (k : ℤ) : mTour (wordMap X) (wTt X) k = k + 1 := by
  unfold mTour
  rw [gmsl_word_sigma hA]
  by_cases h : k ∈ wTt X
  · rw [if_pos h, gmsl_word_alpha hA]
    have h' : btype X (quadB X (FK.partner X k)) = .H := by
      unfold FK.partner; rw [gmsl_quadB_mate hA, add_sub_cancel_right]; exact h
    unfold wSigma; rw [if_pos h']
    unfold FK.partner; rw [sub_add_cancel, mate_mate hA]
  · have h' : ¬ btype X (quadB X k) = .H := h
    simp [wSigma, h, h']

/-- **The FK loop permutation of the infinite map is GMS's `π`.** -/
theorem gmsl_word_tour (hA : AllM X) (k : ℤ) : mTour (wordMap X) (wT X) k = loopNext X k := by
  unfold mTour
  rw [gmsl_word_sigma hA, gmsl_word_alpha hA]
  obtain ⟨l, hl⟩ := hA (k + 1)
  by_cases hb : ∃ c, X (k + 1) = .burger c
  · obtain ⟨c, hc⟩ := hb
    have hm := matched_burger hc hl
    have hq : quadB X k = k + 1 := by unfold quadB; rw [if_pos ⟨c, hc⟩]
    have hmk := (mate_of_match hm).1
    have hpk : FK.partner X k = l - 1 := by unfold FK.partner; rw [hmk]
    have hql : quadB X (l - 1) = k + 1 := by
      have := gmsl_quadB_mate hA (k + 1); rw [hmk, add_sub_cancel_right, hq] at this; exact this
    have hnf : X (k + 1) ≠ .flex := by rw [hc]; simp
    have hfict : FictB X (k + 1) ↔ X l = .flex := by
      unfold FictB; rw [hmk]; exact ⟨fun h => h.2, fun h => ⟨⟨c, hc⟩, h⟩⟩
    have hT : k ∈ wT X ↔ (c = .H ∧ X l ≠ .flex) ∨ (c = .C ∧ X l = .flex) := by
      show InS X (quadB X k) ↔ _
      unfold InS; rw [hq, btype_eq hc, hmk]
    have hsig1 : wSigma X (l - 1) = if c = .H then k + 1 else l := by
      unfold wSigma; rw [hql, btype_eq hc, sub_add_cancel, (mate_of_match hm).2]
    have hsig2 : wSigma X k = if c = .H then l else k + 1 := by
      unfold wSigma; rw [hq, btype_eq hc, hmk]
    have hln : loopNext X k = if X l = .flex then l else k + 1 := by
      unfold loopNext; rw [hmk]; by_cases hF : X l = .flex <;> simp [hF, hnf, hfict]
    rw [hln]
    by_cases hin : k ∈ wT X
    · rw [if_pos hin, hpk, hsig1]; rw [hT] at hin
      cases c <;> by_cases hF : X l = .flex <;> simp_all
    · rw [if_neg hin, hsig2]; rw [hT] at hin
      cases c <;> by_cases hF : X l = .flex <;> simp_all
  · have hm := matched_order (fun c h => hb ⟨c, h⟩) hl
    obtain ⟨c, hc⟩ := burger_of_isMatch hm
    have hq : quadB X k = l := by unfold quadB; rw [if_neg hb, (mate_of_match hm).2]
    have hmk := (mate_of_match hm).2
    have hpk : FK.partner X k = l - 1 := by unfold FK.partner; rw [hmk]
    have hql : quadB X (l - 1) = l := by
      unfold quadB; rw [sub_add_cancel, if_pos ⟨c, hc⟩]
    have hfict : ¬ FictB X (k + 1) := fun h => hb h.1
    have hT : k ∈ wT X ↔ (c = .H ∧ X (k + 1) ≠ .flex) ∨ (c = .C ∧ X (k + 1) = .flex) := by
      show InS X (quadB X k) ↔ _
      unfold InS; rw [hq, btype_eq hc, (mate_of_match hm).1]
    have hsig1 : wSigma X (l - 1) = if c = .H then k + 1 else l := by
      unfold wSigma; rw [hql, btype_eq hc, sub_add_cancel, (mate_of_match hm).1]
    have hsig2 : wSigma X k = if c = .H then l else k + 1 := by
      unfold wSigma; rw [hq, btype_eq hc, hmk]
    have hln : loopNext X k = if X (k + 1) = .flex then l else k + 1 := by
      unfold loopNext; rw [hmk]; by_cases hF : X (k + 1) = .flex <;> simp [hF, hfict]
    rw [hln]
    by_cases hin : k ∈ wT X
    · rw [if_pos hin, hpk, hsig1]; rw [hT] at hin
      cases c <;> by_cases hF : X (k + 1) = .flex <;> simp_all
    · rw [if_neg hin, hsig2]; rw [hT] at hin
      cases c <;> by_cases hF : X (k + 1) = .flex <;> simp_all

lemma gmsl_word_tour_eq (hA : AllM X) : mTour (wordMap X) (wT X) = loopNext X :=
  funext (gmsl_word_tour hA)

end MapLink
end GMS
