import GMSConeTimes.MapLinkFin2
import GMSConeTimes.MapLinkInf1

/-!
# Infinite volume, part 3: the word map agrees with Sheffield's finite maps on closed windows

If `[a, b]` is a closed window of `X` and `(M, r, T)` is the finite map encoded by
`X(a) ⋯ X(b)` under Sheffield's bijection (`WinEnc`), then `lab` (Q-edge `k ↦ d_{k+1−a}`)
intertwines all the structure of the infinite word map `wordMap X` with that of `M`, on the
darts `[a − 1, b − 1]` (the dart `b` of the word map is identified with the root `a − 1`):

* `gmsl_window_sigma`: `M.σ (lab k) = lab (σ_X k)` (rotation around vertices);
* `gmsl_window_alpha`: `M.α (lab k) = lab (α_X k)` (edges);
* `gmsl_window_T`, `gmsl_window_Tt`: the FK edge set and the Mullin tree;
* `gmsl_window_tourTt`: the Mullin tour is `k ↦ k + 1`.

So every closed window of the infinite map is literally Sheffield's encoded finite planar map
(planar by `WinEnc.planar`). No assumption on `X` outside `[a, b]` is needed for `σ` in the form
`wSigma X`; the `wordMap` forms assume `AllM X`.

What this does *not* give: an almost-sure closed window around the root. For the infinite
word, a.s. infinitely many matches cross every gap, so no closed window contains `0`. The
infinite map is therefore not an increasing union of Sheffield's finite encoded maps; it is
built directly (`wordMap`), and identified with Sheffield's bijection locally.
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

theorem gmsl_window_tourTt {k : ℤ} (h1 : a - 1 ≤ k) :
    M.tour Tt (lab M Tt r a k) = lab M Tt r a (k + 1) := by
  unfold lab
  rw [show (k + 1 + 1 - a).toNat = (k + 1 - a).toNat + 1 by omega, Function.iterate_succ_apply']

theorem gmsl_window_Tt {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    lab M Tt r a k ∈ Tt ↔ k ∈ wTt X := gmsl_lab_mem_Tt E h1 h2

theorem gmsl_window_T {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    lab M Tt r a k ∈ T ↔ k ∈ wT X := gmsl_lab_mem_T E h1 h2

theorem gmsl_window_sigma' {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.σ (lab M Tt r a k) = lab M Tt r a (wSigma X k) := by
  have hinv := E.planar.2.1
  rw [sigma_eq_tour M hinv Tt E.tree.1]
  unfold wSigma
  by_cases h : lab M Tt r a k ∈ Tt
  · rw [if_pos h, if_pos ((gmsl_lab_mem_Tt E h1 h2).1 h), gmsl_lab_alpha E h1 h2,
      gmsl_window_tourTt E (E.partner_mem h1 h2).1]
    unfold FK.partner; rw [sub_add_cancel]
  · rw [if_neg h, if_neg (fun h' => h ((gmsl_lab_mem_Tt E h1 h2).2 h')),
      gmsl_window_tourTt E h1]

theorem gmsl_window_sigma (hA : AllM X) {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.σ (lab M Tt r a k) = lab M Tt r a ((wordMap X).σ k) := by
  rw [gmsl_word_sigma hA]; exact gmsl_window_sigma' E h1 h2

theorem gmsl_window_alpha (hA : AllM X) {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.α (lab M Tt r a k) = lab M Tt r a ((wordMap X).α k) := by
  rw [gmsl_word_alpha hA]; exact gmsl_lab_alpha E h1 h2

/-- The FK loop permutations agree: `M.tour T ∘ lab = lab ∘ mTour (wordMap X) (wT X)`. -/
theorem gmsl_window_tour (hA : AllM X) {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.tour T (lab M Tt r a k) = lab M Tt r a (mTour (wordMap X) (wT X) k) := by
  rw [gmsl_word_tour hA]; exact gmsl_lab_tour E h1 h2

/-- Summary: on a closed window, `lab` is a bijection `[a − 1, b − 1] → D` conjugating the
rotation, the edge involution, the FK edge set and the Mullin tree of `wordMap X` to those of
Sheffield's encoded map (with the dart `b` read as the root dart `a − 1`). -/
theorem gmsl_window_iso (hA : AllM X) :
    BijOn (lab M Tt r a) (Icc (a - 1) (b - 1)) univ ∧ lab M Tt r a b = lab M Tt r a (a - 1) ∧
    ∀ k ∈ Icc (a - 1) (b - 1),
      (wordMap X).σ k ∈ Icc a b ∧ M.σ (lab M Tt r a k) = lab M Tt r a ((wordMap X).σ k) ∧
      (wordMap X).α k ∈ Icc (a - 1) (b - 1) ∧
        M.α (lab M Tt r a k) = lab M Tt r a ((wordMap X).α k) ∧
      (lab M Tt r a k ∈ T ↔ k ∈ wT X) ∧ (lab M Tt r a k ∈ Tt ↔ k ∈ wTt X) := by
  refine ⟨gmsl_lab_bijOn E, by rw [E.lab_b, E.lab_root], fun k hk => ⟨?_,
    gmsl_window_sigma E hA hk.1 hk.2, ?_, gmsl_window_alpha E hA hk.1 hk.2,
    gmsl_window_T E hk.1 hk.2, gmsl_window_Tt E hk.1 hk.2⟩⟩
  · rw [gmsl_word_sigma hA]; unfold wSigma
    have := E.mate_mem (j := k + 1) (by have := hk.1; omega) (by have := hk.2; omega)
    have := hk.1; have := hk.2
    split_ifs <;> simp only [mem_Icc] <;> omega
  · rw [gmsl_word_alpha hA]; exact E.partner_mem hk.1 hk.2

end

end MapLink
end GMS
