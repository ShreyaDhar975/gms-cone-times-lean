import GMSConeTimes.MapLinkInf2
import GMSConeTimes.MapLinkInf3

/-!
# The §2 lemmas of the paper in map language

Statements about the infinite FK map `(M, T) = (wordMap X, wT X)` of an all-matched word (and,
for a closed window, about Sheffield's encoded finite map), in terms of the intrinsic notions of
`MapLinkDefs`. `P(i) = λ([φ(i), i − 1]) = Icc (mOf X i) (i - 1)` (GMS's `bub`).

* `gmsl_loops_are_L` (part of `prop-max-cycle`/`orbit_finite_iff`): every FK loop of `M` is
  `L(o)` for an `F`-time `o`, i.e. the tour orbit of the dart `φ(o)`, with greatest dart `o − 1`.
* **`gmsl_discrete_components`** (`prop-discrete-components`): the bounded complementary
  components of the FK loop `L(o)` are exactly the bubbles `P(i)`, `i ∈ Θ(o)`.
* **`gmsl_cone_loops_component`** (`prop-cone-loops-discrete`, for the bubbles that are
  components): such a component `U = P(i)` is a union of tour cycles, has area `i − φ(i)`,
  boundary length `|X(φ(i), i)| + 1`, and is primal iff `X_{φ(i)} = C` (`i ∈ 𝓘^L`).
* `gmsl_max_cycle_component` (`prop-max-cycle`, in its use in the paper): every bounded
  complementary component of an FK loop is `P(i)` for some `F`-time `i`.
* `gmsl_window_components`: the same description inside Sheffield's finite encoded map, for a
  loop `L(o)` contained in a closed window.

NOT formalized: the general `prop-cone-loops-discrete` for an arbitrary `F`-time (the
existence of a *simple cycle* `C ⊆ S` cutting `P(i)` off, which needs a notion of simple cycle
in a combinatorial map); `prop-max-cycle` for arbitrary maximal simple cycles; and
`prop-L-nest`. These are not used by the proof of `thm-loop-limit` (only their consequence
`prop-discrete-components`, proved here, is).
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

/-- Every FK loop of the infinite map is `L(o)` for an `F`-time `o`. -/
theorem gmsl_loops_are_L (hA : AllM X) {L : Set ℤ} (hL : IsMLoop (wordMap X) (wT X) L) :
    ∃ o, IsFT X o ∧ L = mOrbit (wordMap X) (wT X) (mOf X o) ∧ IsGreatest L (o - 1) := by
  obtain ⟨k, rfl, hfin⟩ := hL
  rw [← gmsl_orbit_eq hA] at hfin ⊢
  obtain ⟨o, ho, he, hg⟩ := orbit_finite_iff hA hfin
  exact ⟨o, ho, by rw [he, gmsl_orbit_eq hA], hg⟩

/-- **`prop-discrete-components`**, map form. -/
theorem gmsl_discrete_components (hA : AllM X) {o : ℤ} (ho : IsFT X o) {U : Set ℤ} :
    IsMBdd (wordMap X) (wT X) Set.Finite (mOrbit (wordMap X) (wT X) (mOf X o)) U ↔
      ∃ i ∈ thetaO X o, U = Icc (mOf X i) (i - 1) := by
  rw [← gmsl_orbit_eq hA, ← gmsl_isBddComp_eq hA]
  exact isBddComp_iff hA ho

/-- **`prop-cone-loops-discrete`** for the bounded complementary components. -/
theorem gmsl_cone_loops_component (hA : AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ thetaO X o) :
    (∀ k ∈ Icc (mOf X i) (i - 1), mTour (wordMap X) (wT X) k ∈ Icc (mOf X i) (i - 1)) ∧
    ((Icc (mOf X i) (i - 1)).ncard : ℤ) = i - mOf X i ∧
    mBdryLen (wordMap X) (mOrbit (wordMap X) (wT X) (mOf X o)) (Icc (mOf X i) (i - 1)) =
      (window X (mOf X i) i).orders.length + 1 ∧
    (mPrimal (wordMap X) (wT X) (mOrbit (wordMap X) (wT X) (mOf X o)) (Icc (mOf X i) (i - 1)) ↔
      X (mOf X i) = .burger .C) := by
  have hiF : IsFT X i := (mem_thetaO.1 hi).1.1
  refine ⟨fun k hk => by rw [gmsl_word_tour hA]; exact next_mem hA hiF hk, ?_, ?_, ?_⟩
  · have := ncard_bub hiF; unfold bub at this; rw [this]; have := hiF.lt; omega
  · rw [← gmsl_orbit_eq hA, ← gmsl_bdryLen_eq hA]; exact bdryLen_eq hA ho hi
  · rw [← gmsl_orbit_eq hA, ← gmsl_primal_eq hA]
    have := isPrimalComp_iff hA ho hi
    unfold bub at this
    rw [this]
    obtain ⟨c, hc⟩ := burger_of_isMatch hiF.match
    unfold fdir; rw [btype_eq hc, hc]
    cases c <;> simp

/-- `prop-max-cycle`, in the form used by the paper: every bounded complementary component of
an FK loop is `P(i)` for an `F`-time `i`. -/
theorem gmsl_max_cycle_component (hA : AllM X) {L U : Set ℤ}
    (hL : IsMLoop (wordMap X) (wT X) L) (hU : IsMBdd (wordMap X) (wT X) Set.Finite L U) :
    ∃ i, IsFT X i ∧ U = Icc (mOf X i) (i - 1) := by
  obtain ⟨o, ho, rfl, -⟩ := gmsl_loops_are_L hA hL
  obtain ⟨i, hi, rfl⟩ := (gmsl_discrete_components hA ho).1 hU
  exact ⟨i, (mem_thetaO.1 hi).1.1, rfl⟩

/-- Whether the loop `L(o)` surrounds a primal cluster: iff `X_{φ(o)} = H`. -/
theorem gmsl_surr_primal (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    mSurrPrimal (wordMap X) (wT X) Set.Finite (mOrbit (wordMap X) (wT X) (mOf X o)) ↔
      fdir X o = .H := by
  rw [← gmsl_orbit_eq hA, ← gmsl_surrPrimal_eq hA]; exact surrPrimal_iff hA ho

/-! ### The same inside Sheffield's finite encoded map -/

section
variable {D : Type*} [Fintype D] [DecidableEq D] {a b : ℤ} {M : CombMap D} {r : D}
  {T Tt : Finset D}

/-- **`prop-discrete-components` in Sheffield's finite map.** Let `[a, b]` be a closed window
of an all-matched word encoding `(M, r, T)`, and `o` an `F`-time with `[φ(o), o] ⊆ [a, b]`.
Then `lab '' L(o)` is a tour cycle (FK loop) of `(M, T)` avoiding the root, and the
complementary components of it not containing the root are exactly the `lab '' P(i)`,
`i ∈ Θ(o)`. -/
theorem gmsl_window_components (E : WinEnc X a b M r T Tt) (hA : AllM X) {o : ℤ}
    (ho : IsFT X o) (h1 : a ≤ mOf X o) (h2 : o ≤ b) :
    lab M Tt r a '' orbit X (mOf X o) = mOrbit M (↑T : Set D) (lab M Tt r a (mOf X o)) ∧
    r ∉ lab M Tt r a '' orbit X (mOf X o) ∧
    ∀ V, IsMBdd M (↑T : Set D) (rootBd r) (lab M Tt r a '' orbit X (mOf X o)) V ↔
      ∃ i ∈ thetaO X o, V = lab M Tt r a '' Icc (mOf X i) (i - 1) := by
  have hsub : orbit X (mOf X o) ⊆ Icc a (b - 1) := by
    rw [orbit_eq_top hA ho]
    intro k hk
    have := top_subset hk
    simp only [mem_Icc] at this ⊢; omega
  refine ⟨gmsl_loop_image E hsub rfl, gmsl_root_notin_loop E hsub, fun V => ⟨?_, ?_⟩⟩
  · intro hV
    obtain ⟨U, hU, rfl⟩ := gmsl_bddComp' E hsub hV
    obtain ⟨i, hi, rfl⟩ := (isBddComp_iff hA ho).1 hU
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hU : IsBddComp X (orbit X (mOf X o)) (bub X i) := (isBddComp_iff hA ho).2 ⟨i, hi, rfl⟩
    exact (gmsl_bddComp E hsub hU).2
end

end MapLink
end GMS
