import GMSConeTimes.MapLink4Inf4
import GMSConeTimes.MapLink2Thm

/-!
# The paper's map lemmas with genuine simple cycles

`MapLink2Thm` proves the three lemmas of GMS §3 on the infinite word map with the *bond-form*
simple cycles of `MapLink2Cycle`. Using `MapLink4Inf4` (bond form ↔ genuine cycle in the infinite
map) we restate them with genuine simple cycles: for a type `c`, `gmse_GC M c C` says that `C` is
a genuine simple cycle of the primal graph (`c = C`, "`C ⊆ S`") or of the dual graph (`c = H`,
"`C ⊆ S*`", vertices = faces of the map).

* `gmse_paper_cone_loops`: for an `F`-time `i`, `∂P(i)` is a genuine simple cycle of `S` or of
  `S*` (according to the type of `X_{φ(i)}`), and the set of triangles it disconnects from `∞`
  is `P(i)` (no extra hypothesis).
* `gmse_paper_max_cycle`: a maximal genuine simple cycle (`IsMaxGenCycle`, maximality quantified
  over genuine simple cycles) is `∂P(i)` for an `F`-time `i` with `X_{φ(i)} = c`; this uses
  `gmse_Cross X` (a.s.; see `MapLink4Inf4`), through `gmse_max_iff`.
* `gmse_paper_L_nest`: for `F`-times with `P(i) ⊆ P(i')`, the genuine cycles `∂P(i)`, `∂P(i')`
  share an edge iff `φ*(i) ≤ φ(i')` (no extra hypothesis).

"Disconnected from `∞`" is `cInside … Set.Finite` (the bounded cut components).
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
variable {D : Type*} (M : CombMap D)

/-- `C` is a genuine simple cycle of type `c`: of the primal graph for `c = C` (`C ⊆ S`), of the
dual graph for `c = H` (`C ⊆ S*`). -/
def gmse_GC : Burger → Set D → Prop
  | .C, C => IsGenCycle M C
  | .H, C => IsGenCycle M.dual C

/-- A maximal genuine simple cycle of type `c` (Definition `def-max-cycle`, with maximality over
genuine simple cycles): no other genuine simple cycle of the same type shares an edge with `C`
and disconnects the inside of `C` from `∞`. -/
def IsMaxGenCycle (T : Set D) (Bd : Set D → Prop) (c : Burger) (C : Set D) : Prop :=
  gmse_GC M c C ∧ CycType T c C ∧
    ∀ C', gmse_GC M c C' → CycType T c C' → (C ∩ C').Nonempty →
      cInside M T Bd C ⊆ cInside M T Bd C' → C' = C

end Defs

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

/-- Bond-form simple cycles of type `c` are genuine simple cycles of type `c`. -/
theorem gmse_simple_gc (hA : AllM X) {c : Burger} {C : Set ℤ} (hC : CycType WT c C)
    (h : IsSimpleCycle WM WT Set.Finite C) : gmse_GC WM c C := by
  cases c
  · exact gmse_inf_primal_fwd hA hC h
  · exact gmse_inf_dual_fwd hA hC h

/-- Under `gmse_Cross X`, the two notions agree. -/
theorem gmse_simple_iff_gc (hA : AllM X) (hX : gmse_Cross X) {c : Burger} {C : Set ℤ}
    (hC : CycType WT c C) : IsSimpleCycle WM WT Set.Finite C ↔ gmse_GC WM c C := by
  cases c
  · exact gmse_inf_primal hA hX hC
  · exact gmse_inf_dual hA hX hC

/-- Under `gmse_Cross X`, maximal genuine simple cycles are the maximal bond-form ones. -/
theorem gmse_max_iff (hA : AllM X) (hX : gmse_Cross X) {c : Burger} {C : Set ℤ} :
    IsMaxGenCycle WM WT Set.Finite c C ↔ IsMaxSimpleCycle WM WT Set.Finite c C := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(gmse_simple_iff_gc hA hX h2).2 h1, h2, fun C' hs ht hn hi =>
      h3 C' (gmse_simple_gc hA ht hs) ht hn hi⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨gmse_simple_gc hA h2 h1, h2, fun C' hs ht hn hi =>
      h3 C' ((gmse_simple_iff_gc hA hX ht).2 hs) ht hn hi⟩

/-- **Lemma `cone_loops_discrete`, genuine-cycle form.** For an `F`-time `i`, `∂P(i)` is a
genuine simple cycle of `S` (if `X_{φ(i)} = C`) or of `S*` (if `X_{φ(i)} = H`), and the set of
triangles it disconnects from `∞` is exactly `P(i)`. -/
theorem gmse_paper_cone_loops (hA : AllM X) {i : ℤ} (hi : IsFT X i) :
    gmse_GC WM (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1))) ∧
    CycType WT (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1))) ∧
    cInside WM WT Set.Finite (bdrySet WM (Icc (mOf X i) (i - 1))) = Icc (mOf X i) (i - 1) := by
  obtain ⟨h1, h2, h3, -⟩ := gmsl_cone_loops_discrete hA hi
  exact ⟨gmse_simple_gc hA h2 h1, h2, h3⟩

/-- **Lemma `max_cycle`, genuine-cycle form** (under `gmse_Cross X`, a.s.). A maximal genuine
simple cycle of type `c` is `∂P(i)` for an `F`-time `i` with `X_{φ(i)} = c`: its inside is
`P(i)`. -/
theorem gmse_paper_max_cycle (hA : AllM X) (hX : gmse_Cross X) {c : Burger} {C : Set ℤ}
    (h : IsMaxGenCycle WM WT Set.Finite c C) :
    ∃ i, IsFT X i ∧ X (mOf X i) = .burger c ∧
      cInside WM WT Set.Finite C = Icc (mOf X i) (i - 1) :=
  gmsl_max_cycle hA ((gmse_max_iff hA hX).1 h)

/-- **Lemma `L_nest`, genuine-cycle form.** For `F`-times `i`, `i'` with `P(i) ⊆ P(i')`, the
genuine simple cycles `∂P(i)` and `∂P(i')` share an edge iff `φ*(i) ≤ φ(i')`. -/
theorem gmse_paper_L_nest (hA : AllM X) {i i' : ℤ} (hi : IsFT X i) (hi' : IsFT X i')
    (hsub : Icc (mOf X i) (i - 1) ⊆ Icc (mOf X i') (i' - 1)) :
    gmse_GC WM (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1))) ∧
    gmse_GC WM (btype X (mOf X i')) (bdrySet WM (Icc (mOf X i') (i' - 1))) ∧
    ((bdrySet WM (Icc (mOf X i) (i - 1)) ∩ bdrySet WM (Icc (mOf X i') (i' - 1))).Nonempty ↔
      phiStar X i ≤ mOf X i') :=
  ⟨(gmse_paper_cone_loops hA hi).1, (gmse_paper_cone_loops hA hi').1, gmsl_L_nest hA hi hi' hsub⟩


end MapLink
end GMS
