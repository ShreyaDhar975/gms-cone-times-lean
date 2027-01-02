import GMSConeTimes.MapLink4Paper

/-!
# `gmse_Cross` holds almost surely

`gmse_Cross X` (`MapLink4Inf3`: every finite interval `[L, R]` is straddled by a match
`m < L ≤ R < o`) holds for `μ_p`-a.e. `X`:

* `gmse6_cross_of`: deterministically, if `X` is all-matched and the past stack
  `X(-∞, n)` (`pastStack X n`, the indices `k ≤ n` whose burger is not consumed by time `n`) is
  infinite for every `n`, then `gmse_Cross X`. Indeed, given `L, R`, the infinite set
  `pastStack X R ⊆ (-∞, R]` contains some `m < L`; `X m` is a burger matched (all-matched) to
  some `o`, and `o > R` by definition of the past stack.
* `gmse6_ae_cross`: combine with `ae_allM` (Sheffield's P2) and Sheffield's
  `infinite_stacks_ae` (U3: `X(-∞, n)` and `X(n, ∞)` are a.s. infinite).

Consequently the hypothesis `gmse_Cross X` can be dropped almost surely:
`gmse6_ae_inf_primal`, `gmse6_ae_inf_dual`, `gmse6_ae_simple_iff_gc`, `gmse6_ae_max_iff`,
`gmse6_ae_paper_max_cycle`.
-/

open Sheffield Sheffield.Proved Set MeasureTheory

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

/-- Deterministic criterion: all-matched + infinite past stacks imply `gmse_Cross`. -/
theorem gmse6_cross_of {X : Seq} (hA : AllM X) (hS : ∀ n : ℤ, (pastStack X n).Infinite) :
    gmse_Cross X := by
  intro L R
  obtain ⟨m, hm, hmL⟩ : ∃ m ∈ pastStack X R, m < L := by
    by_contra hc
    push Not at hc
    apply hS R
    refine (Set.finite_Icc L R).subset ?_
    intro k hk
    exact ⟨hc k hk, hk.1⟩
  obtain ⟨hmR, hnone | ⟨o, ho, hRo⟩⟩ := hm
  · obtain ⟨l, hl⟩ := hA m
    exact absurd ⟨l, hl⟩ (Var.phi_none hnone.1)
  · refine ⟨m, o, ?_, hmL, hRo⟩
    rcases Var.phi_some ho with h | h
    · exact h
    · have := h.1; omega

/-- **`gmse_Cross` holds almost surely.** -/
theorem gmse6_ae_cross (p : unitInterval) : ∀ᵐ X ∂(mu p), gmse_Cross X := by
  filter_upwards [ae_allM p, infinite_stacks_ae p] with X hA hS
  exact gmse6_cross_of hA (fun n => (hS n).1)

/-! ### Almost-sure versions without the `gmse_Cross` hypothesis -/

/-- A.s., for every `C ⊆ S`, bond-form simple cycles of the infinite word map are exactly the
genuine simple cycles of its primal graph. -/
theorem gmse6_ae_inf_primal (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ C : Set ℤ, CycType (wT X) .C C →
      (IsSimpleCycle (wordMap X) (wT X) Set.Finite C ↔ IsGenCycle (wordMap X) C) := by
  filter_upwards [ae_allM p, gmse6_ae_cross p] with X hA hX C hC
  exact gmse_inf_primal hA hX hC

/-- A.s., for every `C ⊆ S*`, bond-form simple cycles of the infinite word map are exactly the
genuine simple cycles of its dual graph. -/
theorem gmse6_ae_inf_dual (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ C : Set ℤ, CycType (wT X) .H C →
      (IsSimpleCycle (wordMap X) (wT X) Set.Finite C ↔ IsGenCycle (wordMap X).dual C) := by
  filter_upwards [ae_allM p, gmse6_ae_cross p] with X hA hX C hC
  exact gmse_inf_dual hA hX hC

/-- A.s., bond-form simple cycles of type `c` are exactly genuine simple cycles of type `c`. -/
theorem gmse6_ae_simple_iff_gc (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (c : Burger) (C : Set ℤ), CycType (wT X) c C →
      (IsSimpleCycle (wordMap X) (wT X) Set.Finite C ↔ gmse_GC (wordMap X) c C) := by
  filter_upwards [ae_allM p, gmse6_ae_cross p] with X hA hX c C hC
  exact gmse_simple_iff_gc hA hX hC

/-- A.s., maximal genuine simple cycles are exactly the maximal bond-form simple cycles. -/
theorem gmse6_ae_max_iff (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (c : Burger) (C : Set ℤ),
      (IsMaxGenCycle (wordMap X) (wT X) Set.Finite c C ↔
        IsMaxSimpleCycle (wordMap X) (wT X) Set.Finite c C) := by
  filter_upwards [ae_allM p, gmse6_ae_cross p] with X hA hX c C
  exact gmse_max_iff hA hX

/-- **Lemma `max_cycle`, genuine-cycle form, almost surely.** For `μ_p`-a.e. `X`, every maximal
genuine simple cycle of type `c` of the infinite word map is `∂P(i)` for an `F`-time `i` with
`X_{φ(i)} = c`: its inside is `P(i)`. -/
theorem gmse6_ae_paper_max_cycle (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (c : Burger) (C : Set ℤ),
      IsMaxGenCycle (wordMap X) (wT X) Set.Finite c C →
        ∃ i, IsFT X i ∧ X (mOf X i) = .burger c ∧
          cInside (wordMap X) (wT X) Set.Finite C = Icc (mOf X i) (i - 1) := by
  filter_upwards [ae_allM p, gmse6_ae_cross p] with X hA hX c C h
  exact gmse_paper_max_cycle hA hX h

end MapLink
end GMS

