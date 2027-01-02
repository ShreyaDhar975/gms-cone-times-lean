import GMSConeTimes.MapLink3Max

/-!
# The paper's literal Definition `def-max-cycle`, its correction, and a non-vacuity example

Paper (`source/arxiv/x/fk-planar-map.tex`, l.98, Definition `def-max-cycle`):
> A *maximal simple cycle* in the edge set `S` (resp. `S*`) is a simple cycle `C ⊂ S` such that
> the following is true. Let `U` be the set of edges of `Q` disconnected from `∞` by `C`. There
> is no simple cycle `C' ⊂ S` (resp. `C' ⊂ S*`) such that `C'` shares an edge with `C` and `C'`
> disconnects `U` from `∞`.

* `IsMaxSimpleCycleLit` is this literal definition, and **`gmsl_maxLit_never`** proves it is
  never satisfied: `C' = C` is always a witness.
* The correction, `IsMaxSimpleCycle` (in `MapLink2Cycle`), requires the witness to satisfy
  `C' ≠ C`. It is stated there as: every simple cycle `C'` of the same type that shares an edge
  with `C` and disconnects `U` from `∞` equals `C`.
* **Non-vacuity** (`gmsl_cf_maximal`): for the word `X = ⋯ C F C F ⋯` (`cfWord`), the
  boundary of the bubble `P(1) = {0}` is a maximal simple cycle (via `gmsl_bdry_maximal`).
  So `gmsl_max_cycle` has satisfiable hypotheses. This is a deterministic word. For the random
  word, the sufficient condition of `gmsl_bdry_maximal` (no larger bubble of the same type) is
  expected to fail a.s.; a characterization of the maximal cycles of the random map is not
  proved.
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

/-- The paper's literal definition (l.98). -/
def IsMaxSimpleCycleLit {D : Type*} (M : CombMap D) (T : Set D) (Bd : Set D → Prop)
    (c : Burger) (C : Set D) : Prop :=
  IsSimpleCycle M T Bd C ∧ CycType T c C ∧
    ¬ ∃ C', IsSimpleCycle M T Bd C' ∧ CycType T c C' ∧ (C ∩ C').Nonempty ∧
      cInside M T Bd C ⊆ cInside M T Bd C'

/-- **The literal definition is contradictory**: take `C' = C`. -/
theorem gmsl_maxLit_never {D : Type*} (M : CombMap D) (T : Set D) (Bd : Set D → Prop)
    (c : Burger) (C : Set D) : ¬ IsMaxSimpleCycleLit M T Bd c C := by
  rintro ⟨hs, ht, hn⟩
  obtain ⟨d, hd⟩ := hs.1
  exact hn ⟨C, hs, ht, ⟨d, hd, hd⟩, le_rfl⟩

/-- The corrected definition is the literal one with `C' ≠ C` added to the excluded witnesses. -/
theorem gmsl_max_correction {D : Type*} (M : CombMap D) (T : Set D) (Bd : Set D → Prop)
    (c : Burger) (C : Set D) :
    IsMaxSimpleCycle M T Bd c C ↔ IsSimpleCycle M T Bd C ∧ CycType T c C ∧
      ¬ ∃ C', C' ≠ C ∧ IsSimpleCycle M T Bd C' ∧ CycType T c C' ∧ (C ∩ C').Nonempty ∧
        cInside M T Bd C ⊆ cInside M T Bd C' := by
  unfold IsMaxSimpleCycle
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ⟨C', hne, a, b, c, d⟩ => hne (h3 C' a b c d)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun C' a b c d => by by_contra hne; exact h3 ⟨C', hne, a, b, c, d⟩⟩

/-! ### The example `⋯ C F C F ⋯` -/

/-- `X(2k) = C`, `X(2k+1) = F`. -/
def cfWord : Seq := fun k => if k % 2 = 0 then .burger .C else .flex

lemma cf_even (j : ℤ) : cfWord (2 * j) = .burger .C := by
  unfold cfWord; rw [if_pos (by omega)]

lemma cf_odd (j : ℤ) : cfWord (2 * j + 1) = .flex := by
  unfold cfWord; rw [if_neg (by omega)]

lemma cf_match (j : ℤ) : IsMatch cfWord (2 * j) (2 * j + 1) := by
  refine ⟨by omega, .C, cf_even j, ?_, fun n' h1 h2 => by omega⟩
  have : window cfWord (2 * j) (2 * j + 1) = Reduced.empty := by
    unfold window
    rw [segment_eq_range, show (2 * j + 1 - 2 * j + 1).toNat = 2 by omega]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append,
      List.map_cons, List.map_nil, Nat.cast_zero, add_zero, Nat.cast_one]
    rw [cf_even, cf_odd]
    rfl
  rw [this]; simp [Reduced.empty]

lemma cf_allM : AllM cfWord := by
  intro k
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
  · exact ⟨2 * j + 1, Or.inl (by rw [hj]; exact cf_match j)⟩
  · exact ⟨2 * j, Or.inr (by rw [hj]; exact cf_match j)⟩

lemma cf_FT : IsFT cfWord 1 := ⟨by simpa using cf_odd 0, 0, by simpa using cf_match 0⟩

/-- **Non-vacuity of `IsMaxSimpleCycle`.** -/
theorem gmsl_cf_maximal :
    IsMaxSimpleCycle (wordMap cfWord) (wT cfWord) Set.Finite (btype cfWord (mOf cfWord 1))
      (bdrySet (wordMap cfWord) (Icc (mOf cfWord 1) (1 - 1))) := by
  refine gmsl_bdry_maximal cf_allM cf_FT ?_
  intro o ho _ hsub
  have hm1 : mOf cfWord 1 = 0 := mOf_eq (by simpa using cf_match 0)
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' o
  · exfalso; have := ho.1; rw [hj, cf_even] at this; simp at this
  · subst hj
    have hmo : mOf cfWord (2 * j + 1) = 2 * j := mOf_eq (cf_match j)
    rw [hm1, hmo] at hsub
    have := hsub (show (0 : ℤ) ∈ Icc 0 (1 - 1) by simp)
    simp only [mem_Icc] at this
    omega

end MapLink
end GMS
