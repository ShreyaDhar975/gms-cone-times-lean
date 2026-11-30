import GMSConeTimes.ConeLimit4b

/-!
# Theorem `thm-cone-limit`, item (2): laminarity of `F`-excursions

`excursion_laminar`: if `X_i = F` is matched to `m` and `X_{i'} = F` is matched to `m'`, the
integer intervals `[m, i]` and `[m', i']` are nested or disjoint (the parenthesis structure of the
matching; an `F` consumes the most recent burger).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- A burger matched after time `c` is still present in `X(j, c)` for `j ≤` its position. -/
lemma burger_present {X : Seq} {m' i' j c : ℤ} (h : IsMatch X m' i') (hj : j ≤ m') (hc1 : m' ≤ c)
    (hc2 : c < i') : (window X j c).burgers ≠ [] := by
  obtain ⟨hmi, b, hb, -, hmin⟩ := h
  have hbin : b ∈ (window X m' c).burgers := by
    rcases lt_or_eq_of_le hc1 with hlt | heq
    · exact hmin c hlt hc2
    · subst heq
      have e : window X m' m' = Reduced.step Reduced.empty (X m') := by
        have := window_succ_gen X (a := m') (b := m' - 1) (by omega)
        rw [show m' - 1 + 1 = m' by ring] at this
        rw [this, window_empty X (show m' - 1 < m' by omega)]
      rw [e, hb]; simp [Reduced.step, Reduced.empty]
  intro h0
  have h1 : (window X m' c).burgers = [] := noBurger_suffix hj h0
  rw [h1] at hbin
  exact absurd hbin (by simp)

theorem excursion_laminar {X : Seq} {m i m' i' : ℤ} (h : IsMatch X m i) (hF : X i = .flex)
    (h' : IsMatch X m' i') (hF' : X i' = .flex) :
    (i < m' ∨ i' < m) ∨ (m ≤ m' ∧ i' ≤ i) ∨ (m' ≤ m ∧ i ≤ i') := by
  have hmi := h.1
  have hmi' := h'.1
  -- `X i` and `X i'` are orders, `X m` and `X m'` burgers
  have hne1 : m' ≠ i := by
    rintro rfl; obtain ⟨-, b, hb, -⟩ := h'; rw [hF] at hb; exact absurd hb (by simp)
  have hne2 : m ≠ i' := by
    rintro rfl; obtain ⟨-, b, hb, -⟩ := h; rw [hF'] at hb; exact absurd hb (by simp)
  by_cases hd : i < m' ∨ i' < m
  · exact Or.inl hd
  push Not at hd
  obtain ⟨hd1, hd2⟩ := hd
  rcases lt_trichotomy m m' with hmm | hmm | hmm
  · rcases le_or_gt i' i with hii | hii
    · exact Or.inr (Or.inl ⟨hmm.le, hii⟩)
    · exfalso
      exact burger_present h' (j := m + 1) (c := i - 1) (by omega) (by omega) (by omega)
        (noBurger_of_match h hF)
  · subst hmm
    have := Sheffield.isMatch_unique X h h'
    exact Or.inr (Or.inl ⟨le_rfl, this.symm.le⟩)
  · rcases le_or_gt i i' with hii | hii
    · exact Or.inr (Or.inr ⟨hmm.le, hii⟩)
    · exfalso
      exact burger_present h (j := m' + 1) (c := i' - 1) (by omega) (by omega) (by omega)
        (noBurger_of_match h' hF')

end PS
end GMS
