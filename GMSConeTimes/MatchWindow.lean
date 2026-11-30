import GMSConeTimes.KRegVar

/-!
# The match function `φ` of a flexible order, in terms of reduced words

For `X_i = F` matched to the burger at `m` (`IsMatch X m i`, i.e. `φ(i) = m`):
* `noBurger_of_match`: `X(m+1, i−1)` contains no burgers (the consumed burger is on top);
* `match_le_iff`: for `j < i`, `m ≤ j` iff `X(j+1, i−1)` contains no burgers.
* `ae_flex_match`: a.s. every `F` is matched to an earlier burger (Sheffield's `allmatched`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma extractLast_none_imp {α : Type*} (P : α → Bool) :
    ∀ l : List α, extractLast P l = none → ∀ x ∈ l, P x = false
  | [], _, x, hx => absurd hx (by simp)
  | a :: l, h, x, hx => by
    simp only [extractLast] at h
    rcases h' : extractLast P l with _ | ⟨y, l'⟩
    · rw [h'] at h
      simp only at h
      by_cases ha : P a = true
      · rw [if_pos ha] at h; exact absurd h (by simp)
      · rcases List.mem_cons.1 hx with rfl | hx
        · simpa using ha
        · exact extractLast_none_imp P l h' x hx
    · rw [h'] at h; exact absurd h (by simp)

/-- The consumed burger is on top: `X(m+1, i−1)` has no burgers. -/
theorem noBurger_of_match {X : Seq} {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex) :
    (window X (m + 1) (i - 1)).burgers = [] := by
  obtain ⟨hmi, b, hb, hout, hmin⟩ := h
  -- the invariant along `X(m, m+t)` for `m + t < i`
  have key : ∀ t : ℕ, m + t < i → window X m (m + t) =
      ⟨(window X (m + 1) (m + t)).orders, b :: (window X (m + 1) (m + t)).burgers⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      have e1 : window X m (m + ((0 : ℕ) : ℤ)) = Reduced.step Reduced.empty (X m) := by
        rw [show m + ((0 : ℕ) : ℤ) = (m - 1) + 1 by push_cast; ring,
          window_succ_gen X (by omega), window_empty X (by omega)]
        congr 1; ring_nf
      rw [e1, window_empty X (by push_cast; omega), hb]
      rfl
    | succ t ih =>
      intro ht
      have ih' := ih (by push_cast at ht ⊢; omega)
      have e1 : window X m (m + ((t + 1 : ℕ) : ℤ)) =
          Reduced.step (window X m (m + t)) (X (m + t + 1)) := by
        rw [show m + ((t + 1 : ℕ) : ℤ) = m + t + 1 by push_cast; ring]
        exact window_succ_gen X (by omega)
      have e2 : window X (m + 1) (m + ((t + 1 : ℕ) : ℤ)) =
          Reduced.step (window X (m + 1) (m + t)) (X (m + t + 1)) := by
        rw [show m + ((t + 1 : ℕ) : ℤ) = m + t + 1 by push_cast; ring]
        exact window_succ_gen X (by omega)
      have hbin : b ∈ (window X m (m + ((t + 1 : ℕ) : ℤ))).burgers :=
        hmin _ (by push_cast; omega) (by push_cast at ht ⊢; omega)
      rw [e1, ih'] at hbin ⊢
      rw [e2]
      set O := (window X (m + 1) (m + t)).orders
      set R := (window X (m + 1) (m + t)).burgers
      have hB : window X (m + 1) (m + t) = ⟨O, R⟩ := rfl
      rw [hB]
      have hfill : ∀ o : Demand, b ∈ (Reduced.fill ⟨O, b :: R⟩ o).burgers →
          Reduced.fill ⟨O, b :: R⟩ o = ⟨(Reduced.fill ⟨O, R⟩ o).orders,
            b :: (Reduced.fill ⟨O, R⟩ o).burgers⟩ := by
        intro o hbo
        simp only [Reduced.fill, extractLast] at hbo ⊢
        rcases h' : extractLast o.fills R with _ | ⟨y, R'⟩
        · rw [h'] at hbo
          simp only at hbo ⊢
          by_cases hob : o.fills b = true
          · exfalso
            rw [if_pos hob] at hbo
            simp only at hbo
            have := extractLast_none_imp o.fills R h' b hbo
            rw [hob] at this; exact absurd this (by simp)
          · simp only [hob]; rfl
        · rfl
      rcases hx : X (m + t + 1) with c | d | _
      · rfl
      · rw [hx] at hbin; exact hfill (.ord d) hbin
      · rw [hx] at hbin; exact hfill .flex hbin
  -- the last step
  have hlast := key (i - 1 - m).toNat (by omega)
  rw [show m + ((i - 1 - m).toNat : ℤ) = i - 1 by omega] at hlast
  set R := (window X (m + 1) (i - 1)).burgers
  by_contra hR
  have hwi : window X m i = Reduced.step (window X m (i - 1)) (X i) := by
    have := window_succ_gen X (a := m) (b := i - 1) (by omega)
    rwa [show i - 1 + 1 = i by ring] at this
  rw [hwi, hlast, hF] at hout
  apply hout
  simp only [Reduced.step, Reduced.fill, extractLast]
  rcases h' : extractLast Demand.flex.fills R with _ | ⟨y, R'⟩
  · exact absurd h' (extractLast_flex_ne_none R hR)
  · simp

lemma noBurger_suffix {X : Seq} {a a' c : ℤ} (h : a ≤ a') (hw : (window X a c).burgers = []) :
    (window X a' c).burgers = [] := by
  rcases lt_or_ge c a' with hc | hc
  · rw [window_empty X hc]; rfl
  have hseg : window X a c = reduce (Sheffield.segment X a (a' - 1) ++ Sheffield.segment X a' c) := by
    unfold window
    rw [Sheffield.Proved.segment_append X a (a' - 1) c (by omega) (by omega)]
    rw [show a' - 1 + 1 = a' by ring]
  refine eq_nil_of_counts ?_ ?_
  · have := cB_le_uv (Sheffield.segment X a (a' - 1)) (Sheffield.segment X a' c) .H
    rw [← hseg] at this
    simp only [cB, hw, List.count_nil] at this
    simpa [cB, window] using this
  · have := cB_le_uv (Sheffield.segment X a (a' - 1)) (Sheffield.segment X a' c) .C
    rw [← hseg] at this
    simp only [cB, hw, List.count_nil] at this
    simpa [cB, window] using this

/-- `φ(i) ≤ j` iff `X(j+1, i−1)` has no burgers. -/
theorem match_le_iff {X : Seq} {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex) {j : ℤ}
    (hj : j < i) : m ≤ j ↔ (window X (j + 1) (i - 1)).burgers = [] := by
  constructor
  · intro hmj
    exact noBurger_suffix (by omega) (noBurger_of_match h hF)
  · intro hw
    by_contra hmj
    push Not at hmj
    obtain ⟨hmi, b, hb, -, hmin⟩ := h
    have hbin : b ∈ (window X m (i - 1)).burgers := by
      rcases lt_or_eq_of_le (show m ≤ i - 1 by omega) with hlt | heq
      · exact hmin _ hlt (by omega)
      · have e : window X m m = Reduced.step Reduced.empty (X m) := by
          have := window_succ_gen X (a := m) (b := m - 1) (by omega)
          rw [show m - 1 + 1 = m by ring] at this
          rw [this, window_empty X (show m - 1 < m by omega)]
        rw [← heq, e, hb]; simp [Reduced.step, Reduced.empty]
    have hseg : window X (j + 1) (i - 1) =
        reduce (Sheffield.segment X (j + 1) (m - 1) ++ Sheffield.segment X m (i - 1)) := by
      unfold window
      rw [Sheffield.Proved.segment_append X (j + 1) (m - 1) (i - 1) (by omega) (by omega)]
      rw [show m - 1 + 1 = m by ring]
    have h1 := cB_le_uv (Sheffield.segment X (j + 1) (m - 1)) (Sheffield.segment X m (i - 1)) b
    rw [← hseg] at h1
    have h2 : 0 < cB (window X m (i - 1)) b := List.count_pos_iff.2 hbin
    simp only [cB, hw, List.count_nil] at h1
    simp only [cB] at h2
    unfold window at h2
    omega

/-- A.s. every `F` is matched to an earlier burger. -/
theorem ae_flex_match (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i := by
  filter_upwards [Sheffield.allmatched p] with X hX i hi
  obtain ⟨m, hm, -⟩ := hX i
  refine ⟨m, hm, ?_⟩
  rcases Sheffield.Proved.Var.phi_some hm with h | h
  · have := burger_of_source h
    rw [hi] at this; exact absurd this (by decide)
  · exact h

end PS
end GMS
