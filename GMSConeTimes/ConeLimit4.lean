import GMSConeTimes.ConeLimit13

/-!
# §6.2: the discrete observation after Definition `def-cone-time`

For `X_i = F` matched to the burger `b` at `m = φ(i)`:
* `window_match_struct`: `X(m, i−1) = ⟨O, [b]⟩` where `O` contains neither `F` nor `b`-orders;
* `walk_match_eq`: `d_b(i−1) = d_b(m) = d_b(m−1) + 1` (the coordinate of type `b` returns to its
  value at `m` and was one lower just before `m`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

theorem window_match_struct {X : Seq} {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex)
    {b : Burger} (hb : X m = .burger b) :
    (window X m (i - 1)).burgers = [b] ∧ (window X m (i - 1)).orders.count .flex = 0 ∧
      ∀ d ∈ (window X m (i - 1)).orders, d.fills b = false := by
  obtain ⟨hmi, b', hb', hout, hmin⟩ := h
  have hbb : b' = b := by rw [hb] at hb'; cases hb'; rfl
  subst hbb
  -- the invariant along `X(m, m+t)` for `m + t < i`
  have key : ∀ t : ℕ, m + t < i → window X m (m + t) =
      ⟨(window X (m + 1) (m + t)).orders, b' :: (window X (m + 1) (m + t)).burgers⟩ ∧
      (window X (m + 1) (m + t)).orders.count .flex = 0 ∧
      ∀ d ∈ (window X (m + 1) (m + t)).orders, d.fills b' = false := by
    intro t
    induction t with
    | zero =>
      intro _
      have e1 : window X m (m + ((0 : ℕ) : ℤ)) = Reduced.step Reduced.empty (X m) := by
        rw [show m + ((0 : ℕ) : ℤ) = (m - 1) + 1 by push_cast; ring,
          window_succ_gen X (by omega), window_empty X (by omega)]
        congr 1; ring_nf
      rw [e1, window_empty X (by push_cast; omega), hb]
      exact ⟨rfl, rfl, fun d hd => by simp [Reduced.empty] at hd⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2, ih3⟩ := ih (by push_cast at ht ⊢; omega)
      have e1 : window X m (m + ((t + 1 : ℕ) : ℤ)) =
          Reduced.step (window X m (m + t)) (X (m + t + 1)) := by
        rw [show m + ((t + 1 : ℕ) : ℤ) = m + t + 1 by push_cast; ring]
        exact window_succ_gen X (by omega)
      have e2 : window X (m + 1) (m + ((t + 1 : ℕ) : ℤ)) =
          Reduced.step (window X (m + 1) (m + t)) (X (m + t + 1)) := by
        rw [show m + ((t + 1 : ℕ) : ℤ) = m + t + 1 by push_cast; ring]
        exact window_succ_gen X (by omega)
      have hbin : b' ∈ (window X m (m + ((t + 1 : ℕ) : ℤ))).burgers :=
        hmin _ (by push_cast; omega) (by push_cast at ht ⊢; omega)
      rw [e1, ih1] at hbin ⊢
      rw [e2]
      set O := (window X (m + 1) (m + t)).orders
      set R := (window X (m + 1) (m + t)).burgers
      have hB : window X (m + 1) (m + t) = ⟨O, R⟩ := rfl
      rw [hB]
      have hfill : ∀ o : Demand, b' ∈ (Reduced.fill ⟨O, b' :: R⟩ o).burgers →
          Reduced.fill ⟨O, b' :: R⟩ o = ⟨(Reduced.fill ⟨O, R⟩ o).orders,
            b' :: (Reduced.fill ⟨O, R⟩ o).burgers⟩ ∧
          (Reduced.fill ⟨O, R⟩ o).orders.count .flex = 0 ∧
          ∀ d ∈ (Reduced.fill ⟨O, R⟩ o).orders, d.fills b' = false := by
        intro o hbo
        simp only [Reduced.fill, extractLast] at hbo ⊢
        rcases h' : extractLast o.fills R with _ | ⟨y, R'⟩
        · rw [h'] at hbo
          simp only at hbo ⊢
          by_cases hob : o.fills b' = true
          · exfalso
            rw [if_pos hob] at hbo
            simp only at hbo
            have := extractLast_none_imp o.fills R h' b' hbo
            rw [hob] at this; exact absurd this (by simp)
          · simp only [hob]
            refine ⟨rfl, ?_, ?_⟩
            · have hof : o ≠ .flex := by rintro rfl; exact hob rfl
              simp [List.count_append, ih2, hof]
            · intro d hd
              rcases List.mem_append.1 hd with hd | hd
              · exact ih3 d hd
              · simp only [List.mem_singleton] at hd; subst hd; simpa using hob
        · exact ⟨rfl, ih2, ih3⟩
      rcases hx : X (m + t + 1) with c | d | _
      · exact ⟨rfl, ih2, ih3⟩
      · rw [hx] at hbin; exact hfill (.ord d) hbin
      · rw [hx] at hbin; exact hfill .flex hbin
  have hlast := key (i - 1 - m).toNat (by omega)
  rw [show m + ((i - 1 - m).toNat : ℤ) = i - 1 by omega] at hlast
  obtain ⟨h1, h2, h3⟩ := hlast
  have hR : (window X (m + 1) (i - 1)).burgers = [] := noBurger_of_match ⟨hmi, b', hb', hout, hmin⟩ hF
  rw [h1]
  exact ⟨by simp [hR], h2, h3⟩

/-- `d_b(i−1) = d_b(φ(i))` for the type `b` of the matched burger. -/
theorem walk_match_eq {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ} (h : IsMatch X m i)
    (hF : X i = .flex) {b : Burger} (hb : X m = .burger b) :
    dB X b (i - 1) = dB X b m ∧ dB X b (m - 1) + 1 = dB X b m := by
  obtain ⟨hw1, hw2, hw3⟩ := window_match_struct h hF hb
  have hmi := h.1
  -- `d_b(i−1) − d_b(m−1) = 1`
  set L := (i - 1 - m + 1).toNat
  have hL : m + L - 1 = i - 1 := by simp only [L]; omega
  have hfl := flex_not_mem_seg X hX m (m + L - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  rw [hL] at h2
  have hB := cB_window_Y X m (i - 1) b
  have hcB : cB (window X m (i - 1)) b = 1 := by simp [cB, hw1]
  have hO := cO_Y_le_window X m (i - 1) b
  have hcO : cO (window X m (i - 1)) b = 0 := by
    simp only [cO]
    refine List.count_eq_zero.2 fun hd => ?_
    have := hw3 (.ord b) hd
    simp [Demand.fills] at this
  have hcF : cF (window X m (i - 1)) = 0 := hw2
  rw [hcO, hcF] at hO
  have hcOY : cO (reduce (segment (Y X) m (i - 1))) b = 0 := by omega
  rw [← hB, hcB, hcOY] at h2
  -- the step at `m`
  have hstep := Sheffield.walk_sub_walk (fun k => val b (Y X k)) m
  have hYm : Y X m = .burger b := by
    simp only [Y, hb]
  have hval : val b (Y X m) = 1 := by rw [hYm, val_burger]; simp
  have e : dB X b m - dB X b (m - 1) = 1 := by
    have := hstep
    simp only [hval] at this
    exact this
  constructor
  · push_cast at h2; omega
  · omega

end PS
end GMS
