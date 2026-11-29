import GMSConeTimes.StackImports

/-!
# §4.3: words and walks for the conditioning on an initial segment

For the past word `x = X(−m,−1)` (no burgers, with `h_b` orders of type `b` and `f` flexible
orders) and the future word `w = X(−n,−m−1)`:

* `compA`: if `w` has at most `h_b` burgers of each type `b`, then `X(−n,−1)` has no burgers;
* `noBurger_imp`: if `X(−n,−1)` has no burgers, then `w` has at most `h_b + f` burgers of type `b`;
* `cO_comb`: `X(−n,−1)` has at least `cO(w) + h_b − cB(w)` orders of type `b`.

In walk terms (window `X(1−L, 0)`, read backwards from `0`):
`cB = max_{j ∈ [−L,0]} (−D_b(j))` (`cB_le_neg`, `neg_le_cB`) and
`cO − cB ≥ D_b(−L) − cF` (`cO_sub_cB_ge`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

instance : Countable Reduced := by
  have : Function.Injective (fun r : Reduced => (r.orders, r.burgers)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  exact this.countable

/-! ### Orders surviving a fold -/

lemma foldD (b : Burger) (os : List Demand) : ∀ s : Reduced,
    s.orders.count (.ord b) + os.count (.ord b) ≤
      (os.foldl Reduced.fill s).orders.count (.ord b) + cB s b := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    rcases XA.fill_cases s o with hh | hh
    · obtain ⟨y, hy, hord, hc⟩ := hh
      have := ih (s.fill o)
      rw [hord] at this
      have h := hc b
      by_cases ho : o = .ord b
      · subst ho
        rw [(fills_ord b y).1 hy] at h
        simp only [ite_true] at h ⊢
        omega
      · simp only [ho, ite_false]
        split_ifs at h <;> omega
    · obtain ⟨_, hord, hb⟩ := hh
      have := ih (s.fill o)
      rw [hord, List.count_append] at this
      have hcb : cB (s.fill o) b = cB s b := by simp [cB, hb]
      rw [hcb] at this
      by_cases ho : o = .ord b
      · subst ho; simp at this ⊢; omega
      · simp only [ho, ite_false]
        simp [ho] at this
        omega

/-- Orders of `u v`: at least those of `u`, plus those of `v`, minus the burgers of `u`. -/
lemma cO_comb (u v : List Sym) (b : Burger) :
    cO (reduce u) b + cO (reduce v) b ≤ cO (reduce (u ++ v)) b + cB (reduce u) b := by
  rw [reduce_uv]
  have := foldD b (reduce v).orders (reduce u)
  simp only [cO]
  exact this

/-- If `u v` has no burgers, `u` has at most `cO(v) + cF(v)` burgers of each type. -/
lemma noBurger_imp (u v : List Sym) (h : (reduce (u ++ v)).burgers = []) (b : Burger) :
    cB (reduce u) b ≤ cO (reduce v) b + cF (reduce v) := by
  by_contra hcon
  push Not at hcon
  exact compC u v (Or.inr ⟨b, hcon⟩) h

/-! ### Walk bounds for the window `X(1−L, 0)` -/

lemma win_L (L : ℕ) : (1 - (L : ℤ)) + (L : ℤ) - 1 = 0 := by ring

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

/-- `cO − cB ≥ (total decrease) − cF`. -/
theorem cO_sub_cB_ge' (b : Burger) (a : ℤ) (m : ℕ) :
    ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ) : ℝ) - cF (window X a (a + m - 1)) ≤
      (cO (window X a (a + m - 1)) b : ℝ) - cB (window X a (a + m - 1)) b := by
  have h1 := cO_Y_le_window X a (a + m - 1) b
  have h2 := cB_sub_cO b _ (flex_not_mem_seg X hX a (a + m - 1))
  rw [sum_seg] at h2
  have h3 := cB_window_Y X a (a + m - 1) b
  have : ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ)) - cF (window X a (a + m - 1)) ≤
      (cO (window X a (a + m - 1)) b : ℤ) - cB (window X a (a + m - 1)) b := by
    have : ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) ≤
        ((cO (window X a (a + m - 1)) b + cF (window X a (a + m - 1)) : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [h3]
    push_cast at this
    linarith
  exact_mod_cast this

theorem cO_sub_cB_ge (b : Burger) (L : ℕ) :
    (dB X b (-(L : ℤ)) : ℝ) - cF (window X (1 - L) 0) ≤
      (cO (window X (1 - L) 0) b : ℝ) - cB (window X (1 - L) 0) b := by
  have h := cO_sub_cB_ge' hX b (1 - L) L
  rw [win_L, show (1 - (L : ℤ)) - 1 = -(L : ℤ) by ring, dB_zero] at h
  simpa using h

/-- If `−D_b(j) ≤ c` for `j ∈ [−L, 0]`, the window `X(1−L,0)` has at most `c` burgers of type
`b`. -/
theorem cB_le_neg (b : Burger) (L : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j : ℤ, -(L : ℤ) ≤ j → j ≤ 0 → -(dB X b j : ℝ) ≤ c) :
    (cB (window X (1 - L) 0) b : ℝ) ≤ c := by
  have := cB_le_of_walk hX b (1 - L) L c hc (fun k hk => by
    rw [win_L, dB_zero]
    have := h (1 - L + k - 1) (by omega) (by omega)
    push_cast at this ⊢
    linarith)
  rwa [win_L] at this

/-- `−D_b(j) ≤ cB(X(1−L,0))` for `j ∈ [−L, 0]`. -/
theorem neg_le_cB (b : Burger) (L : ℕ) (j : ℤ) (hj1 : -(L : ℤ) ≤ j) (hj2 : j ≤ 0) :
    -(dB X b j : ℝ) ≤ cB (window X (1 - L) 0) b := by
  have h1 := cB_ge hX b (j + 1) (-j).toNat
  rw [show j + 1 + ((-j).toNat : ℤ) - 1 = 0 by omega, show j + 1 - 1 = j by ring, dB_zero] at h1
  have h2 := cB_le_uv (segment X (1 - L) j) (segment X (j + 1) 0) b
  rw [← Sheffield.Proved.segment_append X (1 - L) j 0 (by omega) hj2] at h2
  have h2' : (cB (window X (j + 1) 0) b : ℝ) ≤ cB (window X (1 - L) 0) b := by exact_mod_cast h2
  have : ((0 - dB X b j : ℤ) : ℝ) = -(dB X b j : ℝ) := by push_cast; ring
  rw [this] at h1
  exact h1.trans h2'

end PS
end GMS
