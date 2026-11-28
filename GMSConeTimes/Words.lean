import SheffieldHamburger.All

/-!
# Deterministic facts about reduced words

* `GMS.reverse_length` (Lemma `prop-reverse-length`): `|X(j,n)| ≤ |X(1,n)| + |X(1,j-1)|`.
  In fact this holds for arbitrary finite words: `|𝓡(v)| ≤ |𝓡(uv)| + |𝓡(u)|`.
-/

open Sheffield

namespace GMS

lemma extractLast_length {α : Type*} (P : α → Bool) :
    ∀ (l : List α) {y : α} {l' : List α}, extractLast P l = some (y, l') → l'.length + 1 = l.length
  | [], _, _, h => by simp [extractLast] at h
  | a :: l, y, l', h => by
    unfold extractLast at h
    rcases hl : extractLast P l with _ | ⟨x, m⟩
    · rw [hl] at h
      by_cases hPa : P a = true
      · simp only [hPa, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp
      · simp [hPa] at h
    · rw [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := extractLast_length P l hl
      simp [this]

/-- Invariant for reducing `v` starting from an arbitrary reduced word `r` versus from `∅`:
the burger stack is the stack of `𝓡(v)` with some of `r`'s burgers below it (`k` of them having
been consumed), the order list extends `r`'s, and the orders of `𝓡(v)` are accounted for by new
orders or by consumed burgers of `r`. -/
lemma foldl_step_invariant (r : Reduced) (v : List Sym) :
    ∃ (pre : List Burger) (os : List Demand) (k : ℕ),
      (v.foldl Reduced.step r).burgers = pre ++ (reduce v).burgers ∧
      (v.foldl Reduced.step r).orders = r.orders ++ os ∧
      pre.length + k = r.burgers.length ∧
      (reduce v).orders.length ≤ os.length + k := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨r.burgers, [], 0, by simp [reduce, Reduced.empty], by simp, by simp,
      by simp [reduce, Reduced.empty]⟩
  | append_singleton v x ih =>
    obtain ⟨pre, os, k, hb, ho, hk, hle⟩ := ih
    unfold reduce at hb hle ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set R := v.foldl Reduced.step r
    set S := v.foldl Reduced.step Reduced.empty
    -- the order case, for an arbitrary demand `o`
    have hfill : ∀ o : Demand, ∃ (pre : List Burger) (os : List Demand) (k : ℕ),
        (R.fill o).burgers = pre ++ (S.fill o).burgers ∧ (R.fill o).orders = r.orders ++ os ∧
        pre.length + k = r.burgers.length ∧ (S.fill o).orders.length ≤ os.length + k := by
      intro o
      unfold Reduced.fill
      rw [hb]
      rcases hS : extractLast o.fills S.burgers with _ | ⟨y, S'⟩
      · have hR := Sheffield.Proved.extractLast_append_none o.fills pre S.burgers hS
        rcases hp : extractLast o.fills pre with _ | ⟨y', pre'⟩
        · rw [hp] at hR
          rw [hR]
          refine ⟨pre, os ++ [o], k, rfl, ?_, hk, ?_⟩
          · simp [ho]
          · simp only [List.length_append, List.length_singleton]; omega
        · rw [hp] at hR
          rw [hR]
          have hlen := extractLast_length _ pre hp
          refine ⟨pre', os, k + 1, rfl, ho, by omega, ?_⟩
          simp only [List.length_append, List.length_singleton]; omega
      · rw [Sheffield.Proved.extractLast_append_some o.fills pre S.burgers y S' hS]
        exact ⟨pre, os, k, rfl, ho, hk, hle⟩
    rcases x with b | b | _
    · exact ⟨pre, os, k, by simp [Reduced.step, hb], by simp [Reduced.step, ho], hk,
        by simpa [Reduced.step] using hle⟩
    · simpa [Reduced.step] using hfill (.ord b)
    · simpa [Reduced.step] using hfill .flex

/-- `|𝓡(v)| ≤ |𝓡(uv)| + |𝓡(u)|` for all finite words `u`, `v`. -/
theorem length_reduce_le (u v : List Sym) :
    (reduce v).length ≤ (reduce (u ++ v)).length + (reduce u).length := by
  obtain ⟨pre, os, k, hb, ho, hk, hle⟩ := foldl_step_invariant (reduce u) v
  have huv : reduce (u ++ v) = v.foldl Reduced.step (reduce u) := by
    simp [reduce, List.foldl_append]
  simp only [Reduced.length, huv, hb, ho, List.length_append]
  omega

/-- **Lemma `prop-reverse-length`**: for `n ∈ ℕ` and `j ∈ [2, n]`,
`|X(j, n)| ≤ |X(1, n)| + |X(1, j−1)|`.

FAITHFULNESS NOTE: the paper's proof uses that every symbol a.s. has a match; the statement holds
deterministically, for every bi-infinite word `X` (it is an instance of `length_reduce_le`). -/
theorem reverse_length (X : Seq) (n j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    (window X j n).length ≤ (window X 1 n).length + (window X 1 (j - 1)).length := by
  have hseg : Sheffield.segment X 1 n =
      Sheffield.segment X 1 ((j : ℤ) - 1) ++ Sheffield.segment X j n := by
    have := Sheffield.Proved.segment_append X 1 ((j : ℤ) - 1) n (by omega) (by omega)
    simpa using this
  unfold window
  rw [hseg]
  exact length_reduce_le _ _

end GMS
