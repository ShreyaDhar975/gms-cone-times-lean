import GMSConeTimes.MapLink4Core2
import GMSConeTimes.MapLinkInf3

/-!
# Infinite volume and genuine cycles, part 1: closing a window

For an arbitrary window `[a₀, b₀]` of a word `X`, with reduced word `X(a₀, b₀) = o₁ ⋯ oₚ b₁ ⋯ b_q`
(unmatched orders, then unmatched burgers), the *closure word*
`w = B(oₚ) ⋯ B(o₁) · X(a₀) ⋯ X(b₀) · ō(b_q) ⋯ ō(b₁)` (prepend burgers filling the unmatched orders,
append orders eating the unmatched burgers) reduces to `∅` (`gmse_clW_reduce`). Placing `w` at
positions `[a', b']` (`a' = a₀ − p`, `b' = b₀ + q`) gives a word `Y = gmse_clY X a₀ b₀` which
agrees with `X` on `[a₀, b₀]` and whose window `[a', b']` is closed, hence (Sheffield's
`encodes_surjective`) encodes a finite planar map: `gmse_closure` produces `WinEnc Y a' b' M r T Tt`.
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

/-- The burger type filling a demand (junk `H` for `F`). -/
def gmse_dty : Demand → Burger
  | .ord b => b
  | .flex => .H

lemma gmse_dty_fills (o : Demand) : o.fills (gmse_dty o) = true := by
  cases o <;> simp [gmse_dty, Demand.fills]

lemma gmse_toG_pre (os : List Demand) :
    toG ((os.reverse.map fun o => Sym.burger (gmse_dty o)) ++ os.map Demand.toSym) = 1 := by
  induction os with
  | nil => simp [toG_nil]
  | cons o os ih =>
    have key : gs (Sym.burger (gmse_dty o)) * gs o.toSym = 1 := gs_cancel _ _ (gmse_dty_fills o)
    rw [toG_eq_prod] at ih ⊢
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    calc _ = (List.map gs (List.map (fun o => Sym.burger (gmse_dty o)) os.reverse)).prod *
          (gs (Sym.burger (gmse_dty o)) * gs o.toSym) *
          (List.map gs (List.map Demand.toSym os)).prod := by simp only [mul_assoc]
      _ = 1 := by rw [key, mul_one, ih]

lemma gmse_toG_post (bs : List Burger) :
    toG (bs.map Sym.burger ++ bs.reverse.map Sym.order) = 1 := by
  induction bs with
  | nil => simp [toG_nil]
  | cons c bs ih =>
    have key : gs (Sym.burger c) * gs (Demand.ord c).toSym = 1 :=
      gs_cancel _ _ (by simp [Demand.fills])
    have e : (Demand.ord c).toSym = Sym.order c := rfl
    rw [e] at key
    rw [toG_eq_prod] at ih ⊢
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    calc _ = gs (Sym.burger c) * ((List.map gs (List.map Sym.burger bs)).prod *
          (List.map gs (List.map Sym.order bs.reverse)).prod) * gs (Sym.order c) := by
            simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, key]

/-- Burgers prepended to close the window. -/
def gmse_pre (X : Seq) (a0 b0 : ℤ) : List Sym :=
  (reduce (segment X a0 b0)).orders.reverse.map fun o => Sym.burger (gmse_dty o)

/-- Orders appended to close the window. -/
def gmse_post (X : Seq) (a0 b0 : ℤ) : List Sym :=
  (reduce (segment X a0 b0)).burgers.reverse.map Sym.order

/-- The closure word. -/
def gmse_clW (X : Seq) (a0 b0 : ℤ) : List Sym :=
  gmse_pre X a0 b0 ++ segment X a0 b0 ++ gmse_post X a0 b0

def gmse_clA (X : Seq) (a0 b0 : ℤ) : ℤ := a0 - (gmse_pre X a0 b0).length
def gmse_clB (X : Seq) (a0 b0 : ℤ) : ℤ := b0 + (gmse_post X a0 b0).length

/-- The closed word: the closure word placed at `[a', b']` (junk outside). -/
def gmse_clY (X : Seq) (a0 b0 : ℤ) : Seq :=
  fun n => (gmse_clW X a0 b0).getD (n - gmse_clA X a0 b0).toNat .flex

lemma gmse_clW_reduce (X : Seq) (a0 b0 : ℤ) : reduce (gmse_clW X a0 b0) = Reduced.empty := by
  apply toG_toWord_inj
  rw [toG_reduce]
  have e0 : Reduced.empty.toWord = [] := by simp [Reduced.empty, Reduced.toWord]
  rw [e0, toG_nil]
  unfold gmse_clW
  rw [toG_append, toG_append, ← toG_reduce (segment X a0 b0)]
  unfold Reduced.toWord
  rw [toG_append]
  have h1 := gmse_toG_pre (reduce (segment X a0 b0)).orders
  have h2 := gmse_toG_post (reduce (segment X a0 b0)).burgers
  rw [toG_append] at h1 h2
  unfold gmse_pre gmse_post
  rw [← mul_assoc, mul_assoc _ (toG (List.map Sym.burger _)), h2, mul_one, h1]

lemma gmse_segment_getElem (X : Seq) (a b : ℤ) {x : ℕ} (hx : x < (b - a + 1).toNat) :
    (segment X a b)[x]? = some (X (a + x)) := by
  rw [Sheffield.Proved.segment_eq_range, List.getElem?_map, List.getElem?_range hx]
  rfl

lemma gmse_clW_length (X : Seq) {a0 b0 : ℤ} (h : a0 ≤ b0) :
    ((gmse_clW X a0 b0).length : ℤ) = gmse_clB X a0 b0 - gmse_clA X a0 b0 + 1 := by
  unfold gmse_clW gmse_clA gmse_clB
  simp only [List.length_append, segment_length]
  push_cast
  omega

lemma gmse_clY_segment (X : Seq) {a0 b0 : ℤ} (h : a0 ≤ b0) :
    segment (gmse_clY X a0 b0) (gmse_clA X a0 b0) (gmse_clB X a0 b0) = gmse_clW X a0 b0 := by
  have hl := gmse_clW_length X h
  apply List.ext_getElem?
  intro i
  rw [Sheffield.Proved.segment_eq_range, List.getElem?_map]
  unfold gmse_clY
  by_cases hi : i < (gmse_clB X a0 b0 - gmse_clA X a0 b0 + 1).toNat
  · rw [List.getElem?_range hi]
    simp only [Option.map_some]
    rw [show (gmse_clA X a0 b0 + (i : ℤ) - gmse_clA X a0 b0).toNat = i by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    rfl

lemma gmse_clY_eq (X : Seq) {a0 b0 : ℤ} (h : a0 ≤ b0) {n : ℤ} (h1 : a0 ≤ n) (h2 : n ≤ b0) :
    gmse_clY X a0 b0 n = X n := by
  unfold gmse_clY gmse_clW gmse_clA
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by rw [segment_length]; omega)]
  rw [show (n - (a0 - ((gmse_pre X a0 b0).length : ℤ))).toNat - (gmse_pre X a0 b0).length =
    (n - a0).toNat by omega]
  rw [gmse_segment_getElem X a0 b0 (by omega)]
  simp only [Option.getD_some]
  congr 1; omega

lemma gmse_even_len (w : List Sym) : ∃ k : ℕ, (w.length : ℤ) + cntW w = 2 * k := by
  induction w with
  | nil => exact ⟨0, by simp [cntW]⟩
  | cons s w ih =>
    obtain ⟨k, hk⟩ := ih
    have e : cntW (s :: w) = s.cnt + cntW w := by simp [cntW]
    rw [e]
    cases s with
    | burger b => exact ⟨k + 1, by simp [Sym.cnt]; omega⟩
    | order b => exact ⟨k, by simp [Sym.cnt]; omega⟩
    | flex => exact ⟨k, by simp [Sym.cnt]; omega⟩

/-- **Closure.** Every window `[a₀, b₀]` of `X` sits inside a closed window `[a', b']` of a word `Y`
that agrees with `X` on `[a₀, b₀]`; the closed window encodes a finite planar map. -/
theorem gmse_closure (X : Seq) {a0 b0 : ℤ} (h : a0 ≤ b0) :
    ∃ (n : ℕ) (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T Tt : Finset (Fin (2 * n))),
      WinEnc (gmse_clY X a0 b0) (gmse_clA X a0 b0) (gmse_clB X a0 b0) M r T Tt ∧
      M.EdgeClosed T ∧ gmse_clA X a0 b0 ≤ a0 ∧ b0 ≤ gmse_clB X a0 b0 ∧
      ∀ m, a0 ≤ m → m ≤ b0 → gmse_clY X a0 b0 m = X m := by
  have hred := gmse_clW_reduce X a0 b0
  obtain ⟨k, hk⟩ := gmse_even_len (gmse_clW X a0 b0)
  have hc : cntW (gmse_clW X a0 b0) = 0 := by
    rw [← cntW_reduce, hred]; simp [Reduced.empty, Reduced.toWord, cntW]
  have hl := gmse_clW_length X h
  have hA : gmse_clA X a0 b0 ≤ a0 := by unfold gmse_clA; omega
  have hB : b0 ≤ gmse_clB X a0 b0 := by unfold gmse_clB; omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨M, r, T, hM, hT, Tt, hE⟩ :=
    encodes_surjective k hk1 (gmse_clW X a0 b0) (by omega) hred
  refine ⟨k, M, r, T, Tt, ⟨hM, ?_⟩, hT, hA, hB, fun m h1 h2 => gmse_clY_eq X h h1 h2⟩
  rw [gmse_clY_segment X h]; exact hE

end MapLink
end GMS
