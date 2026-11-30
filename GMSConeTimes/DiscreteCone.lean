import GMSConeTimes.CLDefs

/-!
# §6.2: deterministic facts linking `Zⁿ`, the walk and `F`-excursions

On the full-measure event that `Y` has no `F`:
* `Zfull_grid`: `Zⁿ_b(k/n) = d_b(k)/√n`; `Zfull_lip`: `‖Zⁿ(t) − Zⁿ(s)‖ ≤ √n |t − s|`.
* `cone_of_match`: during an `F`-excursion `[φ(i), i]` the walk stays above `d(i−1)`
  (the discrete observation after Definition `def-cone-time`).
* `condD n X δ r j`: `Zⁿ(j/n) ≤ Zⁿ(s) + δ` on `[j/n − r, j/n]` (the defining condition of the
  stopping time `ι̃ₙ` in the proof of Lemma `prop-F-conv`).
* `cond_of_Iset`: every `i` in `Iset` satisfies `condD` once `2/√n ≤ δ`  (so `ι̃ₙ ≤ ιₙ`).
* `cB_of_cond`: `condD` at `j` bounds the burgers of `X(j − ⌊rn⌋ + 1, j)` by `δ√n`.
* `match_far`: if after `j` there are more orders of each type than burgers in the `K` symbols up
  to `j`, the next `F` with `φ ≤ j` has `φ ≤ j − K`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {X : Seq}

lemma dB_diff_le (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {a c : ℤ} (hac : a ≤ c + 1) :
    dB X b c - dB X b (a - 1) ≤ (cB (window X a c) b : ℤ) := by
  set m := (c - a + 1).toNat
  have hm : a + m - 1 = c := by simp only [m]; omega
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  rw [hm] at h2
  have h3 := cB_window_Y X a c b
  have h0 : (0 : ℤ) ≤ cO (reduce (segment (Y X) a c)) b := Int.natCast_nonneg _
  rw [h3]
  linarith

lemma Zfull_grid {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (k : ℤ) :
    crd b (Zfull n X ((k : ℝ) / n)) = (dB X b k : ℝ) / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Zfull_apply hn X hX, crd_smul, mul_div_cancel₀ _ hn0.ne', linInterp_int, crd_Dint]
  ring

lemma Zfull_lip {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (t s : ℝ) :
    ‖Zfull n X t - Zfull n X s‖ ≤ √(n : ℝ) * |t - s| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [Zfull_apply hn X hX, Zfull_apply hn X hX, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hs]
  have h := linInterp_lip' (Dint X) (Dint_step X) (n * t) (n * s)
  rw [← mul_sub, abs_mul, abs_of_pos hn0] at h
  calc (√(n : ℝ))⁻¹ * ‖linInterp (Dint X) (n * t) - linInterp (Dint X) (n * s)‖
      ≤ (√(n : ℝ))⁻¹ * (n * |t - s|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = √(n : ℝ) * |t - s| := by
        have hsq2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
        calc (√(n : ℝ))⁻¹ * (n * |t - s|) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ) * |t - s|) := by
              rw [hsq2]
          _ = √(n : ℝ) * |t - s| := by field_simp

lemma crd_lip {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (t s : ℝ) :
    |crd b (Zfull n X t) - crd b (Zfull n X s)| ≤ √(n : ℝ) * |t - s| := by
  have := crd_le_norm b (Zfull n X t - Zfull n X s)
  rw [crd_sub] at this
  exact this.trans (Zfull_lip hn hX t s)

lemma linInterp_crd_ge {a : ℤ → ℝ × ℝ} {b : Burger} {c : ℝ} {k1 k2 : ℤ}
    (h : ∀ k : ℤ, k1 ≤ k → k ≤ k2 → c ≤ crd b (a k)) {x : ℝ} (hx1 : (k1 : ℝ) ≤ x)
    (hx2 : x ≤ k2) : c ≤ crd b (linInterp a x) := by
  have hf1 : k1 ≤ ⌊x⌋ := Int.le_floor.2 hx1
  have hf2 : ⌊x⌋ ≤ k2 := Int.floor_le_iff.2 (by exact_mod_cast (show x < (k2 : ℝ) + 1 by linarith))
  unfold linInterp
  rw [crd_add, crd_smul, crd_smul]
  have hfr0 := Int.fract_nonneg x
  have hfr1 := Int.fract_lt_one x
  rcases eq_or_lt_of_le hfr0 with h0 | hpos
  · rw [← h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact h _ hf1 hf2
  · have hlt : ⌊x⌋ + 1 ≤ k2 := by
      have : (⌊x⌋ : ℝ) < x := by have := Int.self_sub_floor x; linarith [Int.fract_add_floor x]
      have : (⌊x⌋ : ℝ) < k2 := lt_of_lt_of_le this hx2
      exact_mod_cast (show (⌊x⌋ : ℤ) < k2 by exact_mod_cast this)
    have e1 := h _ hf1 hf2
    have e2 := h (⌊x⌋ + 1) (by omega) hlt
    nlinarith

/-- During an `F`-excursion the walk stays above its value just before the `F`. -/
lemma cone_of_match (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ} (hmi : IsMatch X m i)
    (hF : X i = .flex) (b : Burger) {k : ℤ} (hk1 : m ≤ k) (hk2 : k ≤ i - 1) :
    dB X b (i - 1) ≤ dB X b k := by
  have hw := noBurger_suffix (show m + 1 ≤ k + 1 by omega) (noBurger_of_match hmi hF)
  have h := dB_diff_le hX b (a := k + 1) (c := i - 1) (by omega)
  have h0 : cB (window X (k + 1) (i - 1)) b = 0 := by simp [cB, hw]
  rw [show k + 1 - 1 = k by ring, h0] at h
  simpa using h

/-- The defining condition of `ι̃ₙ`. -/
def condD (n : ℕ) (X : Seq) (δ r : ℝ) (j : ℤ) : Prop :=
  ∀ s ∈ Icc ((j : ℝ) / n - r) ((j : ℝ) / n), ∀ b : Burger,
    crd b (Zfull n X ((j : ℝ) / n)) ≤ crd b (Zfull n X s) + δ

/-- Every element of `Iset` satisfies the condition of `ι̃ₙ` (for `2/√n ≤ δ`). -/
lemma cond_of_Iset {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) {δ r : ℝ}
    (hδ : 2 / √(n : ℝ) ≤ δ) {m i : ℤ} (hmi : IsMatch X m i) (hF : X i = .flex)
    (hri : r * n - 1 ≤ ((i - m : ℤ) : ℝ)) : condD n X δ r i := by
  intro s hs b
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hmi' : m ≤ i - 1 := by have := hmi.1; omega
  have hmr : (m : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast hmi'
  set s' := max ((m : ℝ) / n) (min s (((i - 1 : ℤ) : ℝ) / n))
  have hs'1 : (m : ℝ) / n ≤ s' := le_max_left _ _
  have hs'2 : s' ≤ ((i - 1 : ℤ) : ℝ) / n := by
    refine max_le ?_ (min_le_right _ _)
    push_cast; exact div_le_div_of_nonneg_right hmr hn0.le
  -- `|s − s'| ≤ 1/n`
  have hss' : |s - s'| ≤ 1 / n := by
    have hri' : (i : ℝ) - m ≥ r * n - 1 := by push_cast at hri; linarith
    rw [abs_le]
    constructor
    · -- `s' − s ≤ 1/n`
      have : s' ≤ max ((m : ℝ) / n) s := max_le_max le_rfl (min_le_left _ _)
      rcases le_total ((m : ℝ) / n) s with h | h
      · rw [max_eq_right h] at this; linarith [div_pos one_pos hn0]
      · rw [max_eq_left h] at this
        have : (m : ℝ) / n - s ≤ 1 / n := by
          have h1 : (m : ℝ) / n - ((i : ℝ) / n - r) ≤ 1 / n := by
            have e : (m : ℝ) / n - ((i : ℝ) / n - r) = ((m : ℝ) - i + r * n) / n := by
              field_simp; ring
            rw [e]
            exact div_le_div_of_nonneg_right (by linarith) hn0.le
          linarith [hs.1]
        linarith
    · -- `s − s' ≤ 1/n`
      have h1 : min s (((i - 1 : ℤ) : ℝ) / n) ≤ s' := le_max_right _ _
      rcases le_total s (((i - 1 : ℤ) : ℝ) / n) with h | h
      · rw [min_eq_left h] at h1; linarith [div_pos one_pos hn0]
      · rw [min_eq_right h] at h1
        have : s - ((i - 1 : ℤ) : ℝ) / n ≤ 1 / n := by
          have e : (((i - 1 : ℤ) : ℝ)) / n = (i : ℝ) / n - 1 / n := by push_cast; ring
          rw [e]; linarith [hs.2]
        linarith
  -- the walk bound at `s'`
  have hcone : crd b (Zfull n X (((i - 1 : ℤ) : ℝ) / n)) ≤ crd b (Zfull n X s') := by
    rw [Zfull_grid hn hX, Zfull_apply hn X hX, crd_smul]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (linInterp_crd_ge (k1 := m) (k2 := i - 1)
      (fun k hk1 hk2 => by rw [crd_Dint]; exact_mod_cast cone_of_match hX hmi hF b hk1 hk2)
      ?_ ?_) (by positivity)
    · rw [div_le_iff₀ hn0] at hs'1; linarith
    · rw [le_div_iff₀ hn0] at hs'2; linarith
  have hl1 := crd_lip hn hX b ((i : ℝ) / n) (((i - 1 : ℤ) : ℝ) / n)
  have hl2 := crd_lip hn hX b s' s
  have e1 : |(i : ℝ) / n - ((i - 1 : ℤ) : ℝ) / n| = 1 / n := by
    push_cast; rw [← sub_div, show (i : ℝ) - (i - 1) = 1 by ring, abs_of_pos (by positivity)]
  rw [e1] at hl1
  rw [abs_sub_comm] at hss'
  have hl2' : √(n : ℝ) * |s' - s| ≤ √(n : ℝ) * (1 / n) := mul_le_mul_of_nonneg_left hss' hsq.le
  have e2 : √(n : ℝ) * (1 / n) = 1 / √(n : ℝ) := by
    rw [mul_one_div, div_eq_div_iff hn0.ne' hsq.ne', one_mul]
    exact Real.mul_self_sqrt hn0.le
  rw [e2] at hl1 hl2'
  have h2 : 2 / √(n : ℝ) = 1 / √(n : ℝ) + 1 / √(n : ℝ) := by ring
  rw [abs_le] at hl1 hl2
  linarith [hl1.2, hl2.1]

/-- The condition of `ι̃ₙ` at `j` bounds the burgers just before `j`. -/
lemma cB_of_cond {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) {δ r : ℝ} (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) {j : ℤ} (hj : condD n X δ r j) (b : Burger) :
    (cB (window X (j - ⌊r * n⌋₊ + 1) j) b : ℝ) ≤ δ * √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set K := ⌊r * n⌋₊
  have hK : (K : ℝ) ≤ r * n := Nat.floor_le (by positivity)
  have h := cB_le_of_walk (X := X) hX b (j - K + 1) K (δ * √(n : ℝ)) (by positivity)
    (fun k hk => by
      rw [show j - K + 1 + K - 1 = j by ring]
      have hkk := hj (((j - K + 1 + k - 1 : ℤ) : ℝ) / n) ⟨?_, ?_⟩ b
      · rw [Zfull_grid hn hX, Zfull_grid hn hX, div_le_iff₀ hsq] at hkk
        rw [add_mul, div_mul_cancel₀ _ hsq.ne'] at hkk
        push_cast at hkk ⊢
        linarith
      · rw [sub_le_iff_le_add, div_add' _ _ _ hn0.ne', div_le_div_iff_of_pos_right hn0]
        push_cast
        have : (k : ℝ) ≥ 0 := Nat.cast_nonneg k
        linarith
      · rw [div_le_div_iff_of_pos_right hn0]
        push_cast
        have : (k : ℝ) ≤ K := by exact_mod_cast hk
        linarith)
  rwa [show j - K + 1 + K - 1 = j by ring] at h

/-- A burger-light stretch followed by enough orders forces a long `F`-excursion. -/
lemma match_far {m i j : ℤ} {K : ℕ} (hmi : IsMatch X m i) (hF : X i = .flex) (hji : j < i)
    (hw : (window X (j + 1) (i - 1)).burgers = [])
    (hcount : ∀ b, cB (window X (j - K + 1) j) b ≤ cO (window X (j + 1) (i - 1)) b) :
    m ≤ j - K := by
  have hseg : window X (j - K + 1) (i - 1) =
      reduce (Sheffield.segment X (j - K + 1) j ++ Sheffield.segment X (j + 1) (i - 1)) := by
    unfold window
    rw [Sheffield.Proved.segment_append X (j - K + 1) j (i - 1) (by omega) (by omega)]
  have hbf : (window X (j - K + 1) (i - 1)).burgers = [] := by
    rw [hseg]
    exact compA _ _ hw (hcount .H) (hcount .C)
  exact (match_le_iff hmi hF (j := j - K) (by omega)).2 (by rwa [show j - K + 1 = j - K + 1 by ring])

end PS
end GMS
