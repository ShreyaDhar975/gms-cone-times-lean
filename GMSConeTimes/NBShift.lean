import GMSConeTimes.NBPaths

/-!
# §5.4: splitting `Zⁿ` at time `−m/n`

For `m < n`, `s = m/n`, `L = n − m` and `t ≤ −s`:
`Zⁿ(t) = n^{−1/2} D(−m) + √(1−s) · Zᴸ[τ_{−m} X]((t+s)/(1−s))` (`Zn_split`), where `τ_{−m} X` is the
translated word, so that `Zᴸ[τ_{−m} X]` is built from the future word `X_{≤ −m}`.
The past piece is bounded by the lengths of the windows `X(1−j, 0)` (`past_bound`) and
`D(−m)` is the order count of `X(1−m, 0)` up to `F`'s (`Dm_bounds`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Translation of the walk -/

lemma walk_shift (g : ℤ → ℤ) (c : ℤ) :
    ∀ k : ℤ, walk (fun j => g (j + c)) k = walk g (k + c) - walk g c := by
  intro k
  induction k using Int.induction_on with
  | zero => simp [walk]
  | succ k ih =>
    have h1 := Sheffield.walk_sub_walk (fun j => g (j + c)) (k + 1)
    have h2 := Sheffield.walk_sub_walk g (k + 1 + c)
    simp only [add_sub_cancel_right] at h1
    rw [show k + 1 + c - 1 = k + c by ring] at h2
    rw [show (k : ℤ) + 1 + c = k + 1 + c from rfl]
    linarith
  | pred k ih =>
    have h1 := Sheffield.walk_sub_walk (fun j => g (j + c)) (-(k : ℤ))
    have h2 := Sheffield.walk_sub_walk g (-(k : ℤ) + c)
    rw [show -(k : ℤ) + c - 1 = -(k : ℤ) - 1 + c by ring] at h2
    linarith

lemma Y_tr (c : ℤ) (X : Seq) (k : ℤ) : Y (tr c X) k = Y X (k + c) :=
  Sheffield.Proved.VC.Y_shiftBy c X k

lemma dB_tr (c : ℤ) (X : Seq) (b : Burger) (k : ℤ) :
    dB (tr c X) b k = dB X b (k + c) - dB X b c := by
  unfold dB
  simp only [Y_tr]
  exact walk_shift (fun j => val b (Y X j)) c k

lemma Dint_tr (c : ℤ) (X : Seq) (k : ℤ) : Dint (tr c X) k = Dint X (k + c) - Dint X c := by
  have h1 := dB_tr c X .H k
  have h2 := dB_tr c X .C k
  simp only [dB_H, dB_C] at h1 h2
  simp only [Dint, h1, h2, Prod.mk_sub_mk]
  push_cast; rfl

lemma linInterp_shift (a : ℤ → ℝ × ℝ) (c : ℤ) (x : ℝ) :
    linInterp (fun k => a (k + c) - a c) x = linInterp a (x + c) - a c := by
  unfold linInterp
  rw [Int.floor_add_intCast, Int.fract_add_intCast]
  rw [show ⌊x⌋ + c + 1 = ⌊x⌋ + 1 + c by ring]
  module

lemma noflex_tr {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (c : ℤ) : ∀ k, Y (tr c X) k ≠ .flex :=
  fun k => by rw [Y_tr]; exact hX _

/-! ### The split -/

theorem Zn_split {n m : ℕ} (hmn : m < n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ -((m : ℝ) / n)) :
    ZnPath n X 1 t = (√(n : ℝ))⁻¹ • Dint X (-(m : ℤ)) +
      √(1 - (m : ℝ) / n) • ZnPath (n - m) (tr (-(m : ℤ)) X) 1 (rhoS ((m : ℝ) / n) t) := by
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ n - m := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmr : (m : ℝ) < n := by exact_mod_cast hmn
  set s := (m : ℝ) / n
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [div_lt_one hn0]; exact hmr
  have hLr : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn.le]
  rw [ZnPath_apply n hn1 X hX, ZnPath_apply (n - m) hL1 _ (noflex_tr hX _)]
  have hrho : ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) = ((t : ℝ) + s) / (1 - s) := by
    rw [coe_rhoS hs0 hs1, min_eq_left ht]
  rw [hrho]
  have hLu : ((n - m : ℕ) : ℝ) * (((t : ℝ) + s) / (1 - s)) = n * t + m := by
    rw [hLr]; simp only [s]
    field_simp
    try ring
  rw [hLu]
  have hD : (Dint (tr (-(m : ℤ)) X)) = fun k => Dint X (k + -(m : ℤ)) - Dint X (-(m : ℤ)) := by
    funext k; exact Dint_tr _ X k
  rw [hD, linInterp_shift, show (n : ℝ) * t + m + ((-(m : ℤ) : ℤ) : ℝ) = n * t by push_cast; ring]
  have hsq : √(1 - s) * (√((n - m : ℕ) : ℝ))⁻¹ = (√(n : ℝ))⁻¹ := by
    have h1 : 1 - s = ((n - m : ℕ) : ℝ) / n := by rw [hLr]; simp only [s]; field_simp
    rw [h1, Real.sqrt_div (by positivity)]
    have : 0 < √((n - m : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL1)
    field_simp
  rw [smul_smul, hsq, smul_sub]
  abel

/-! ### Bounds on the past piece -/

lemma dB_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℕ) :
    -(cB (window X (1 - j) 0) b : ℝ) ≤ dB X b (-(j : ℤ)) ∧
      (dB X b (-(j : ℤ)) : ℝ) ≤ cO (window X (1 - j) 0) b + cF (window X (1 - j) 0) := by
  have hfl := flex_not_mem_seg X hX (1 - j) (1 - j + j - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  rw [show (1 - (j : ℤ)) + j - 1 = 0 by ring, show (1 - (j : ℤ)) - 1 = -(j : ℤ) by ring,
    dB_zero] at h2
  have h1 := cO_Y_le_window X (1 - j) 0 b
  have h3 := cB_window_Y X (1 - j) 0 b
  rw [show (1 - (j : ℤ)) + j - 1 = 0 by ring] at hfl
  have h1' : (cO (reduce (segment (Y X) (1 - j) 0)) b : ℤ) ≤
      (cO (window X (1 - j) 0) b : ℤ) + cF (window X (1 - j) 0) := by exact_mod_cast h1
  have h0 : (0 : ℤ) ≤ cO (reduce (segment (Y X) (1 - j) 0)) b := Int.natCast_nonneg _
  rw [← h3] at h2
  constructor
  · have : -(cB (window X (1 - j) 0) b : ℤ) ≤ dB X b (-(j : ℤ)) := by linarith
    exact_mod_cast this
  · have : dB X b (-(j : ℤ)) ≤ (cO (window X (1 - j) 0) b : ℤ) + cF (window X (1 - j) 0) := by
      linarith
    exact_mod_cast this

lemma count_add_count_le {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ l : List α, l.count a + l.count b ≤ l.length
  | [] => by simp
  | x :: l => by
    have ih := count_add_count_le hab l
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    by_cases hxa : x = a
    · subst hxa; simp [hab]; omega
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]; omega
      · simp [hxa, hxb]; omega

lemma cB_add_cO_add_cF_le (r : Reduced) (b : Burger) : cB r b + cO r b + cF r ≤ r.length := by
  have hB : cB r b ≤ r.burgers.length := List.count_le_length
  have hO : cO r b + cF r ≤ r.orders.length :=
    count_add_count_le (a := Demand.ord b) (b := Demand.flex) (by simp) r.orders
  simp only [Reduced.length]; omega

lemma abs_dB_le {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℕ) :
    |(dB X b (-(j : ℤ)) : ℝ)| ≤ (window X (1 - j) 0).length := by
  obtain ⟨h1, h2⟩ := dB_bounds hX b j
  have h3 := cB_add_cO_add_cF_le (window X (1 - j) 0) b
  have h3' : (cB (window X (1 - j) 0) b : ℝ) + cO (window X (1 - j) 0) b +
      cF (window X (1 - j) 0) ≤ (window X (1 - j) 0).length := by exact_mod_cast h3
  have : (0 : ℝ) ≤ cB (window X (1 - j) 0) b := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ cO (window X (1 - j) 0) b := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ cF (window X (1 - j) 0) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- With no burgers in the past, `D_b(−m)` is the number of `b`-orders up to the `F`'s. -/
lemma Dm_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (m : ℕ)
    (h0 : (window X (1 - m) 0).burgers = []) :
    (cO (window X (1 - m) 0) b : ℝ) ≤ dB X b (-(m : ℤ)) ∧
      (dB X b (-(m : ℤ)) : ℝ) ≤ cO (window X (1 - m) 0) b + cF (window X (1 - m) 0) := by
  refine ⟨?_, (dB_bounds hX b m).2⟩
  have := cO_le_of_noBurger hX b (1 - m) m (by rwa [show (1 - (m : ℤ)) + m - 1 = 0 by ring])
  rw [show (1 - (m : ℤ)) + m - 1 = 0 by ring, show (1 - (m : ℤ)) - 1 = -(m : ℤ) by ring,
    dB_zero] at this
  simpa using this

lemma crd_le_norm (b : Burger) (v : ℝ × ℝ) : |crd b v| ≤ ‖v‖ := by
  cases b
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_snd_le v)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_fst_le v)

lemma norm_le_of_crd {v : ℝ × ℝ} {c : ℝ} (h : ∀ b, |crd b v| ≤ c) : ‖v‖ ≤ c := by
  rw [Prod.norm_def]
  exact max_le ((Real.norm_eq_abs _).le.trans (h .H)) ((Real.norm_eq_abs _).le.trans (h .C))

/-- The past piece of `Zⁿ` is small when the windows `X(1−j, 0)`, `j ≤ m`, are short. -/
theorem past_bound {n m : ℕ} (hn1 : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j ∈ Finset.Icc 1 m, ((window X (1 - j) 0).length : ℝ) ≤ c * √(n : ℝ))
    (t : Set.Icc (-1 : ℝ) 1) (ht1 : -((m : ℝ) / n) ≤ t) (ht2 : (t : ℝ) ≤ 0) :
    ‖ZnPath n X 1 t‖ ≤ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hgrid : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → ‖Dint X k‖ ≤ c * √(n : ℝ) := by
    intro k hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨(-k).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : Dint X 0 = 0 := by simp [Dint, dWalk, dStarWalk, walk]
      simp only [Nat.cast_zero, neg_zero, this, norm_zero]; positivity
    · refine norm_le_of_crd fun b => ?_
      rw [crd_Dint]
      exact (abs_dB_le hX b j).trans (h j (Finset.mem_Icc.2 ⟨hj, by omega⟩))
  rw [ZnPath_apply n hn1 X hX, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  rw [inv_mul_le_iff₀ hs]
  have hcs : c * √(n : ℝ) = √(n : ℝ) * c := mul_comm _ _
  have hx1 : -(m : ℝ) ≤ n * t := by
    have := mul_le_mul_of_nonneg_left ht1 hn0.le
    rw [mul_neg, mul_div_cancel₀ _ hn0.ne'] at this; exact this
  have hx2 : (n : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le ht2
  have hf1 : -(m : ℤ) ≤ ⌊(n : ℝ) * t⌋ := by
    rw [Int.le_floor]; push_cast; exact hx1
  have hf2 : ⌊(n : ℝ) * t⌋ ≤ 0 := Int.floor_nonpos hx2
  rcases (Int.fract_nonneg ((n : ℝ) * t)).lt_or_eq with hfp | hf0
  · have hk1 : ⌊(n : ℝ) * t⌋ + 1 ≤ 0 := by
      by_contra hcon; push Not at hcon
      have h0 : ⌊(n : ℝ) * t⌋ = 0 := by omega
      have hfx : Int.fract ((n : ℝ) * t) = n * t := by rw [Int.fract, h0]; simp
      linarith
    have := Sheffield.Proved.BM.norm_linInterp_sub_le (Dint X) ((n : ℝ) * t) 0
      (D := √(n : ℝ) * c)
      (by rw [sub_zero]; exact (hgrid _ hf1 hf2).trans_eq hcs)
      (by rw [sub_zero]; exact (hgrid _ (by omega) hk1).trans_eq hcs)
    simpa using this
  · have hlin : linInterp (Dint X) ((n : ℝ) * t) = Dint X ⌊(n : ℝ) * t⌋ := by
      unfold linInterp; rw [← hf0]; simp
    rw [hlin]
    exact (hgrid _ hf1 hf2).trans_eq hcs

end PS
end GMS
