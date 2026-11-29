import GMSConeTimes.NBTransfer

/-!
# §5.4: comparing `Zⁿ` with the glued path `Γ`

`path_compare`: on a past `X(1−m, 0)` with no burgers, short windows `|X(1−j,0)| ≤ ζ√n`
(`j ≤ m`) and `‖h/√L − g‖ ≤ d` (`h` its order counts, `L = n − m`), with `s = m/n ∈ [s₀, s₀ + 1/n]`,
`s ≤ 1/2`, the sup distance on `[−1, 0]` between `Zⁿ` and `Γ_{√(1−s₀) g, s₀}(Zᴸ[τ_{−m}X])` is at most
`3ζ + d + (cF + 7)/√n` (given `‖g‖ ≤ 1`). Deterministic; uses that `Zᴸ` is `√L`-Lipschitz in time.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Lipschitz bounds -/

lemma crd_sub (b : Burger) (v w : ℝ × ℝ) : crd b (v - w) = crd b v - crd b w := by
  cases b <;> rfl

lemma sqrt_mul_div_self {x : ℝ} (hx : 0 < x) (c : ℝ) : √x * (c / x) = c / √x := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  rw [eq_div_iff hs.ne']
  calc √x * (c / x) * √x = c * ((√x * √x) / x) := by ring
    _ = c := by rw [Real.mul_self_sqrt hx.le, div_self hx.ne', mul_one]

lemma abs_val_le (b : Burger) (x : Sym) : |(val b x : ℝ)| ≤ 1 := by
  rcases x with b' | b' | _
  · rw [val_burger]; split_ifs <;> simp
  · rw [val_order]; split_ifs <;> simp
  · rw [val_flex]; simp

lemma Dint_step (X : Seq) (j : ℤ) : ‖Dint X (j + 1) - Dint X j‖ ≤ 1 := by
  refine norm_le_of_crd fun b => ?_
  have h := Sheffield.walk_sub_walk (fun k => val b (Y X k)) (j + 1)
  rw [show j + 1 - 1 = j by ring] at h
  have e : crd b (Dint X (j + 1) - Dint X j) = ((dB X b (j + 1) - dB X b j : ℤ) : ℝ) := by
    rw [crd_sub, crd_Dint, crd_Dint]; push_cast; ring
  rw [e]
  have : dB X b (j + 1) - dB X b j = val b (Y X (j + 1)) := h
  rw [this]
  exact abs_val_le b _

lemma linInterp_lip (a : ℤ → ℝ × ℝ) (ha : ∀ j, ‖a (j + 1) - a j‖ ≤ 1) :
    ∀ k : ℕ, ∀ x y : ℝ, y ≤ x → x - y ≤ k → ‖linInterp a x - linInterp a y‖ ≤ x - y
  | 0 => fun x y hxy h => by
    have : x = y := by push_cast at h; linarith
    subst this; simp
  | k + 1 => fun x y hxy h => by
    by_cases h1 : x - y ≤ 1
    · exact Sheffield.Proved.BM.norm_linInterp_sub_le_of_step a ha hxy h1
    · push Not at h1
      have h2 := linInterp_lip a ha k (x - 1) y (by linarith) (by push_cast at h ⊢; linarith)
      have h3 := Sheffield.Proved.BM.norm_linInterp_sub_le_of_step a ha (u := x) (v := x - 1)
        (by linarith) (by linarith)
      calc ‖linInterp a x - linInterp a y‖
          ≤ ‖linInterp a x - linInterp a (x - 1)‖ + ‖linInterp a (x - 1) - linInterp a y‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
        _ ≤ (x - (x - 1)) + (x - 1 - y) := add_le_add h3 h2
        _ = x - y := by ring

lemma linInterp_lip' (a : ℤ → ℝ × ℝ) (ha : ∀ j, ‖a (j + 1) - a j‖ ≤ 1) (x y : ℝ) :
    ‖linInterp a x - linInterp a y‖ ≤ |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact linInterp_lip a ha ⌈x - y⌉₊ x y h (Nat.le_ceil _)
  · rw [abs_of_nonpos (by linarith), norm_sub_rev]
    have := linInterp_lip a ha ⌈y - x⌉₊ y x h (Nat.le_ceil _)
    linarith

lemma Zn_lip {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (u v : Set.Icc (-1 : ℝ) 1) :
    ‖ZnPath L X 1 u - ZnPath L X 1 v‖ ≤ √(L : ℝ) * |(u : ℝ) - v| := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  rw [ZnPath_apply L hL X hX, ZnPath_apply L hL X hX, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hs]
  have h := linInterp_lip' (Dint X) (Dint_step X) (L * u) (L * v)
  rw [← mul_sub, abs_mul, abs_of_pos hL0] at h
  rw [inv_mul_le_iff₀ hs]
  calc ‖linInterp (Dint X) (L * u) - linInterp (Dint X) (L * v)‖ ≤ L * |(u : ℝ) - v| := h
    _ = √(L : ℝ) * (√(L : ℝ) * |(u : ℝ) - v|) := by
      rw [← mul_assoc, Real.mul_self_sqrt hL0.le]

/-- The time `0`. -/
def tZero : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

lemma Zn_zero {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) :
    ZnPath L X 1 tZero = 0 := by
  rw [ZnPath_apply L hL X hX]
  simp only [tZero, mul_zero]
  have : linInterp (Dint X) 0 = Dint X 0 := by simp [linInterp]
  rw [this]
  simp [Dint, dWalk, dStarWalk, walk]

lemma Zn_small {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (u : Set.Icc (-1 : ℝ) 1) : ‖ZnPath L X 1 u‖ ≤ √(L : ℝ) * |(u : ℝ)| := by
  have := Zn_lip hL hX u tZero
  rwa [Zn_zero hL hX, sub_zero, show ((tZero : Set.Icc (-1 : ℝ) 1) : ℝ) = 0 from rfl, sub_zero] at this

lemma sqrt_sub_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |√a - √b| ≤ |a - b| := by
  have hsa : 1 / 2 ≤ √a := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hsb : 1 / 2 ≤ √b := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have e : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < √a + √b)]
  have : 0 ≤ |√a - √b| := abs_nonneg _
  nlinarith

/-! ### The comparison -/

set_option maxHeartbeats 1000000 in
theorem path_compare {n m : ℕ} (hmn : m < n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {s0 ζ d : ℝ}
    (hs0 : 0 < s0) (hs0m : s0 ≤ (m : ℝ) / n) (hsn : (m : ℝ) / n ≤ s0 + 1 / n)
    (hshalf : (m : ℝ) / n ≤ 1 / 2) (hζ : 0 ≤ ζ) (hd : 0 ≤ d)
    (h0 : (window X (1 - m) 0).burgers = [])
    (hwin : ∀ j ∈ Finset.Icc 1 m, ((window X (1 - j) 0).length : ℝ) ≤ ζ * √(n : ℝ))
    {g : ℝ × ℝ} (hg1 : ‖g‖ ≤ 1)
    (hg : ∀ b, |(cO (window X (1 - m) 0) b : ℝ) / √((n - m : ℕ) : ℝ) - crd b g| ≤ d)
    (hgw : ‖g‖ ≤ 2 * ζ + d) :
    dist (negHalf (ZnPath n X 1))
      (negHalf (Gam (√(1 - s0) • g) s0 (ZnPath (n - m) (tr (-(m : ℤ)) X) 1))) ≤
      3 * ζ + d + ((cF (window X (1 - m) 0) : ℝ) + 7) / √(n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ n - m := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set s := (m : ℝ) / n
  set L := n - m
  have hLr : (L : ℝ) = n - m := by simp only [L]; rw [Nat.cast_sub hmn.le]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsL0 : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hLn : (L : ℝ) ≤ n := by rw [hLr]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsLn : √(L : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hLn
  have hs1 : s < 1 := by linarith
  have hs00 : 0 ≤ s := by positivity
  set X' := tr (-(m : ℤ)) X
  have hX' : ∀ k, Y X' k ≠ .flex := noflex_tr hX _
  set Z' := ZnPath L X' 1
  set f := (cF (window X (1 - m) 0) : ℝ)
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  set z0 := √(1 - s0) • g
  have hz0 : ‖z0‖ ≤ 2 * ζ + d := by
    simp only [z0]
    exact (norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0.le) g).trans hgw
  have hsqL : √(1 - s) = √(L : ℝ) / √(n : ℝ) := by
    rw [← Real.sqrt_div' _ hn0.le, hLr]; congr 1; simp only [s]; field_simp
  have hsq : |√(1 - s) - √(1 - s0)| ≤ 1 / n := by
    refine (sqrt_sub_le (by linarith) (by linarith)).trans ?_
    rw [show 1 - s - (1 - s0) = s0 - s by ring, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  -- the main bound, pointwise
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  rw [negHalf_apply, negHalf_apply, Gam_apply, dist_eq_norm]
  set τ := rhoN t
  have hτ0 : (τ : ℝ) ≤ 0 := by simp only [τ]; rw [coe_rhoN]; exact min_le_right _ _
  have hτ1 : (-1 : ℝ) ≤ τ := τ.2.1
  have hsqrtn : (√(n : ℝ))⁻¹ * (√(n : ℝ)) = 1 := inv_mul_cancel₀ hsn0.ne'
  rcases le_or_gt (τ : ℝ) (-s) with hτs | hτs
  · -- before the past piece
    have hsplit := Zn_split hmn hX τ hτs
    have hphi : phiS s0 τ = 1 := phiS_of_le hs0 (by linarith)
    rw [hsplit, hphi, one_smul]
    -- the starting points
    have hD : ‖(√(n : ℝ))⁻¹ • Dint X (-(m : ℤ)) - z0‖ ≤ f / √(n : ℝ) + d + 1 / n := by
      refine norm_le_of_crd fun b => ?_
      rw [crd_sub, crd_smul, crd_Dint]
      obtain ⟨hlo, hhi⟩ := Dm_bounds hX b m h0
      have hgb := hg b
      have hz0b : crd b z0 = √(1 - s0) * crd b g := crd_smul b _ _
      rw [hz0b]
      have hw : (cO (window X (1 - m) 0) b : ℝ) / √(n : ℝ) =
          √(1 - s) * ((cO (window X (1 - m) 0) b : ℝ) / √(L : ℝ)) := by
        rw [hsqL]; field_simp
      have hgb1 : |crd b g| ≤ 1 := (crd_le_norm b g).trans hg1
      have h1 : |(√(n : ℝ))⁻¹ * dB X b (-(m : ℤ)) - (cO (window X (1 - m) 0) b : ℝ) / √(n : ℝ)| ≤
          f / √(n : ℝ) := by
        rw [abs_le]
        constructor
        · rw [div_eq_inv_mul, div_eq_inv_mul]
          have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hsn0.le)
          have : 0 ≤ (√(n : ℝ))⁻¹ * f := by positivity
          linarith
        · rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hsn0.le)
      have h2 : |√(1 - s) * ((cO (window X (1 - m) 0) b : ℝ) / √(L : ℝ)) - √(1 - s0) * crd b g| ≤
          d + 1 / n := by
        have e : √(1 - s) * ((cO (window X (1 - m) 0) b : ℝ) / √(L : ℝ)) - √(1 - s0) * crd b g =
            √(1 - s) * ((cO (window X (1 - m) 0) b : ℝ) / √(L : ℝ) - crd b g) +
              (√(1 - s) - √(1 - s0)) * crd b g := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (sqrt_one_sub_le hs00)).trans hgb
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hgb1).trans hsq
      have := abs_sub_le ((√(n : ℝ))⁻¹ * dB X b (-(m : ℤ)))
        ((cO (window X (1 - m) 0) b : ℝ) / √(n : ℝ)) (√(1 - s0) * crd b g)
      rw [hw] at this h1
      linarith
    -- the paths
    have hρ : |((rhoS s τ : Set.Icc (-1 : ℝ) 1) : ℝ) - (rhoS s0 τ : Set.Icc (-1 : ℝ) 1)| ≤ 4 / n := by
      rw [coe_rhoS hs00 hs1, coe_rhoS hs0.le (by linarith), min_eq_left hτs,
        min_eq_left (by linarith)]
      have h1s : (1 - s) ≠ 0 := by linarith
      have h1s0 : (1 - s0) ≠ 0 := by linarith
      have e : ((τ : ℝ) + s) / (1 - s) - ((τ : ℝ) + s0) / (1 - s0) =
          (s - s0) * (1 + τ) / ((1 - s) * (1 - s0)) := by
        field_simp
        ring
      have h3 : 1 / 4 ≤ (1 - s) * (1 - s0) := by
        have := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - s by linarith) (show (1 : ℝ) / 2 ≤ 1 - s0 by linarith)
          (by norm_num) (by linarith)
        linarith
      have hA : 0 ≤ s - s0 := by linarith
      have hB0 : 0 ≤ 1 + (τ : ℝ) := by linarith
      have hB1 : 1 + (τ : ℝ) ≤ 1 := by linarith
      rw [e, abs_div, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB0,
        abs_of_pos (by linarith : (0 : ℝ) < (1 - s) * (1 - s0)), div_le_iff₀ (by linarith)]
      have h4 : (s - s0) * (1 + τ) ≤ 1 / n :=
        (mul_le_of_le_one_right hA hB1).trans (by linarith)
      have h5 : 4 / (n : ℝ) * (1 / 4) ≤ 4 / n * ((1 - s) * (1 - s0)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have : 4 / (n : ℝ) * (1 / 4) = 1 / n := by ring
      linarith
    have hZ1 : ‖Z' (rhoS s τ)‖ ≤ √(L : ℝ) := by
      have := Zn_small hL1 hX' (rhoS s τ)
      have hab : |((rhoS s τ : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 1 := abs_le.2 ⟨(rhoS s τ).2.1, (rhoS s τ).2.2⟩
      exact this.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hab)
    have hZ2 : ‖Z' (rhoS s τ) - Z' (rhoS s0 τ)‖ ≤ 4 / √(n : ℝ) := by
      refine (Zn_lip hL1 hX' _ _).trans ?_
      calc √(L : ℝ) * |_| ≤ √(n : ℝ) * (4 / n) := mul_le_mul hsLn hρ (abs_nonneg _) hsn0.le
        _ = 4 / √(n : ℝ) := sqrt_mul_div_self hn0 4
    have hP : ‖√(1 - s) • Z' (rhoS s τ) - √(1 - s0) • Z' (rhoS s0 τ)‖ ≤ 6 / √(n : ℝ) := by
      have e : √(1 - s) • Z' (rhoS s τ) - √(1 - s0) • Z' (rhoS s0 τ) =
          (√(1 - s) - √(1 - s0)) • Z' (rhoS s τ) + √(1 - s0) • (Z' (rhoS s τ) - Z' (rhoS s0 τ)) := by
        simp only [sub_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |√(1 - s) - √(1 - s0)| * ‖Z' (rhoS s τ)‖ ≤ 1 / n * √(L : ℝ) :=
        mul_le_mul hsq hZ1 (norm_nonneg _) (by positivity)
      have h2 : 1 / (n : ℝ) * √(L : ℝ) ≤ 2 / √(n : ℝ) := by
        calc 1 / (n : ℝ) * √(L : ℝ) ≤ 1 / (n : ℝ) * √(n : ℝ) :=
              mul_le_mul_of_nonneg_left hsLn (by positivity)
          _ = 1 / √(n : ℝ) := by rw [mul_comm]; exact sqrt_mul_div_self hn0 1
          _ ≤ 2 / √(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsn0.le
      have h3 := norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0.le)
        (Z' (rhoS s τ) - Z' (rhoS s0 τ))
      have h4 : (2 : ℝ) / √(n : ℝ) + 4 / √(n : ℝ) = 6 / √(n : ℝ) := by ring
      linarith [hZ2]
    have e : (√(n : ℝ))⁻¹ • Dint X (-(m : ℤ)) + √(1 - s) • Z' (rhoS s τ) -
        (z0 + √(1 - s0) • Z' (rhoS s0 τ)) =
        ((√(n : ℝ))⁻¹ • Dint X (-(m : ℤ)) - z0) +
          (√(1 - s) • Z' (rhoS s τ) - √(1 - s0) • Z' (rhoS s0 τ)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1n : 1 / (n : ℝ) ≤ 1 / √(n : ℝ) := by
      rw [div_le_div_iff₀ hn0 hsn0, one_mul, one_mul]
      have : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      calc √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := le_mul_of_one_le_right hsn0.le (by
            rw [Real.one_le_sqrt]; exact this)
        _ = n := Real.mul_self_sqrt hn0.le
    have : f / √(n : ℝ) + d + 1 / n + 6 / √(n : ℝ) ≤ 3 * ζ + d + (f + 7) / √(n : ℝ) := by
      rw [add_div]
      have h7 : (1 : ℝ) / √(n : ℝ) + 6 / √(n : ℝ) = 7 / √(n : ℝ) := by ring
      linarith [h1n, hζ]
    linarith
  · -- inside the past piece
    have hpast := past_bound hn1 hX hζ hwin τ hτs.le hτ0
    have hΓ : ‖phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ)‖ ≤ 2 * ζ + d + 2 / √(n : ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_smul_le_of_mem (phiS_mem s0 τ).1 (phiS_mem s0 τ).2 z0).trans hz0
      · refine (norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0.le) _).trans ?_
        refine (Zn_small hL1 hX' _).trans ?_
        rw [coe_rhoS hs0.le (by linarith)]
        rcases le_total (τ : ℝ) (-s0) with h | h
        · rw [min_eq_left h]
          have hab : |((τ : ℝ) + s0) / (1 - s0)| ≤ 2 / n := by
            rw [abs_div, abs_of_pos (by linarith : 0 < 1 - s0), div_le_iff₀ (by linarith)]
            have h1 : |(τ : ℝ) + s0| ≤ 1 / n := by
              rw [abs_le]; constructor <;> linarith
            have h2 : 2 / (n : ℝ) * (1 / 2) ≤ 2 / n * (1 - s0) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have : 2 / (n : ℝ) * (1 / 2) = 1 / n := by ring
            linarith
          calc √(L : ℝ) * |((τ : ℝ) + s0) / (1 - s0)| ≤ √(n : ℝ) * (2 / n) :=
                mul_le_mul hsLn hab (abs_nonneg _) hsn0.le
            _ = 2 / √(n : ℝ) := sqrt_mul_div_self hn0 2
        · rw [min_eq_right h, show -s0 + s0 = 0 by ring, zero_div, abs_zero, mul_zero]
          positivity
    calc ‖ZnPath n X 1 τ - (phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ))‖
        ≤ ‖ZnPath n X 1 τ‖ + ‖phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ)‖ := norm_sub_le _ _
      _ ≤ ζ + (2 * ζ + d + 2 / √(n : ℝ)) := add_le_add hpast hΓ
      _ ≤ 3 * ζ + d + (f + 7) / √(n : ℝ) := by
        rw [add_div]; have : 0 ≤ f / √(n : ℝ) := by positivity
        have : 2 / √(n : ℝ) ≤ 7 / √(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsn0.le
        linarith

end PS
end GMS
