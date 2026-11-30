import GMSConeTimes.AppRevCond
import GMSConeTimes.NBCompare

/-!
# Appendix A: splitting `Zⁿ` at time `m/n` and comparing with the glued path

Forward analogues of `Zn_split`, `past_bound`, `Dm_bounds` and `path_compare`, stated for the
reflected path `refl Zⁿ` (so that times `t ∈ [0,1]` of `Zⁿ` become times `−t ∈ [−1,0]`):
for `τ ≤ −s`, `s = m/n`, `refl Zⁿ(τ) = n^{−1/2} D(m) + √(1−s) · refl Zᴸ[τ_m X](ρ_s τ)` with
`L = n − m` (`Zn_splitO`); on `X(1,m)` with no orders, `D_b(m)` is exactly the number of
`b`-burgers of `X(1,m)` (`Dm_boundsO`); and `path_compareO` bounds the distance between
`refl Zⁿ` and `Γ_{√(1−s₀) g, s₀}(refl Zᴸ[τ_m X])` on `[−1,0]` by `3ζ + d + 7/√n`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### Walk bounds on forward windows -/

lemma dB_seg_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (a : ℤ) (k : ℕ) :
    (cB (window X a (a + k - 1)) b : ℝ) - cO (window X a (a + k - 1)) b -
        cF (window X a (a + k - 1)) ≤ dB X b (a + k - 1) - dB X b (a - 1) ∧
      (dB X b (a + k - 1) - dB X b (a - 1) : ℝ) ≤
        (cB (window X a (a + k - 1)) b : ℝ) - cO (window X a (a + k - 1)) b := by
  have h1 := cO_window_le_Y X a (a + k - 1) b
  have h1' := cO_Y_le_window X a (a + k - 1) b
  have h2 := cB_window_Y X a (a + k - 1) b
  have hfl := flex_not_mem_seg X hX a (a + k - 1)
  have h3 := cB_sub_cO b _ hfl
  have h4 := sum_seg X b a k
  rw [h4] at h3
  have e1 : (cO (window X a (a + k - 1)) b : ℤ) ≤ cO (reduce (segment (Y X) a (a + k - 1))) b := by
    exact_mod_cast h1
  have e2 : (cO (reduce (segment (Y X) a (a + k - 1))) b : ℤ) ≤
      cO (window X a (a + k - 1)) b + cF (window X a (a + k - 1)) := by exact_mod_cast h1'
  rw [← h2] at h3
  constructor
  · have : (cB (window X a (a + k - 1)) b : ℤ) - cO (window X a (a + k - 1)) b -
        cF (window X a (a + k - 1)) ≤ dB X b (a + k - 1) - dB X b (a - 1) := by linarith
    exact_mod_cast this
  · have : dB X b (a + k - 1) - dB X b (a - 1) ≤
        (cB (window X a (a + k - 1)) b : ℤ) - cO (window X a (a + k - 1)) b := by linarith
    exact_mod_cast this

lemma dB_win_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℕ) :
    (cB (window X 1 (j : ℤ)) b : ℝ) - cO (window X 1 (j : ℤ)) b - cF (window X 1 (j : ℤ)) ≤
        dB X b (j : ℤ) ∧
      (dB X b (j : ℤ) : ℝ) ≤ (cB (window X 1 (j : ℤ)) b : ℝ) - cO (window X 1 (j : ℤ)) b := by
  have h := dB_seg_bounds hX b 1 j
  rw [show (1 : ℤ) + j - 1 = j by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero] at h
  simpa using h

lemma abs_dB_leO {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℕ) :
    |(dB X b (j : ℤ) : ℝ)| ≤ (window X 1 (j : ℤ)).length := by
  obtain ⟨h1, h2⟩ := dB_win_bounds hX b j
  have h3 := cB_add_cO_add_cF_le (window X 1 (j : ℤ)) b
  have h3' : (cB (window X 1 (j : ℤ)) b : ℝ) + cO (window X 1 (j : ℤ)) b +
      cF (window X 1 (j : ℤ)) ≤ (window X 1 (j : ℤ)).length := by exact_mod_cast h3
  have : (0 : ℝ) ≤ cB (window X 1 (j : ℤ)) b := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ cO (window X 1 (j : ℤ)) b := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ cF (window X 1 (j : ℤ)) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

lemma cO_cF_of_noOrd {r : Reduced} (h : r.orders = []) (b : Burger) : cO r b = 0 ∧ cF r = 0 := by
  simp [cO, cF, h]

/-- With no orders in `X(1,m)`, `D_b(m)` is the number of `b`-burgers of `X(1,m)`. -/
lemma Dm_boundsO {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (m : ℕ)
    (h0 : (window X 1 (m : ℤ)).orders = []) :
    (dB X b (m : ℤ) : ℝ) = cB (window X 1 (m : ℤ)) b := by
  obtain ⟨h1, h2⟩ := dB_win_bounds hX b m
  obtain ⟨hO, hF⟩ := cO_cF_of_noOrd h0 b
  simp only [hO, hF, Nat.cast_zero, sub_zero] at h1 h2
  linarith

/-! ### Reflected Lipschitz bounds -/

lemma Zn_lipR {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (u v : Set.Icc (-1 : ℝ) 1) :
    ‖refl (ZnPath L X 1) u - refl (ZnPath L X 1) v‖ ≤ √(L : ℝ) * |(u : ℝ) - v| := by
  rw [refl_apply, refl_apply]
  refine (Zn_lip hL hX _ _).trans (le_of_eq ?_)
  congr 1
  show |-(u : ℝ) - -(v : ℝ)| = |(u : ℝ) - v|
  rw [show -(u : ℝ) - -(v : ℝ) = -((u : ℝ) - v) by ring, abs_neg]

lemma Zn_smallR {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (u : Set.Icc (-1 : ℝ) 1) : ‖refl (ZnPath L X 1) u‖ ≤ √(L : ℝ) * |(u : ℝ)| := by
  rw [refl_apply]
  refine (Zn_small hL hX _).trans (le_of_eq ?_)
  congr 1
  show |-(u : ℝ)| = |(u : ℝ)|
  rw [abs_neg]

/-! ### The split -/

theorem Zn_splitO {n m : ℕ} (hmn : m < n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ -((m : ℝ) / n)) :
    refl (ZnPath n X 1) t = (√(n : ℝ))⁻¹ • Dint X (m : ℤ) +
      √(1 - (m : ℝ) / n) • refl (ZnPath (n - m) (tr (m : ℤ) X) 1) (rhoS ((m : ℝ) / n) t) := by
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ n - m := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmr : (m : ℝ) < n := by exact_mod_cast hmn
  set s := (m : ℝ) / n
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [div_lt_one hn0]; exact hmr
  have hLr : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn.le]
  rw [refl_apply, refl_apply, ZnPath_apply n hn1 X hX, ZnPath_apply (n - m) hL1 _ (noflex_tr hX _)]
  have hrho : ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) = ((t : ℝ) + s) / (1 - s) := by
    rw [coe_rhoS hs0 hs1, min_eq_left ht]
  show (√(n : ℝ))⁻¹ • linInterp (Dint X) (n * -(t : ℝ)) = _ + √(1 - s) • ((√((n - m : ℕ) : ℝ))⁻¹ •
    linInterp (Dint (tr (m : ℤ) X)) (((n - m : ℕ) : ℝ) * -((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ)))
  rw [hrho]
  have hLu : ((n - m : ℕ) : ℝ) * -(((t : ℝ) + s) / (1 - s)) = n * -(t : ℝ) - m := by
    rw [hLr]; simp only [s]
    field_simp
    ring
  rw [hLu]
  have hD : (Dint (tr (m : ℤ) X)) = fun k => Dint X (k + (m : ℤ)) - Dint X (m : ℤ) := by
    funext k; exact Dint_tr _ X k
  rw [hD, linInterp_shift, show (n : ℝ) * -(t : ℝ) - m + (((m : ℤ) : ℤ) : ℝ) = n * -(t : ℝ) by
    push_cast; ring]
  have hsq : √(1 - s) * (√((n - m : ℕ) : ℝ))⁻¹ = (√(n : ℝ))⁻¹ := by
    have h1 : 1 - s = ((n - m : ℕ) : ℝ) / n := by rw [hLr]; simp only [s]; field_simp
    rw [h1, Real.sqrt_div (by positivity)]
    have : 0 < √((n - m : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL1)
    field_simp
  rw [smul_smul, hsq, smul_sub]
  abel

/-- The near piece of `refl Zⁿ` is small when the windows `X(1, j)`, `j ≤ m`, are short. -/
theorem past_boundO {n m : ℕ} (hn1 : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j ∈ Finset.Icc 1 m, ((window X 1 (j : ℤ)).length : ℝ) ≤ c * √(n : ℝ))
    (t : Set.Icc (-1 : ℝ) 1) (ht1 : -((m : ℝ) / n) ≤ t) (ht2 : (t : ℝ) ≤ 0) :
    ‖refl (ZnPath n X 1) t‖ ≤ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hgrid : ∀ k : ℤ, 0 ≤ k → k ≤ m → ‖Dint X k‖ ≤ c * √(n : ℝ) := by
    intro k hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : Dint X 0 = 0 := by simp [Dint, dWalk, dStarWalk, walk]
      simp only [Nat.cast_zero, this, norm_zero]; positivity
    · refine norm_le_of_crd fun b => ?_
      rw [crd_Dint]
      exact (abs_dB_leO hX b j).trans (h j (Finset.mem_Icc.2 ⟨hj, by omega⟩))
  rw [refl_apply, ZnPath_apply n hn1 X hX, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  rw [inv_mul_le_iff₀ hs]
  show ‖linInterp (Dint X) (n * -(t : ℝ))‖ ≤ √(n : ℝ) * c
  have hcs : c * √(n : ℝ) = √(n : ℝ) * c := mul_comm _ _
  have hx1 : (n : ℝ) * -(t : ℝ) ≤ m := by
    have := mul_le_mul_of_nonneg_left ht1 hn0.le
    rw [mul_neg, mul_div_cancel₀ _ hn0.ne'] at this; linarith
  have hx2 : 0 ≤ (n : ℝ) * -(t : ℝ) := mul_nonneg hn0.le (by linarith)
  have hf1 : 0 ≤ ⌊(n : ℝ) * -(t : ℝ)⌋ := Int.floor_nonneg.2 hx2
  have hf2 : ⌊(n : ℝ) * -(t : ℝ)⌋ ≤ m := by
    have := Int.floor_le ((n : ℝ) * -(t : ℝ))
    have : (⌊(n : ℝ) * -(t : ℝ)⌋ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  rcases (Int.fract_nonneg ((n : ℝ) * -(t : ℝ))).lt_or_eq with hfp | hf0
  · have hk1 : ⌊(n : ℝ) * -(t : ℝ)⌋ + 1 ≤ m := by
      by_contra hcon; push Not at hcon
      have h0 : ⌊(n : ℝ) * -(t : ℝ)⌋ = m := by omega
      have hfx : Int.fract ((n : ℝ) * -(t : ℝ)) = n * -(t : ℝ) - m := by
        rw [Int.fract, h0]; simp
      linarith
    have := Sheffield.Proved.BM.norm_linInterp_sub_le (Dint X) ((n : ℝ) * -(t : ℝ)) 0
      (D := √(n : ℝ) * c)
      (by rw [sub_zero]; exact (hgrid _ hf1 hf2).trans_eq hcs)
      (by rw [sub_zero]; exact (hgrid _ (by omega) hk1).trans_eq hcs)
    simpa using this
  · have hlin : linInterp (Dint X) ((n : ℝ) * -(t : ℝ)) = Dint X ⌊(n : ℝ) * -(t : ℝ)⌋ := by
      unfold linInterp; rw [← hf0]; simp
    rw [hlin]
    exact (hgrid _ hf1 hf2).trans_eq hcs

/-! ### The comparison -/

set_option maxHeartbeats 1000000 in
theorem path_compareO {n m : ℕ} (hmn : m < n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {s0 ζ d : ℝ}
    (hs0 : 0 < s0) (hs0m : s0 ≤ (m : ℝ) / n) (hsn : (m : ℝ) / n ≤ s0 + 1 / n)
    (hshalf : (m : ℝ) / n ≤ 1 / 2) (hζ : 0 ≤ ζ) (hd : 0 ≤ d)
    (h0 : (window X 1 (m : ℤ)).orders = [])
    (hwin : ∀ j ∈ Finset.Icc 1 m, ((window X 1 (j : ℤ)).length : ℝ) ≤ ζ * √(n : ℝ))
    {g : ℝ × ℝ} (hg1 : ‖g‖ ≤ 1)
    (hg : ∀ b, |(cB (window X 1 (m : ℤ)) b : ℝ) / √((n - m : ℕ) : ℝ) - crd b g| ≤ d)
    (hgw : ‖g‖ ≤ 2 * ζ + d) :
    dist (negHalf (refl (ZnPath n X 1)))
      (negHalf (Gam (√(1 - s0) • g) s0 (refl (ZnPath (n - m) (tr (m : ℤ) X) 1)))) ≤
      3 * ζ + d + 7 / √(n : ℝ) := by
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
  set X' := tr (m : ℤ) X
  have hX' : ∀ k, Y X' k ≠ .flex := noflex_tr hX _
  set Z' := refl (ZnPath L X' 1)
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
    have hsplit := Zn_splitO hmn hX τ hτs
    have hphi : phiS s0 τ = 1 := phiS_of_le hs0 (by linarith)
    rw [hsplit, hphi, one_smul]
    -- the starting points
    have hD : ‖(√(n : ℝ))⁻¹ • Dint X (m : ℤ) - z0‖ ≤ 0 + d + 1 / n := by
      refine norm_le_of_crd fun b => ?_
      rw [crd_sub, KR.crd_smul, crd_Dint]
      have hDm := Dm_boundsO hX b m h0
      have hgb := hg b
      have hz0b : crd b z0 = √(1 - s0) * crd b g := KR.crd_smul b _ _
      rw [hz0b]
      have hw : (cB (window X 1 (m : ℤ)) b : ℝ) / √(n : ℝ) =
          √(1 - s) * ((cB (window X 1 (m : ℤ)) b : ℝ) / √(L : ℝ)) := by
        rw [hsqL]; field_simp
      have hgb1 : |crd b g| ≤ 1 := (crd_le_norm b g).trans hg1
      have h1 : |(√(n : ℝ))⁻¹ * dB X b (m : ℤ) - (cB (window X 1 (m : ℤ)) b : ℝ) / √(n : ℝ)| ≤
          0 := by
        rw [hDm, div_eq_inv_mul, sub_self, abs_zero]
      have h2 : |√(1 - s) * ((cB (window X 1 (m : ℤ)) b : ℝ) / √(L : ℝ)) - √(1 - s0) * crd b g| ≤
          d + 1 / n := by
        have e : √(1 - s) * ((cB (window X 1 (m : ℤ)) b : ℝ) / √(L : ℝ)) - √(1 - s0) * crd b g =
            √(1 - s) * ((cB (window X 1 (m : ℤ)) b : ℝ) / √(L : ℝ) - crd b g) +
              (√(1 - s) - √(1 - s0)) * crd b g := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (sqrt_one_sub_le hs00)).trans hgb
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hgb1).trans hsq
      have := abs_sub_le ((√(n : ℝ))⁻¹ * dB X b (m : ℤ))
        ((cB (window X 1 (m : ℤ)) b : ℝ) / √(n : ℝ)) (√(1 - s0) * crd b g)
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
      have := Zn_smallR hL1 hX' (rhoS s τ)
      have hab : |((rhoS s τ : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 1 := abs_le.2 ⟨(rhoS s τ).2.1, (rhoS s τ).2.2⟩
      exact this.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hab)
    have hZ2 : ‖Z' (rhoS s τ) - Z' (rhoS s0 τ)‖ ≤ 4 / √(n : ℝ) := by
      refine (Zn_lipR hL1 hX' _ _).trans ?_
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
    have e : (√(n : ℝ))⁻¹ • Dint X (m : ℤ) + √(1 - s) • Z' (rhoS s τ) -
        (z0 + √(1 - s0) • Z' (rhoS s0 τ)) =
        ((√(n : ℝ))⁻¹ • Dint X (m : ℤ) - z0) +
          (√(1 - s) • Z' (rhoS s τ) - √(1 - s0) • Z' (rhoS s0 τ)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1n : 1 / (n : ℝ) ≤ 1 / √(n : ℝ) := by
      rw [div_le_div_iff₀ hn0 hsn0, one_mul, one_mul]
      have : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      calc √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := le_mul_of_one_le_right hsn0.le (by
            rw [Real.one_le_sqrt]; exact this)
        _ = n := Real.mul_self_sqrt hn0.le
    have : 0 + d + 1 / n + 6 / √(n : ℝ) ≤ 3 * ζ + d + 7 / √(n : ℝ) := by
      have h7 : (1 : ℝ) / √(n : ℝ) + 6 / √(n : ℝ) = 7 / √(n : ℝ) := by ring
      linarith [h1n, hζ]
    linarith
  · -- inside the past piece
    have hpast := past_boundO hn1 hX hζ hwin τ hτs.le hτ0
    have hΓ : ‖phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ)‖ ≤ 2 * ζ + d + 2 / √(n : ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_smul_le_of_mem (phiS_mem s0 τ).1 (phiS_mem s0 τ).2 z0).trans hz0
      · refine (norm_smul_le_of_mem (Real.sqrt_nonneg _) (sqrt_one_sub_le hs0.le) _).trans ?_
        refine (Zn_smallR hL1 hX' _).trans ?_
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
    calc ‖refl (ZnPath n X 1) τ - (phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ))‖
        ≤ ‖refl (ZnPath n X 1) τ‖ + ‖phiS s0 τ • z0 + √(1 - s0) • Z' (rhoS s0 τ)‖ := norm_sub_le _ _
      _ ≤ ζ + (2 * ζ + d + 2 / √(n : ℝ)) := add_le_add hpast hΓ
      _ ≤ 3 * ζ + d + 7 / √(n : ℝ) := by
        have : 2 / √(n : ℝ) ≤ 7 / √(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsn0.le
        linarith

end AO
end GMS
