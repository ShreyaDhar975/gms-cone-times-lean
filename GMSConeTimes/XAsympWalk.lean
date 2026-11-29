import GMSConeTimes.XAsympWords
import GMSConeTimes.ShimuraMeander

/-!
# Walk events, test functions, and the passage to the limit, for Lemma `prop-X-asymp`

* `dB X b`: the `b`-coordinate of the walk `D = (d, d*)` built from `Y` (`dB X .H = d`,
  `dB X .C = d*`).
* Window counts in terms of `D` (`cB_le_of_walk`, `cO_add_cF_ge`, `cB_ge`, `cO_le_of_walk`,
  `cO_le_of_noBurger`), on the a.s. event that `Y` has no `F` (`ae_noflex`).
* `D` at integer times in terms of the rescaled path `Zⁿ` (`dB_eq_Zn`).
* Test functions `Phi` on `C([−1,1], ℝ²)`, built from the sup-norm functionals `NP` (both
  coordinates bounded below on `[0,1]` or `[−1,0]`) and `NM` (one coordinate bounded below at
  each time on `[0,1]`).
* `eventually_lower`: if a block event contains `{Φ(Zᴸ) > 0}` minus a small bad event, its
  probability is eventually at least half the limit `E Φ(Z)` (portmanteau-type argument).
* `tendsto_bad`: the number of `F`'s in a window of length `L` is `o(√L)` in probability
  (Sheffield, l.752).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace XA

/-! ### The walk -/

/-- `d_b`, the walk of the `b`-coordinate of `Y`. -/
def dB (X : Seq) (b : Burger) (n : ℤ) : ℤ := walk (fun k => val b (Y X k)) n

lemma dB_H (X : Seq) : dB X .H = dWalk X := rfl
lemma dB_C (X : Seq) : dB X .C = dStarWalk X := rfl

lemma ae_noflex (p : unitInterval) : ∀ᵐ X ∂(mu p), ∀ k, Y X k ≠ .flex :=
  ae_all_iff.2 (Sheffield.Proved.VC.ae_Y_ne_flex p)

lemma segment_range' (Z : Seq) (a : ℤ) (m : ℕ) :
    segment Z a (a + m - 1) = (List.range m).map (fun i : ℕ => Z (a + i)) := by
  rw [Sheffield.Proved.segment_eq_range, show (a + m - 1 - a + 1).toNat = m by omega]

lemma sum_range_walk (g : ℤ → ℤ) (a : ℤ) (m : ℕ) :
    ((List.range m).map (fun i : ℕ => g (a + i))).sum = walk g (a + m - 1) - walk g (a - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    have h := Sheffield.walk_sub_walk g (a + m)
    have e : a + ((m + 1 : ℕ) : ℤ) - 1 = a + m := by push_cast; ring
    rw [e]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show a + (m : ℤ) - 1 = a + m - 1 from rfl]
    linarith

lemma flex_not_mem_seg (X : Seq) (hX : ∀ k, Y X k ≠ .flex) (a b : ℤ) :
    Sym.flex ∉ segment (Y X) a b := by
  rw [Sheffield.Proved.segment_eq_range]
  intro h
  obtain ⟨i, -, hi⟩ := List.mem_map.1 h
  exact hX _ hi

lemma sum_seg (X : Seq) (b : Burger) (a : ℤ) (m : ℕ) :
    ((segment (Y X) a (a + m - 1)).map (val b)).sum = dB X b (a + m - 1) - dB X b (a - 1) := by
  rw [segment_range', List.map_map]
  exact sum_range_walk (fun k => val b (Y X k)) a m

lemma sum_take_seg (X : Seq) (b : Burger) (a : ℤ) (m k : ℕ) (hk : k ≤ m) :
    (((segment (Y X) a (a + m - 1)).take k).map (val b)).sum =
      dB X b (a + k - 1) - dB X b (a - 1) := by
  rw [segment_range', ← List.map_take, List.take_range, min_eq_left hk, List.map_map]
  exact sum_range_walk (fun k => val b (Y X k)) a k

lemma sum_drop_seg (X : Seq) (b : Burger) (a : ℤ) (m k : ℕ) (hk : k ≤ m) :
    (((segment (Y X) a (a + m - 1)).drop k).map (val b)).sum =
      dB X b (a + m - 1) - dB X b (a + k - 1) := by
  have h1 := sum_take_seg X b a m k hk
  have h2 := sum_seg X b a m
  have h3 := List.sum_take_add_sum_drop ((segment (Y X) a (a + m - 1)).map (val b)) k
  rw [← List.map_take, ← List.map_drop] at h3
  linarith

lemma length_seg (Z : Seq) (a : ℤ) (m : ℕ) : (segment Z a (a + m - 1)).length = m := by
  rw [segment_range']; simp

/-! ### Window counts in terms of the walk -/

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

/-- If all suffix increments are at most `c ≥ 0`, there are at most `c` burgers of type `b`. -/
theorem cB_le_of_walk (b : Burger) (a : ℤ) (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k ≤ m, ((dB X b (a + m - 1) - dB X b (a + k - 1) : ℤ) : ℝ) ≤ c) :
    (cB (window X a (a + m - 1)) b : ℝ) ≤ c := by
  rw [cB_window_Y]
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  have hl := lindley b _ hfl ⌊c⌋ (Int.floor_nonneg.2 hc) (fun k hk => by
    rw [length_seg] at hk
    rw [sum_drop_seg X b a m k hk]
    exact Int.le_floor.2 (h k hk))
  calc (cB (reduce (segment (Y X) a (a + m - 1))) b : ℝ)
      = ((cB (reduce (segment (Y X) a (a + m - 1))) b : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊c⌋ : ℝ) := by exact_mod_cast hl
    _ ≤ c := Int.floor_le c

/-- Orders plus `F`'s are at least the total decrease. -/
theorem cO_add_cF_ge (b : Burger) (a : ℤ) (m : ℕ) :
    ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ) : ℝ) ≤
      (cO (window X a (a + m - 1)) b : ℝ) + cF (window X a (a + m - 1)) := by
  have h1 := cO_Y_le_window X a (a + m - 1) b
  have h2 := cB_sub_cO b _ (flex_not_mem_seg X hX a (a + m - 1))
  rw [sum_seg] at h2
  have h3 : (0 : ℤ) ≤ cB (reduce (segment (Y X) a (a + m - 1))) b := Int.natCast_nonneg _
  have : ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ)) ≤
      (cO (window X a (a + m - 1)) b : ℤ) + cF (window X a (a + m - 1)) := by
    have : ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) ≤
        ((cO (window X a (a + m - 1)) b + cF (window X a (a + m - 1)) : ℕ) : ℤ) := by
      exact_mod_cast h1
    push_cast at this
    linarith
  exact_mod_cast this

/-- Burgers are at least the total increase. -/
theorem cB_ge (b : Burger) (a : ℤ) (m : ℕ) :
    ((dB X b (a + m - 1) - dB X b (a - 1) : ℤ) : ℝ) ≤ (cB (window X a (a + m - 1)) b : ℝ) := by
  rw [cB_window_Y]
  have h2 := cB_sub_cO b _ (flex_not_mem_seg X hX a (a + m - 1))
  rw [sum_seg] at h2
  have h3 : (0 : ℤ) ≤ cO (reduce (segment (Y X) a (a + m - 1))) b := Int.natCast_nonneg _
  have : dB X b (a + m - 1) - dB X b (a - 1) ≤
      (cB (reduce (segment (Y X) a (a + m - 1))) b : ℤ) := by linarith
  exact_mod_cast this

/-- If all prefix increments are at least `−c`, `c ≥ 0`, there are at most `c` orders of type
`b`. -/
theorem cO_le_of_walk (b : Burger) (a : ℤ) (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k ≤ m, -c ≤ ((dB X b (a + k - 1) - dB X b (a - 1) : ℤ) : ℝ)) :
    (cO (window X a (a + m - 1)) b : ℝ) ≤ c := by
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  set S := dB X b (a + m - 1) - dB X b (a - 1)
  have hS : -c ≤ (S : ℝ) := by
    have := h m le_rfl; simpa [S] using this
  -- burgers of `Y(a, a+m−1)` are at most `S + c`
  have hl := lindley b _ hfl ⌊(S : ℝ) + c⌋ (Int.floor_nonneg.2 (by linarith)) (fun k hk => by
    rw [length_seg] at hk
    rw [sum_drop_seg X b a m k hk]
    refine Int.le_floor.2 ?_
    have := h k hk
    push_cast at this ⊢
    simp only [S]; push_cast
    linarith)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  have h1 := cO_window_le_Y X a (a + m - 1) b
  have hf : ((⌊(S : ℝ) + c⌋ : ℤ) : ℝ) ≤ (S : ℝ) + c := Int.floor_le _
  have hcB : (cB (reduce (segment (Y X) a (a + m - 1))) b : ℝ) ≤ (S : ℝ) + c := by
    have : ((cB (reduce (segment (Y X) a (a + m - 1))) b : ℤ) : ℝ) ≤ ((⌊(S : ℝ) + c⌋ : ℤ) : ℝ) := by
      exact_mod_cast hl
    push_cast at this
    linarith
  have h2' : (cB (reduce (segment (Y X) a (a + m - 1))) b : ℝ) -
      cO (reduce (segment (Y X) a (a + m - 1))) b = (S : ℝ) := by
    have : ((cB (reduce (segment (Y X) a (a + m - 1))) b : ℤ) : ℝ) -
        ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℤ) : ℝ) = (S : ℝ) := by
      exact_mod_cast h2
    push_cast at this
    exact this
  have h1' : (cO (window X a (a + m - 1)) b : ℝ) ≤ cO (reduce (segment (Y X) a (a + m - 1))) b := by
    exact_mod_cast h1
  linarith

/-- With no burgers, the orders of type `b` are exactly the total decrease (at most, for `X`). -/
theorem cO_le_of_noBurger (b : Burger) (a : ℤ) (m : ℕ)
    (h0 : (window X a (a + m - 1)).burgers = []) :
    (cO (window X a (a + m - 1)) b : ℝ) ≤ ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ) : ℝ) := by
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  have hz : cB (reduce (segment (Y X) a (a + m - 1))) b = 0 := by
    rw [← cB_window_Y]; simp [cB, h0]
  rw [hz] at h2
  have h1 := cO_window_le_Y X a (a + m - 1) b
  have : (cO (window X a (a + m - 1)) b : ℤ) ≤ dB X b (a - 1) - dB X b (a + m - 1) := by
    have : ((cO (window X a (a + m - 1)) b : ℕ) : ℤ) ≤
        ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  exact_mod_cast this

omit hX

/-! ### `D` at integer times -/

lemma mem_Icc_div {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : |m| ≤ n) :
    (m : ℝ) / n ∈ Set.Icc (-1 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : |(m : ℝ)| ≤ n := by exact_mod_cast hm
  rw [abs_le] at hm'
  constructor
  · rw [le_div_iff₀ hn0]; linarith
  · rw [div_le_iff₀ hn0]; linarith

lemma linInterp_int (a : ℤ → ℝ × ℝ) (m : ℤ) : linInterp a (m : ℝ) = a m := by
  simp [linInterp]

/-- `D(m) = √n Zⁿ(m/n)` for integers `|m| ≤ n`. -/
theorem dB_eq_Zn (n : ℕ) (hn : 1 ≤ n) (X : Seq) (hX : ∀ k, Y X k ≠ .flex) (m : ℤ)
    (hm : |m| ≤ n) :
    (dB X .H m : ℝ) = √(n : ℝ) * (ZnPath n X 1 ⟨(m : ℝ) / n, mem_Icc_div hn hm⟩).1 ∧
    (dB X .C m : ℝ) = √(n : ℝ) * (ZnPath n X 1 ⟨(m : ℝ) / n, mem_Icc_div hn hm⟩).2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  rw [ZnPath_apply n hn X hX]
  have e : (n : ℝ) * ((m : ℝ) / n) = (m : ℝ) := by field_simp
  simp only [e, linInterp_int, Dint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  exact ⟨rfl, rfl⟩

/-! ### Test functions -/

/-- Paths on `[−1, 1]`. -/
abbrev PathT := C(Set.Icc (-1 : ℝ) 1, ℝ × ℝ)

/-- Projection of `[−1,1]` onto `[0,1]`. -/
def rhoP : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t => ⟨max (t : ℝ) 0, le_trans t.2.1 (le_max_left _ _), max_le t.2.2 zero_le_one⟩,
    (continuous_subtype_val.max continuous_const).subtype_mk _⟩

/-- Projection of `[−1,1]` onto `[−1,0]`. -/
def rhoN : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t => ⟨min (t : ℝ) 0, le_min t.2.1 (by norm_num), le_trans (min_le_right _ _) zero_le_one⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

lemma rhoP_of_nonneg (t : Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) : rhoP t = t :=
  Subtype.ext (max_eq_left ht)

lemma rhoN_of_nonpos (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) : rhoN t = t :=
  Subtype.ext (min_eq_left ht)

lemma coe_rhoP (t : Set.Icc (-1 : ℝ) 1) : ((rhoP t : Set.Icc (-1 : ℝ) 1) : ℝ) = max (t : ℝ) 0 := rfl
lemma coe_rhoN (t : Set.Icc (-1 : ℝ) 1) : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) = min (t : ℝ) 0 := rfl

/-- Negative parts of both coordinates. -/
def negPart : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun z => (max 0 (-z.1), max 0 (-z.2)), by fun_prop⟩

/-- The smaller negative part. -/
def minNeg : C(ℝ × ℝ, ℝ) := ⟨fun z => min (max 0 (-z.1)) (max 0 (-z.2)), by fun_prop⟩

/-- `sup_{t} max(U⁻, V⁻)` over the range of `ρ`. -/
def NP (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) (γ : PathT) : ℝ :=
  ‖negPart.comp (γ.comp ρ)‖

/-- `sup_{t ∈ [0,1]} min(U⁻, V⁻)`. -/
def NM (γ : PathT) : ℝ := ‖minNeg.comp (γ.comp rhoP)‖

lemma continuous_NP (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) : Continuous (NP ρ) :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp negPart).comp
    (ContinuousMap.continuous_precomp ρ))

lemma continuous_NM : Continuous NM :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp minNeg).comp
    (ContinuousMap.continuous_precomp rhoP))

lemma NP_nonneg (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) (γ : PathT) : 0 ≤ NP ρ γ :=
  norm_nonneg _

lemma NM_nonneg (γ : PathT) : 0 ≤ NM γ := norm_nonneg _

lemma NP_lt {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {γ : PathT} {η : ℝ}
    (h : NP ρ γ < η) (t : Set.Icc (-1 : ℝ) 1) : -η < (γ (ρ t)).1 ∧ -η < (γ (ρ t)).2 := by
  have h1 := (ContinuousMap.norm_coe_le_norm (negPart.comp (γ.comp ρ)) t).trans_lt h
  simp only [ContinuousMap.comp_apply, negPart, ContinuousMap.coe_mk, Prod.norm_def,
    Real.norm_eq_abs, max_lt_iff] at h1
  obtain ⟨h1, h2⟩ := h1
  rw [abs_of_nonneg (le_max_left _ _), max_lt_iff] at h1 h2
  constructor <;> linarith [h1.2, h2.2]

lemma NP_le {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {γ : PathT} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, -c ≤ (γ (ρ t)).1 ∧ -c ≤ (γ (ρ t)).2) : NP ρ γ ≤ c := by
  refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
  simp only [ContinuousMap.comp_apply, negPart, ContinuousMap.coe_mk, Prod.norm_def,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _)]
  obtain ⟨h1, h2⟩ := h t
  exact max_le (max_le hc (by linarith)) (max_le hc (by linarith))

lemma NM_lt {γ : PathT} {η : ℝ} (h : NM γ < η) (t : Set.Icc (-1 : ℝ) 1) :
    -η < (γ (rhoP t)).1 ∨ -η < (γ (rhoP t)).2 := by
  have h1 := (ContinuousMap.norm_coe_le_norm (minNeg.comp (γ.comp rhoP)) t).trans_lt h
  simp only [ContinuousMap.comp_apply, minNeg, ContinuousMap.coe_mk, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (le_min (le_max_left _ _) (le_max_left _ _)), min_lt_iff, max_lt_iff,
    max_lt_iff] at h1
  rcases h1 with h1 | h1
  · left; linarith [h1.2]
  · right; linarith [h1.2]

lemma NM_le {γ : PathT} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, -c ≤ (γ (rhoP t)).1 ∨ -c ≤ (γ (rhoP t)).2) : NM γ ≤ c := by
  refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
  simp only [ContinuousMap.comp_apply, minNeg, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_min (le_max_left _ _) (le_max_left _ _))]
  rcases h t with h1 | h1
  · exact (min_le_left _ _).trans (max_le hc (by linarith))
  · exact (min_le_right _ _).trans (max_le hc (by linarith))

/-- The test function `Φ(γ) = clamp((η − N(γ))/(η/2) ∧ (min(γ(e)) − κ)/κ)`. -/
def PhiF (Nf : PathT → ℝ) (e : Set.Icc (-1 : ℝ) 1) (η κ : ℝ) (γ : PathT) : ℝ :=
  GMS.clamp01 (min ((η - Nf γ) / (η / 2)) ((min (γ e).1 (γ e).2 - κ) / κ))

lemma continuous_PhiF {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) (η κ : ℝ) :
    Continuous (PhiF Nf e η κ) := by
  have he : Continuous fun γ : PathT => γ e := continuous_eval_const e
  unfold PhiF
  refine continuous_clamp01.comp (Continuous.min ?_ ?_)
  · exact (continuous_const.sub hN).div_const _
  · exact ((continuous_fst.comp he).min (continuous_snd.comp he) |>.sub continuous_const).div_const _

lemma PhiF_mem (Nf : PathT → ℝ) (e : Set.Icc (-1 : ℝ) 1) (η κ : ℝ) (γ : PathT) :
    0 ≤ PhiF Nf e η κ γ ∧ PhiF Nf e η κ γ ≤ 1 :=
  ⟨clamp01_nonneg _, clamp01_le_one _⟩

/-- `Φ` as a bounded continuous function. -/
def Phi {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) (η κ : ℝ) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨PhiF Nf e η κ, continuous_PhiF hN e η κ⟩ 1 (fun x y => by
    obtain ⟨h1, h2⟩ := PhiF_mem Nf e η κ x
    obtain ⟨h3, h4⟩ := PhiF_mem Nf e η κ y
    rw [Real.dist_eq, abs_le]
    exact ⟨by simp only [ContinuousMap.coe_mk]; linarith, by simp only [ContinuousMap.coe_mk]; linarith⟩)

lemma Phi_apply {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) (η κ : ℝ)
    (γ : PathT) : Phi hN e η κ γ = PhiF Nf e η κ γ := rfl

lemma PhiF_pos {Nf : PathT → ℝ} {e : Set.Icc (-1 : ℝ) 1} {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {γ : PathT} (h : 0 < PhiF Nf e η κ γ) : Nf γ < η ∧ κ < (γ e).1 ∧ κ < (γ e).2 := by
  have h' := pos_of_clamp01_pos h
  rw [lt_min_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1' : 0 < η - Nf γ := by
    by_contra hc; push Not at hc
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc (by linarith)))
  have h2' : 0 < min (γ e).1 (γ e).2 - κ := by
    by_contra hc; push Not at hc
    exact absurd h2 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc hκ.le))
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [min_le_left (γ e).1 (γ e).2]
  · linarith [min_le_right (γ e).1 (γ e).2]

lemma PhiF_one {Nf : PathT → ℝ} {e : Set.Icc (-1 : ℝ) 1} {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {γ : PathT} (h1 : Nf γ ≤ η / 2) (h2 : 2 * κ ≤ (γ e).1) (h3 : 2 * κ ≤ (γ e).2) :
    PhiF Nf e η κ γ = 1 := by
  unfold PhiF
  refine clamp01_of_one_le (le_min ?_ ?_)
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ hκ]
    have := le_min h2 h3
    linarith

/-! ### Passage to the limit -/

variable {p : unitInterval}

/-- If `S_L ⊇ {Φ(Zᴸ) > 0} ∖ Bad_L` a.s., `P(Bad_L) → 0` and `E Φ(Zᴸ) → I > 0`, then
`P(S_L) ≥ I/2` for all large `L`. -/
theorem eventually_lower (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ) (hΦ1 : ∀ γ, Φ γ ≤ 1)
    (S Bad : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L)) (hBad : ∀ L, MeasurableSet (Bad L))
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∉ Bad L → X ∈ S L)
    (hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0)) {I : ℝ}
    (hI : Tendsto (fun L : ℕ => ∫ X, Φ (ZnPath L X 1) ∂(mu p)) atTop (𝓝 I)) (hIpos : 0 < I) :
    ∀ᶠ L in atTop, I / 2 ≤ (mu p (S L)).toReal := by
  have hle : ∀ L, (∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∉ Bad L → X ∈ S L) →
      ∫ X, Φ (ZnPath L X 1) ∂(mu p) ≤ (mu p (S L)).toReal + (mu p (Bad L)).toReal := by
    intro L hL
    have hi1 : Integrable ((S L).indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (hS L)
    have hi2 : Integrable ((Bad L).indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (hBad L)
    have hrhs : ∫ X, ((S L).indicator 1 X + (Bad L).indicator 1 X : ℝ) ∂(mu p) =
        (mu p (S L)).toReal + (mu p (Bad L)).toReal := by
      rw [integral_add hi1 hi2, integral_indicator_one (hS L), integral_indicator_one (hBad L)]
      rfl
    by_cases hint : Integrable (fun X => Φ (ZnPath L X 1)) (mu p)
    · rw [← hrhs]
      refine integral_mono_ae hint (hi1.add hi2) ?_
      filter_upwards [hL] with X hX
      by_cases hB : X ∈ Bad L
      · rw [Set.indicator_of_mem hB, Pi.one_apply]
        have := Set.indicator_nonneg (fun _ _ => zero_le_one) X (s := S L) (f := (1 : Seq → ℝ))
        linarith [hΦ1 (ZnPath L X 1)]
      · rw [Set.indicator_of_notMem hB, add_zero]
        rcases (hΦ0 (ZnPath L X 1)).lt_or_eq with hpos | h0
        · rw [Set.indicator_of_mem (hX hpos hB), Pi.one_apply]; exact hΦ1 _
        · rw [← h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) X
    · rw [integral_undef hint]
      positivity
  have h1 : ∀ᶠ L in atTop, 3 * I / 4 < ∫ X, Φ (ZnPath L X 1) ∂(mu p) :=
    hI.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ L in atTop, (mu p (Bad L)).toReal < I / 4 :=
    hBad0.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, hincl] with L hL1 hL2 hL3
  linarith [hle L hL3]

/-! ### Stationarity of window events, and few `F`'s -/

lemma measure_window_shift (f : Reduced → Prop) (a b c : ℤ) :
    mu p {X | f (window X (a + c) (b + c))} = mu p {X | f (window X a b)} := by
  have hm : MeasurableSet {X : Seq | f (window X a b)} := (depOn_window f).measurableSet
  have h := (RW.mp_translate p c).measure_preimage hm.nullMeasurableSet
  rw [← h]
  congr 1
  ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, window, segment_shift]

/-- `F`-count of a window of length `L` is `o(√L)` in probability (Sheffield l.752). -/
theorem tendsto_bad (hp : (p : ℝ) < 1 / 2) {η : ℝ} (hη : 0 < η) (a : ℕ → ℤ) :
    Tendsto (fun L : ℕ => (mu p {X | η * √(L : ℝ) ≤
      (cF (window X (a L) (a L + L - 1)) : ℝ)}).toReal) atTop (𝓝 0) := by
  have h := (tendstoInMeasure_iff_dist.1 (Sheffield.flex_count_small p hp).2) η hη
  have hset : ∀ L : ℕ, 1 ≤ L → mu p {X | η * √(L : ℝ) ≤ (cF (window X (a L) (a L + L - 1)) : ℝ)} =
      mu p {X | η ≤ dist (((window X 1 L).toWord.count .flex : ℝ) / Real.sqrt L) 0} := by
    intro L hL
    have hL0 : (0 : ℝ) < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
    have e := measure_window_shift (p := p) (fun r => η * √(L : ℝ) ≤ (cF r : ℝ)) 1 L (a L - 1)
    rw [show (1 : ℤ) + (a L - 1) = a L by ring, show (L : ℤ) + (a L - 1) = a L + L - 1 by ring] at e
    rw [e]
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, toWord_count_flex]
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hL0, mul_comm]
  have h' : Tendsto (fun L : ℕ => (mu p {X | η ≤ dist (((window X 1 L).toWord.count .flex : ℝ) /
      Real.sqrt L) 0}).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [hset L hL]

end XA
end GMS
