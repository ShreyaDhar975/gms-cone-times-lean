import GMSConeTimes.StackWords

/-!
# §4.3: from the walk to Brownian motion started inside the quadrant

The window `X(1−L, 0)`, read backwards from `0`, is the walk `D` on `[−L, 0]`, i.e. the path
`Zᴸ` on `[−1, 0]`. For a starting point `w` (in units of `√L`):

* `LowW L a δ`: the window has at most `a_b √L` burgers of type `b`, and
  `cO + a_b √L − cB ≥ δ √L` (this is what the past word needs, `PS.cO_comb`);
* `UpW L a`: the window has at most `a_b √L` burgers of type `b`.

Transfers (`T1`, `T2`, `T3`) compare these with the continuum events
`K2 w = {w + γ stays in the closed quadrant on [−1,0]}`, `Kc b c` (one coordinate) and
`Klow w δ κ`, for the law `ν` of `Z|_{[−1,1]}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Functionals on `PathT` -/

/-- `x ↦ max 0 (−x)`. -/
def negR : C(ℝ, ℝ) := ⟨fun x => max 0 (-x), continuous_const.max continuous_neg⟩

/-- `Nc b c γ = sup_{t ∈ [−1,0]} (c + γ_b(t))⁻`. -/
def Nc (b : Burger) (c : ℝ) (γ : PathT) : ℝ :=
  ‖negR.comp (ContinuousMap.const _ c + (crdC b).comp (γ.comp rhoN))‖

lemma continuous_Nc (b : Burger) (c : ℝ) : Continuous (Nc b c) :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp negR).comp (continuous_const.add
    ((ContinuousMap.continuous_postcomp (crdC b)).comp (ContinuousMap.continuous_precomp rhoN))))

lemma Nc_apply (b : Burger) (c : ℝ) (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) :
    negR.comp (ContinuousMap.const _ c + (crdC b).comp (γ.comp rhoN)) t =
      max 0 (-(c + crd b (γ (rhoN t)))) := rfl

lemma Nc_lt {b : Burger} {c κ : ℝ} {γ : PathT} (h : Nc b c γ < κ) (t : Set.Icc (-1 : ℝ) 1)
    (ht : (t : ℝ) ≤ 0) : -κ < c + crd b (γ t) := by
  have := (ContinuousMap.norm_coe_le_norm
    (negR.comp (ContinuousMap.const _ c + (crdC b).comp (γ.comp rhoN))) t).trans_lt h
  rw [Nc_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), rhoN_of_nonpos t ht] at this
  have := (le_max_right _ _).trans_lt this
  linarith

lemma Nc_le_zero {b : Burger} {c : ℝ} {γ : PathT}
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → 0 ≤ c + crd b (γ t)) : Nc b c γ ≤ 0 := by
  refine (ContinuousMap.norm_le _ le_rfl).2 fun t => ?_
  rw [Nc_apply, Real.norm_eq_abs]
  have h1 := h (rhoN t) (by rw [coe_rhoN]; exact min_le_right _ _)
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le le_rfl (by linarith)

lemma Nc_nonneg (b : Burger) (c : ℝ) (γ : PathT) : 0 ≤ Nc b c γ := norm_nonneg _

/-- Both coordinates. -/
def N2 (w : ℝ × ℝ) (γ : PathT) : ℝ := max (Nc .H (crd .H w) γ) (Nc .C (crd .C w) γ)

lemma continuous_N2 (w : ℝ × ℝ) : Continuous (N2 w) :=
  (continuous_Nc _ _).max (continuous_Nc _ _)

lemma N2_lt {w : ℝ × ℝ} {κ : ℝ} {γ : PathT} (h : N2 w γ < κ) (b : Burger)
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) : -κ < crd b w + crd b (γ t) := by
  cases b
  · exact Nc_lt ((le_max_right _ _).trans_lt h) t ht
  · exact Nc_lt ((le_max_left _ _).trans_lt h) t ht

lemma N2_le_zero {w : ℝ × ℝ} {γ : PathT}
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b, 0 ≤ crd b w + crd b (γ t)) :
    N2 w γ ≤ 0 :=
  max_le (Nc_le_zero fun t ht => h t ht _) (Nc_le_zero fun t ht => h t ht _)

/-- Endpoint at `t = −1`. -/
def eN (w : ℝ × ℝ) (γ : PathT) : ℝ :=
  min (crd .H w + crd .H (γ tNeg)) (crd .C w + crd .C (γ tNeg))

lemma continuous_eN (w : ℝ × ℝ) : Continuous (eN w) :=
  (continuous_const.add ((crdC .H).continuous.comp (continuous_eval_const tNeg))).min
    (continuous_const.add ((crdC .C).continuous.comp (continuous_eval_const tNeg)))

lemma eN_gt {w : ℝ × ℝ} {c : ℝ} {γ : PathT} (h : c < eN w γ) (b : Burger) :
    c < crd b w + crd b (γ tNeg) := by
  cases b
  · exact h.trans_le (min_le_right _ _)
  · exact h.trans_le (min_le_left _ _)

lemma eN_ge {w : ℝ × ℝ} {c : ℝ} {γ : PathT} (h : ∀ b, c ≤ crd b w + crd b (γ tNeg)) :
    c ≤ eN w γ := le_min (h _) (h _)

/-! ### Test functions -/

/-- `clamp01 ∘ f` as a bounded continuous function. -/
def mkT (f : PathT → ℝ) (hf : Continuous f) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun γ => GMS.clamp01 (f γ), continuous_clamp01.comp hf⟩ 1
    (fun x y => by
      have h1 := clamp01_nonneg (f x)
      have h2 := clamp01_le_one (f x)
      have h3 := clamp01_nonneg (f y)
      have h4 := clamp01_le_one (f y)
      rw [Real.dist_eq, abs_le]
      exact ⟨by simp only [ContinuousMap.coe_mk]; linarith,
        by simp only [ContinuousMap.coe_mk]; linarith⟩)

lemma mkT_apply (f : PathT → ℝ) (hf : Continuous f) (γ : PathT) :
    mkT f hf γ = GMS.clamp01 (f γ) := rfl

lemma mkT_nonneg (f : PathT → ℝ) (hf : Continuous f) (γ : PathT) : 0 ≤ mkT f hf γ :=
  clamp01_nonneg _

lemma mkT_le_one (f : PathT → ℝ) (hf : Continuous f) (γ : PathT) : mkT f hf γ ≤ 1 :=
  clamp01_le_one _

def PhiLow (w : ℝ × ℝ) (δ κ : ℝ) : PathT →ᵇ ℝ :=
  mkT (fun γ => min (1 - N2 w γ / κ) ((eN w γ - δ - κ) / κ))
    (((continuous_const.sub ((continuous_N2 w).div_const _))).min
      (((continuous_eN w).sub continuous_const).sub continuous_const |>.div_const _))

def PhiUp (w : ℝ × ℝ) (κ : ℝ) : PathT →ᵇ ℝ :=
  mkT (fun γ => 1 - N2 w γ / κ) (continuous_const.sub ((continuous_N2 w).div_const _))

lemma PhiLow_apply (w : ℝ × ℝ) (δ κ : ℝ) (γ : PathT) :
    PhiLow w δ κ γ = GMS.clamp01 (min (1 - N2 w γ / κ) ((eN w γ - δ - κ) / κ)) := rfl

lemma PhiUp_apply (w : ℝ × ℝ) (κ : ℝ) (γ : PathT) :
    PhiUp w κ γ = GMS.clamp01 (1 - N2 w γ / κ) := rfl

lemma PhiLow_pos {w : ℝ × ℝ} {δ κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h : 0 < PhiLow w δ κ γ) :
    N2 w γ < κ ∧ δ + κ < eN w γ := by
  rw [PhiLow_apply] at h
  have h' := pos_of_clamp01_pos h
  rw [lt_min_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  constructor
  · have : N2 w γ / κ < 1 := by linarith
    rwa [div_lt_one hκ] at this
  · have := (div_pos_iff_of_pos_right hκ).1 h2
    linarith

lemma PhiLow_one {w : ℝ × ℝ} {δ κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h1 : N2 w γ ≤ 0)
    (h2 : δ + 2 * κ ≤ eN w γ) : PhiLow w δ κ γ = 1 := by
  rw [PhiLow_apply]
  refine clamp01_of_one_le (le_min ?_ ?_)
  · have : N2 w γ / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hκ.le
    linarith
  · rw [le_div_iff₀ hκ]; linarith

lemma PhiUp_pos {w : ℝ × ℝ} {κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h : 0 < PhiUp w κ γ) :
    N2 w γ < κ := by
  rw [PhiUp_apply] at h
  have h' := pos_of_clamp01_pos h
  have : N2 w γ / κ < 1 := by linarith
  rwa [div_lt_one hκ] at this

lemma PhiUp_one {w : ℝ × ℝ} {κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h1 : N2 w γ ≤ 0) :
    PhiUp w κ γ = 1 := by
  rw [PhiUp_apply]
  refine clamp01_of_one_le ?_
  have : N2 w γ / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hκ.le
  linarith

/-- One coordinate. -/
def PhiUp1 (b : Burger) (c κ : ℝ) : PathT →ᵇ ℝ :=
  mkT (fun γ => 1 - Nc b c γ / κ) (continuous_const.sub ((continuous_Nc b c).div_const _))

lemma PhiUp1_apply (b : Burger) (c κ : ℝ) (γ : PathT) :
    PhiUp1 b c κ γ = GMS.clamp01 (1 - Nc b c γ / κ) := rfl

lemma PhiUp1_pos {b : Burger} {c κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h : 0 < PhiUp1 b c κ γ) :
    Nc b c γ < κ := by
  rw [PhiUp1_apply] at h
  have h' := pos_of_clamp01_pos h
  have : Nc b c γ / κ < 1 := by linarith
  rwa [div_lt_one hκ] at this

lemma PhiUp1_one {b : Burger} {c κ : ℝ} (hκ : 0 < κ) {γ : PathT} (h1 : Nc b c γ ≤ 0) :
    PhiUp1 b c κ γ = 1 := by
  rw [PhiUp1_apply]
  refine clamp01_of_one_le ?_
  have : Nc b c γ / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hκ.le
  linarith

/-! ### Continuum sets -/

/-- `{γ : c + γ_b ≥ 0 on [−1, 0]}`. -/
def Kc (b : Burger) (c : ℝ) : Set PathT :=
  {γ | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → 0 ≤ c + crd b (γ t)}

lemma isClosed_Kc (b : Burger) (c : ℝ) : IsClosed (Kc b c) := by
  have : Kc b c = ⋂ t : Set.Icc (-1 : ℝ) 1, ⋂ (_ : (t : ℝ) ≤ 0),
      {γ : PathT | 0 ≤ c + crd b (γ t)} := by
    ext γ; simp [Kc]
  rw [this]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.add ((crdC b).continuous.comp
      (continuous_eval_const t)))

lemma Kc_mono (b : Burger) {c c' : ℝ} (h : c ≤ c') : Kc b c ⊆ Kc b c' :=
  fun γ hγ t ht => by have := hγ t ht; linarith

/-- `{γ : w + γ stays in the closed quadrant on [−1, 0]}`. -/
def K2 (w : ℝ × ℝ) : Set PathT := Kc .H (crd .H w) ∩ Kc .C (crd .C w)

lemma mem_K2 {w : ℝ × ℝ} {γ : PathT} :
    γ ∈ K2 w ↔ ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b, 0 ≤ crd b w + crd b (γ t) := by
  constructor
  · rintro ⟨h1, h2⟩ t ht b
    cases b
    · exact h2 t ht
    · exact h1 t ht
  · intro h
    exact ⟨fun t ht => h t ht _, fun t ht => h t ht _⟩

lemma isClosed_K2 (w : ℝ × ℝ) : IsClosed (K2 w) := (isClosed_Kc _ _).inter (isClosed_Kc _ _)

lemma K2_mono {w w' : ℝ × ℝ} (h : ∀ b, crd b w ≤ crd b w') : K2 w ⊆ K2 w' :=
  fun _ hγ => ⟨Kc_mono _ (h _) hγ.1, Kc_mono _ (h _) hγ.2⟩

def Klow (w : ℝ × ℝ) (δ κ : ℝ) : Set PathT := {γ | N2 w γ ≤ 0 ∧ δ + 2 * κ ≤ eN w γ}

lemma isClosed_Klow (w : ℝ × ℝ) (δ κ : ℝ) : IsClosed (Klow w δ κ) :=
  (isClosed_le (continuous_N2 w) continuous_const).inter
    (isClosed_le continuous_const (continuous_eN w))

/-- Shift by `(κ, κ)`. -/
def kk (κ : ℝ) : ℝ × ℝ := (κ, κ)

lemma crd_kk (b : Burger) (κ : ℝ) : crd b (kk κ) = κ := by cases b <;> rfl

lemma crd_add_kk (b : Burger) (w : ℝ × ℝ) (κ : ℝ) : crd b (w + kk κ) = crd b w + κ := by
  rw [crd_add, crd_kk]

/-! ### Discrete events -/

/-- The window `X(1−L, 0)`. -/
abbrev wL (X : Seq) (L : ℕ) : Reduced := window X (1 - L) 0

def LowW (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : Set Seq :=
  {X | ∀ b, (cB (wL X L) b : ℝ) ≤ crd b a * √(L : ℝ) ∧
    δ * √(L : ℝ) ≤ (cO (wL X L) b : ℝ) + crd b a * √(L : ℝ) - cB (wL X L) b}

def UpW (L : ℕ) (a : ℝ × ℝ) : Set Seq := {X | ∀ b, (cB (wL X L) b : ℝ) ≤ crd b a * √(L : ℝ)}

lemma measurableSet_LowW (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : MeasurableSet (LowW L a δ) :=
  (depOn_window (a := 1 - L) (b := 0) (fun r => ∀ b, (cB r b : ℝ) ≤ crd b a * √(L : ℝ) ∧
    δ * √(L : ℝ) ≤ (cO r b : ℝ) + crd b a * √(L : ℝ) - cB r b)).measurableSet

lemma measurableSet_UpW (L : ℕ) (a : ℝ × ℝ) : MeasurableSet (UpW L a) :=
  (depOn_window (a := 1 - L) (b := 0)
    (fun r => ∀ b, (cB r b : ℝ) ≤ crd b a * √(L : ℝ))).measurableSet

lemma LowW_mono {L : ℕ} {a a' : ℝ × ℝ} {δ : ℝ} (h : ∀ b, crd b a ≤ crd b a') :
    LowW L a δ ⊆ LowW L a' δ := fun X hX b => by
  have hs := Real.sqrt_nonneg (L : ℝ)
  have h1 := mul_le_mul_of_nonneg_right (h b) hs
  exact ⟨(hX b).1.trans h1, (hX b).2.trans (by linarith)⟩

lemma UpW_mono {L : ℕ} {a a' : ℝ × ℝ} (h : ∀ b, crd b a ≤ crd b a') : UpW L a ⊆ UpW L a' :=
  fun X hX b => (hX b).trans (mul_le_mul_of_nonneg_right (h b) (Real.sqrt_nonneg _))

lemma LowW_sub_UpW (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : LowW L a δ ⊆ UpW L a := fun _ hX b => (hX b).1

/-! ### Interpolation on negative times -/

lemma grid_neg {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {c : ℝ}
    (h : ∀ j : ℤ, -(L : ℤ) ≤ j → j ≤ 0 → -(c * √(L : ℝ)) ≤ dB X b j)
    (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) ≤ 0) :
    -c ≤ crd b (ZnPath L X 1 t) := by
  have hm0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hm0
  set x := (L : ℝ) * t
  have hx0 : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0.le ht
  have hx1 : -(L : ℝ) ≤ x := by
    have : (-1 : ℝ) ≤ t := t.2.1
    calc -(L : ℝ) = L * (-1) := by ring
      _ ≤ L * t := mul_le_mul_of_nonneg_left this hm0.le
  set k := ⌊x⌋
  set f := Int.fract x
  have hfx : f = x - k := rfl
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hk0 : k ≤ 0 := Int.floor_nonpos hx0
  have hkm : -(L : ℤ) ≤ k := by
    have : ((-(L : ℤ) : ℤ) : ℝ) ≤ x := by push_cast; exact hx1
    exact Int.le_floor.2 this
  have hZt : √(L : ℝ) * crd b (ZnPath L X 1 t) = (1 - f) * dB X b k + f * dB X b (k + 1) := by
    rw [ZnPath_apply L hL X hX, crd_smul]
    simp only [linInterp, crd_add, crd_smul, crd_Dint]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hA := h k hkm hk0
  have key : -(c * √(L : ℝ)) ≤ (1 - f) * dB X b k + f * dB X b (k + 1) := by
    rcases hf0.lt_or_eq with hfp | hf0'
    · have hk1 : k + 1 ≤ 0 := by
        have hlt : (k : ℝ) < x := by
          rcases (Int.floor_le x).lt_or_eq with h' | h'
          · exact h'
          · exfalso; have : f = 0 := by rw [hfx, h']; ring
            linarith
        have : (k : ℝ) < 0 := lt_of_lt_of_le hlt hx0
        have : k < 0 := by exact_mod_cast this
        omega
      have hB := h (k + 1) (by omega) hk1
      nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hf1.le),
        mul_le_mul_of_nonneg_left hB hf0]
    · rw [← hf0']; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hA
  rw [← hZt] at key
  have : √(L : ℝ) * (-c) ≤ √(L : ℝ) * crd b (ZnPath L X 1 t) := by linarith
  exact le_of_mul_le_mul_left this hs

/-- The walk at grid points of `[−L, 0]`. -/
lemma dB_grid {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {j : ℤ}
    (hj1 : -(L : ℤ) ≤ j) (hj2 : j ≤ 0) :
    ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 ∧ (dB X b j : ℝ) = √(L : ℝ) * crd b (ZnPath L X 1 t) := by
  have hm : |j| ≤ L := by rw [abs_le]; omega
  refine ⟨⟨(j : ℝ) / L, mem_Icc_div hL hm⟩, ?_, dB_Zn hL hX hm b⟩
  have : (j : ℝ) ≤ 0 := by exact_mod_cast hj2
  exact div_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg _)

lemma dB_negL {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) :
    (dB X b (-(L : ℤ)) : ℝ) = √(L : ℝ) * crd b (ZnPath L X 1 tNeg) := by
  have hm : |(-(L : ℤ))| ≤ L := by rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [dB_Zn hL hX hm b, pt_neg hL hm]

/-! ### Portmanteau-type lemmas -/

variable {p : unitInterval}

lemma measurable_ZnPath (L : ℕ) : Measurable fun X : Seq => ZnPath L X 1 :=
  (ContinuousMap.continuous_postcomp LmapC).measurable.comp
    (Sheffield.Proved.BM.measurable_rescaledPath _ 1)

lemma integrable_Zn (Φ : PathT →ᵇ ℝ) (L : ℕ) :
    Integrable (fun X => Φ (ZnPath L X 1)) (mu p) := by
  refine Integrable.of_bound (C := ‖Φ‖) ?_ (Filter.Eventually.of_forall fun X => Φ.norm_coe_le_norm _)
  exact (Φ.continuous.measurable.comp (measurable_ZnPath L)).aestronglyMeasurable

/-- Lower bound with a bad set. -/
theorem eventually_lower_bad (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ) (hΦ1 : ∀ γ, Φ γ ≤ 1)
    (S Bad : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L)) (hBad : ∀ L, MeasurableSet (Bad L))
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∉ Bad L → X ∈ S L)
    (hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0)) {I : ℝ}
    (hI : Tendsto (fun L : ℕ => ∫ X, Φ (ZnPath L X 1) ∂(mu p)) atTop (𝓝 I)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ L in atTop, I - η ≤ (mu p (S L)).toReal := by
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
    rw [← hrhs]
    refine integral_mono_ae (integrable_Zn Φ L) (hi1.add hi2) ?_
    filter_upwards [hL] with X hX
    by_cases hB : X ∈ Bad L
    · rw [Set.indicator_of_mem hB, Pi.one_apply]
      have := Set.indicator_nonneg (fun _ _ => zero_le_one) X (s := S L) (f := (1 : Seq → ℝ))
      linarith [hΦ1 (ZnPath L X 1)]
    · rw [Set.indicator_of_notMem hB, add_zero]
      rcases (hΦ0 (ZnPath L X 1)).lt_or_eq with hpos | h0
      · rw [Set.indicator_of_mem (hX hpos hB), Pi.one_apply]; exact hΦ1 _
      · rw [← h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) X
  have h1 : ∀ᶠ L in atTop, I - η / 2 < ∫ X, Φ (ZnPath L X 1) ∂(mu p) :=
    hI.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ L in atTop, (mu p (Bad L)).toReal < η / 2 :=
    hBad0.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, hincl] with L hL1 hL2 hL3
  linarith [hle L hL3]

/-- Upper bound: if `Φ(Zᴸ) = 1` on `S_L`, then eventually `P(S_L) ≤ lim E Φ(Zᴸ) + η`. -/
theorem eventually_upper (Φ : PathT →ᵇ ℝ) (hΦ0 : ∀ γ, 0 ≤ Φ γ)
    (S : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L))
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), X ∈ S L → Φ (ZnPath L X 1) = 1) {I : ℝ}
    (hI : Tendsto (fun L : ℕ => ∫ X, Φ (ZnPath L X 1) ∂(mu p)) atTop (𝓝 I)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ L in atTop, (mu p (S L)).toReal ≤ I + η := by
  have hle : ∀ L, (∀ᵐ X ∂(mu p), X ∈ S L → Φ (ZnPath L X 1) = 1) →
      (mu p (S L)).toReal ≤ ∫ X, Φ (ZnPath L X 1) ∂(mu p) := by
    intro L hL
    rw [← measureReal_def, ← integral_indicator_one (hS L)]
    refine integral_mono_ae ((integrable_const (μ := mu p) (1 : ℝ)).indicator (hS L))
      (integrable_Zn Φ L) ?_
    filter_upwards [hL] with X hX
    by_cases hXS : X ∈ S L
    · rw [Set.indicator_of_mem hXS, Pi.one_apply, hX hXS]
    · rw [Set.indicator_of_notMem hXS]; exact hΦ0 _
  have h1 : ∀ᶠ L in atTop, ∫ X, Φ (ZnPath L X 1) ∂(mu p) < I + η :=
    hI.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, hincl] with L hL1 hL2
  linarith [hle L hL2]

/-- `∫ Φ dν ≤ ν(K)` if `Φ ≤ 1` vanishes off `K`. -/
lemma integral_le_closed (ν : Measure PathT) [IsProbabilityMeasure ν] (Φ : PathT →ᵇ ℝ)
    (hΦ1 : ∀ γ, Φ γ ≤ 1) (K : Set PathT) (hK : IsClosed K) (hK0 : ∀ γ, 0 < Φ γ → γ ∈ K)
    (hΦ0 : ∀ γ, 0 ≤ Φ γ) : ∫ γ, Φ γ ∂ν ≤ (ν K).toReal := by
  rw [← measureReal_def, ← integral_indicator_one hK.measurableSet]
  refine integral_mono (Φ.integrable ν)
    ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet) (fun γ => ?_)
  by_cases hγ : γ ∈ K
  · rw [Set.indicator_of_mem hγ, Pi.one_apply]; exact hΦ1 γ
  · rw [Set.indicator_of_notMem hγ]
    rcases (hΦ0 γ).lt_or_eq with h | h
    · exact absurd (hK0 γ h) hγ
    · exact h.symm.le

/-! ### Transfers -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The law of `Z|_{[−1,1]}`. -/
abbrev nuZ (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) : Measure PathT :=
  P'.map (Zlimit B p 1)

lemma integral_nuZ (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (Φ : PathT →ᵇ ℝ) : ∫ ω, Φ (Zlimit B p 1 ω) ∂P' = ∫ γ, Φ γ ∂(nuZ P' B p) :=
  (integral_map (aemeasurable_Zlimit B hB p) Φ.continuous.aestronglyMeasurable).symm

lemma nuZ_prob (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P') :
    IsProbabilityMeasure (nuZ P' B p) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_Zlimit B hB p)).2 inferInstance

lemma nuZ_apply (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    {K : Set PathT} (hK : MeasurableSet K) : nuZ P' B p K = P' (Zlimit B p 1 ⁻¹' K) :=
  Measure.map_apply_of_aemeasurable (aemeasurable_Zlimit B hB p) hK

/-- **Lower transfer.** -/
theorem T1 (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) (δ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (nuZ P' B p (Klow w δ κ)).toReal - η ≤
      (mu p (LowW L (w + kk κ) δ)).toReal := by
  have := nuZ_prob (p := p) B hB
  set Φ := PhiLow w δ κ
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  have hI : (nuZ P' B p (Klow w δ κ)).toReal ≤ ∫ ω, Φ (Zlimit B p 1 ω) ∂P' := by
    have := integral_ge_closed B hB p Φ (fun γ => mkT_nonneg _ _ γ) (Klow w δ κ)
      (isClosed_Klow w δ κ) (fun γ hγ => PhiLow_one hκ hγ.1 hγ.2)
    rwa [nuZ_apply B hB (isClosed_Klow w δ κ).measurableSet]
  set Bad : ℕ → Set Seq := fun L => {X | 2 * κ * √(L : ℝ) ≤ (cF (wL X L) : ℝ)}
  have hBadm : ∀ L, MeasurableSet (Bad L) := fun L =>
    (depOn_window (a := 1 - L) (b := 0) (fun r => 2 * κ * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet
  have hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0) := by
    have := tendsto_bad hp (by positivity : 0 < 2 * κ) (fun L : ℕ => 1 - (L : ℤ))
    simpa only [win_L] using this
  have hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Φ (ZnPath L X 1) → X ∉ Bad L →
      X ∈ LowW L (w + kk κ) δ := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hBad
    obtain ⟨hN, he⟩ := PhiLow_pos hκ hΦ
    have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
    have hF : (cF (wL X L) : ℝ) < 2 * κ * √(L : ℝ) := by
      simp only [Bad, Set.mem_ofPred_eq, not_le] at hBad; exact hBad
    intro b
    rw [crd_add_kk]
    have hj : ∀ j : ℤ, -(L : ℤ) ≤ j → j ≤ 0 → -(dB X b j : ℝ) ≤ (crd b w + κ) * √(L : ℝ) := by
      intro j hj1 hj2
      obtain ⟨t, ht, hdt⟩ := dB_grid hL hX b hj1 hj2
      have := N2_lt hN b t ht
      rw [hdt]
      nlinarith
    have hc : 0 ≤ (crd b w + κ) * √(L : ℝ) := by
      have := hj 0 (by omega) le_rfl
      simpa [dB_zero] using this
    refine ⟨cB_le_neg hX b L _ hc hj, ?_⟩
    have h1 := cO_sub_cB_ge hX b L
    rw [dB_negL hL hX b] at h1
    have h2 := eN_gt he b
    have h3 : √(L : ℝ) * (δ + κ) < √(L : ℝ) * (crd b w + crd b (ZnPath L X 1 tNeg)) :=
      mul_lt_mul_of_pos_left h2 hsL
    nlinarith
  have := eventually_lower_bad (p := p) Φ (fun γ => mkT_nonneg _ _ γ) (fun γ => mkT_le_one _ _ γ)
    (fun L => LowW L (w + kk κ) δ) Bad (fun L => measurableSet_LowW L _ δ) hBadm hincl hBad0
    hlim hη
  filter_upwards [this] with L hL
  linarith

/-- **Upper transfer.** -/
theorem T2 (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (mu p (UpW L w)).toReal ≤ (nuZ P' B p (K2 (w + kk κ))).toReal + η := by
  have := nuZ_prob (p := p) B hB
  set Φ := PhiUp w κ
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  have hI : ∫ ω, Φ (Zlimit B p 1 ω) ∂P' ≤ (nuZ P' B p (K2 (w + kk κ))).toReal := by
    rw [integral_nuZ B hB]
    refine integral_le_closed _ Φ (fun γ => mkT_le_one _ _ γ) _ (isClosed_K2 _) (fun γ hγ => ?_)
      (fun γ => mkT_nonneg _ _ γ)
    have hN := PhiUp_pos hκ hγ
    refine mem_K2.2 fun t ht b => ?_
    have := N2_lt hN b t ht
    rw [crd_add_kk]; linarith
  have hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), X ∈ UpW L w → Φ (ZnPath L X 1) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hU
    refine PhiUp_one hκ (N2_le_zero fun t ht b => ?_)
    have := grid_neg hL hX b (c := crd b w) (fun j hj1 hj2 => by
      have := neg_le_cB hX b L j hj1 hj2
      have := hU b
      linarith) t ht
    linarith
  have := eventually_upper (p := p) Φ (fun γ => mkT_nonneg _ _ γ) (fun L => UpW L w)
    (fun L => measurableSet_UpW L w) hincl hlim hη
  filter_upwards [this] with L hL
  linarith

/-- **One-coordinate upper transfer.** -/
theorem T3 (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (b : Burger) (c : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (mu p {X | (cB (wL X L) b : ℝ) ≤ c * √(L : ℝ)}).toReal ≤
      (nuZ P' B p (Kc b (c + κ))).toReal + η := by
  have := nuZ_prob (p := p) B hB
  set Φ := PhiUp1 b c κ
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  have hI : ∫ ω, Φ (Zlimit B p 1 ω) ∂P' ≤ (nuZ P' B p (Kc b (c + κ))).toReal := by
    rw [integral_nuZ B hB]
    refine integral_le_closed _ Φ (fun γ => mkT_le_one _ _ γ) _ (isClosed_Kc _ _) (fun γ hγ => ?_)
      (fun γ => mkT_nonneg _ _ γ)
    have hN := PhiUp1_pos hκ hγ
    intro t ht
    have := Nc_lt hN t ht
    linarith
  have hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), X ∈ {X | (cB (wL X L) b : ℝ) ≤ c * √(L : ℝ)} →
      Φ (ZnPath L X 1) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hU
    refine PhiUp1_one hκ (Nc_le_zero fun t ht => ?_)
    have := grid_neg hL hX b (c := c) (fun j hj1 hj2 => by
      have := neg_le_cB hX b L j hj1 hj2
      have hU' : (cB (wL X L) b : ℝ) ≤ c * √(L : ℝ) := hU
      linarith) t ht
    linarith
  have := eventually_upper (p := p) Φ (fun γ => mkT_nonneg _ _ γ)
    (fun L => {X | (cB (wL X L) b : ℝ) ≤ c * √(L : ℝ)})
    (fun L => (depOn_window (a := 1 - L) (b := 0)
      (fun r => (cB r b : ℝ) ≤ c * √(L : ℝ))).measurableSet) hincl hlim hη
  filter_upwards [this] with L hL
  linarith

end PS
end GMS
