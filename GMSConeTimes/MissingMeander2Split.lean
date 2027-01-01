import GMSConeTimes.MissingMeander2Defs

/-!
# Lemma `prop-bm-meander`, existence half: splitting the conditioned path at time `−ζ`

Fix `0 < s < ζ < 1` and `z`, and put `c = (ζ − s)/(1 − s)`. For the path
`γ_w = negHalf (Γ_{z,s} w)` of `Imported.MeanderLimit`, reversed time `−ζ` corresponds to time
`ρ_s(−ζ) = −c` of `w`. With `w = gmsm_recon c a b`:
* `w ∈ stayZ z s ↔ a ∈ K2 (c^{−1/2} (1−s)^{−1/2} z) ∧ b ∈ stayZ (γ_a(−ζ)) ζ`
  (`gmsm_mem_stay_recon`);
* `γ_w = gmsm_spl ζ γ_a b` (`gmsm_ga_recon`),

where `γ_a = gmsm_ga z s c a = negHalf (Γ_{z,s} (gmsm_recon c a 0))` depends only on `a`, and
`b(0) = 0`. So the past `γ_w|_{[−ζ,0]}` is a function of `a`, and the future is the spliced
path of condition 2 driven by `b`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma gmsm_crd_add (b : Burger) (u v : ℝ × ℝ) : crd b (u + v) = crd b u + crd b v := by
  cases b <;> rfl

lemma gmsm_crd_smul (b : Burger) (r : ℝ) (u : ℝ × ℝ) : crd b (r • u) = r * crd b u := by
  cases b <;> rfl

lemma gmsm_crd_zero (b : Burger) : crd b (0 : ℝ × ℝ) = 0 := by cases b <;> rfl

/-- `c = (ζ − s)/(1 − s)`. -/
def gmsm_cc (s ζ : ℝ) : ℝ := (ζ - s) / (1 - s)

/-- `γ_a = negHalf (Γ_{z,s} (gmsm_recon c a 0))`. -/
def gmsm_ga (z : ℝ × ℝ) (s c : ℝ) (a : PathT) : PathT := negHalf (Gam z s (gmsm_recon c a 0))

lemma gmsm_continuous_ga {s : ℝ} (hs : 0 ≤ s) (z : ℝ × ℝ) (c : ℝ) : Continuous (gmsm_ga z s c) :=
  continuous_negHalf.comp ((continuous_Gam hs z).comp
    ((gmsm_continuous_recon c).comp (continuous_id.prodMk continuous_const)))

section split

variable {s ζ : ℝ} (hs : 0 < s) (hsζ : s < ζ) (hζ : ζ < 1)
include hs hsζ hζ

lemma gmsm_cc_pos : 0 < gmsm_cc s ζ := div_pos (by linarith) (by linarith)

lemma gmsm_cc_lt_one : gmsm_cc s ζ < 1 := by
  rw [gmsm_cc, div_lt_one (by linarith)]; linarith

lemma gmsm_sqrt_mul : √(1 - s) * √(1 - gmsm_cc s ζ) = √(1 - ζ) := by
  rw [← Real.sqrt_mul (by linarith)]
  congr 1
  have h1 : (1 - s) ≠ 0 := by linarith
  rw [gmsm_cc]
  field_simp
  ring

lemma gmsm_coe_rhoS_tm : ((rhoS s (gmsm_tm ζ) : Set.Icc (-1 : ℝ) 1) : ℝ) = -gmsm_cc s ζ := by
  rw [coe_rhoS hs.le (by linarith), gmsm_coe_tm (by linarith) hζ.le,
    min_eq_left (by linarith : -ζ ≤ -s), gmsm_cc]
  ring

lemma gmsm_ga_tm (z : ℝ × ℝ) (a : PathT) :
    gmsm_ga z s (gmsm_cc s ζ) a (gmsm_tm ζ) =
      z + (√(1 - s) * √(gmsm_cc s ζ)) • a tNeg := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  have htm : ((gmsm_tm ζ : Set.Icc (-1 : ℝ) 1) : ℝ) = -ζ := gmsm_coe_tm (by linarith) hζ.le
  rw [gmsm_ga, negHalf_apply, rhoN_of_nonpos _ (by rw [htm]; linarith), Gam_apply,
    phiS_of_le hs (by rw [htm]; linarith), one_smul, gmsm_recon_apply,
    gmsm_coe_rhoS_tm hs hsζ hζ, max_self, neg_div, div_self hc0.ne']
  have : gmsm_P (-1) = tNeg := gmsm_P_eq rfl
  rw [this]
  simp [smul_smul]

lemma gmsm_tau4_of_ge {v : Set.Icc (-1 : ℝ) 1} (hv : -gmsm_cc s ζ ≤ (v : ℝ)) :
    gmsm_tau4 (gmsm_cc s ζ) v = gmsm_t0 := by
  rw [gmsm_tau4_apply]
  apply gmsm_P_eq
  simp only [gmsm_t0]
  rw [min_eq_right (by linarith), zero_div]

lemma gmsm_coe_tau4_nonpos (v : Set.Icc (-1 : ℝ) 1) :
    ((gmsm_tau4 (gmsm_cc s ζ) v : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := by
  have hc1 := gmsm_cc_lt_one hs hsζ hζ
  rw [gmsm_tau4_apply, gmsm_coe_P]
  exact max_le (by norm_num) ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by linarith)))

lemma gmsm_coe_tau3_nonpos {v : Set.Icc (-1 : ℝ) 1} (hv : (v : ℝ) ≤ 0) :
    ((gmsm_tau3 (gmsm_cc s ζ) v : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  rw [gmsm_tau3_apply, gmsm_coe_P]
  exact max_le (by norm_num) ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (max_le hv (by linarith)) hc0.le))

lemma gmsm_tau3_of_le {v : Set.Icc (-1 : ℝ) 1} (hv : (v : ℝ) ≤ -gmsm_cc s ζ) :
    gmsm_tau3 (gmsm_cc s ζ) v = tNeg := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  rw [gmsm_tau3_apply]
  apply gmsm_P_eq
  simp only [tNeg]
  rw [max_eq_right hv, neg_div, div_self hc0.ne']

/-- **The path splits at `−ζ`.** -/
lemma gmsm_ga_recon (z : ℝ × ℝ) (a b : PathT) (hb : b gmsm_t0 = 0) :
    negHalf (Gam z s (gmsm_recon (gmsm_cc s ζ) a b)) = gmsm_spl ζ (gmsm_ga z s (gmsm_cc s ζ) a) b := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  have hc1 := gmsm_cc_lt_one hs hsζ hζ
  set c := gmsm_cc s ζ with hc
  ext1 t
  have hspl : gmsm_spl ζ (gmsm_ga z s c a) b t =
      gmsm_ga z s c a (gmsm_tPast ζ t) + √(1 - ζ) • b (rhoS ζ t) := by
    simp [gmsm_spl, hb]
  rw [hspl]
  by_cases ht : -ζ ≤ (t : ℝ)
  · have h1 : gmsm_tPast ζ t = t := by
      apply Subtype.ext
      rw [gmsm_coe_tPast (by linarith) hζ.le, max_eq_left ht]
    have h2 : rhoS ζ t = gmsm_t0 := by
      apply Subtype.ext
      rw [coe_rhoS (by linarith) hζ, min_eq_right ht]
      simp [gmsm_t0]
    rw [h1, h2, hb, smul_zero, add_zero, gmsm_ga, negHalf_apply, negHalf_apply, Gam_apply,
      Gam_apply, gmsm_recon_apply, gmsm_recon_apply]
    have h3 : gmsm_P (min (((rhoS s (rhoN t)) : Set.Icc (-1 : ℝ) 1) + c) 0 / (1 - c)) =
        gmsm_t0 := by
      have := gmsm_tau4_of_ge hs hsζ hζ (v := rhoS s (rhoN t)) (by
        rw [coe_rhoS hs.le (by linarith), coe_rhoN, le_div_iff₀ (by linarith), gmsm_cc, neg_mul,
          div_mul_cancel₀ _ (by linarith)]
        have : -ζ ≤ min (min (t : ℝ) 0) (-s) := le_min (le_min ht (by linarith)) (by linarith)
        linarith)
      rw [gmsm_tau4_apply] at this
      exact this
    rw [h3, hb]
    simp
  · push Not at ht
    have h1 : gmsm_tPast ζ t = gmsm_tm ζ := by
      apply Subtype.ext
      rw [gmsm_coe_tPast (by linarith) hζ.le, max_eq_right ht.le, gmsm_coe_tm (by linarith) hζ.le]
    rw [h1, gmsm_ga_tm hs hsζ hζ, negHalf_apply, rhoN_of_nonpos _ (by linarith), Gam_apply,
      phiS_of_le hs (by linarith), one_smul, gmsm_recon_apply]
    have hr : ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) = ((t : ℝ) + s) / (1 - s) := by
      rw [coe_rhoS hs.le (by linarith), min_eq_left (by linarith)]
    have hrc : ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ -c := by
      rw [hr, hc, gmsm_cc, div_le_iff₀ (by linarith), neg_mul,
        div_mul_cancel₀ _ (by linarith)]
      linarith
    have h3 : gmsm_P (max ((rhoS s t : Set.Icc (-1 : ℝ) 1) : ℝ) (-c) / c) = tNeg := by
      have := gmsm_tau3_of_le hs hsζ hζ hrc
      rw [gmsm_tau3_apply] at this
      exact this
    have h4 : gmsm_P (min (((rhoS s t) : Set.Icc (-1 : ℝ) 1) + c) 0 / (1 - c)) = rhoS ζ t := by
      apply gmsm_P_eq
      rw [coe_rhoS (by linarith) hζ, min_eq_left ht.le, min_eq_left (by linarith), hr, hc,
        gmsm_cc]
      have h1s : (1 - s) ≠ 0 := by linarith
      have h1z : (1 - ζ) ≠ 0 := by linarith
      have h1c : (1 - s - (ζ - s)) ≠ 0 := by linarith
      field_simp
      ring
    rw [h3, h4, smul_add, smul_smul, smul_smul, gmsm_sqrt_mul hs hsζ hζ, add_assoc]

/-- **The stay event splits at `−ζ`.** -/
lemma gmsm_mem_stay_recon (z : ℝ × ℝ) (a b : PathT) (hb : b gmsm_t0 = 0) :
    gmsm_recon (gmsm_cc s ζ) a b ∈ stayZ z s ↔
      a ∈ K2 ((√(gmsm_cc s ζ))⁻¹ • (√(1 - s))⁻¹ • z) ∧
        b ∈ stayZ (gmsm_ga z s (gmsm_cc s ζ) a (gmsm_tm ζ)) ζ := by
  have hc0 := gmsm_cc_pos hs hsζ hζ
  have hc1 := gmsm_cc_lt_one hs hsζ hζ
  set c := gmsm_cc s ζ with hc
  have hq0 : 0 < √c := Real.sqrt_pos.2 hc0
  have hq1 : 0 < √(1 - c) := Real.sqrt_pos.2 (by linarith)
  have hq2 : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith)
  have hmul := gmsm_sqrt_mul hs hsζ hζ
  rw [← hc] at hmul
  rw [stayZ, stayZ, gmsm_ga_tm hs hsζ hζ, mem_K2, mem_K2, mem_K2]
  -- coordinates
  have hR : ∀ (bb : Burger) (v : Set.Icc (-1 : ℝ) 1), crd bb (gmsm_recon c a b v) =
      √c * crd bb (a (gmsm_tau3 c v)) + √(1 - c) * crd bb (b (gmsm_tau4 c v)) := by
    intro bb v
    rw [gmsm_recon_apply, gmsm_crd_add, gmsm_crd_smul, gmsm_crd_smul]
    rfl
  have hX : ∀ bb : Burger, crd bb ((√(1 - s))⁻¹ • z) = (√(1 - s))⁻¹ * crd bb z := fun bb =>
    gmsm_crd_smul _ _ _
  have hY : ∀ bb : Burger, crd bb ((√c)⁻¹ • (√(1 - s))⁻¹ • z) =
      (√c)⁻¹ * ((√(1 - s))⁻¹ * crd bb z) := fun bb => by
    rw [gmsm_crd_smul, gmsm_crd_smul]
  have hZ : ∀ bb : Burger, crd bb ((√(1 - ζ))⁻¹ • (z + (√(1 - s) * √c) • a tNeg)) =
      (√(1 - c))⁻¹ * ((√(1 - s))⁻¹ * crd bb z + √c * crd bb (a tNeg)) := fun bb => by
    rw [gmsm_crd_smul, gmsm_crd_add, gmsm_crd_smul, ← hmul]
    field_simp
  constructor
  · intro h
    constructor
    · intro u hu bb
      set v : Set.Icc (-1 : ℝ) 1 := gmsm_P (c * u) with hv
      have hcv : (v : ℝ) = c * u := gmsm_coe_P_of (by nlinarith [u.2.1]) (by nlinarith)
      have h3 : gmsm_tau3 c v = u := by
        rw [gmsm_tau3_apply]
        apply gmsm_P_eq
        rw [hcv, max_eq_left (by nlinarith [u.2.1]), mul_div_cancel_left₀ _ hc0.ne']
      have h4 : gmsm_tau4 c v = gmsm_t0 := gmsm_tau4_of_ge hs hsζ hζ (by rw [hcv]; nlinarith [u.2.1])
      have := h v (by rw [hcv]; nlinarith) bb
      rw [hR, h3, h4, hb, gmsm_crd_zero, mul_zero, add_zero, hX] at this
      rw [hY]
      have e : (√c)⁻¹ * ((√(1 - s))⁻¹ * crd bb z) + crd bb (a u) =
          (√c)⁻¹ * ((√(1 - s))⁻¹ * crd bb z + √c * crd bb (a u)) := by
        field_simp
      rw [e]
      exact mul_nonneg (inv_nonneg.2 hq0.le) this
    · intro u hu bb
      set v : Set.Icc (-1 : ℝ) 1 := gmsm_P (-c + (1 - c) * u) with hv
      have hcv : (v : ℝ) = -c + (1 - c) * u := gmsm_coe_P_of (by nlinarith [u.2.1])
        (by nlinarith)
      have h3 : gmsm_tau3 c v = tNeg := gmsm_tau3_of_le hs hsζ hζ (by rw [hcv]; nlinarith)
      have h4 : gmsm_tau4 c v = u := by
        rw [gmsm_tau4_apply]
        apply gmsm_P_eq
        rw [hcv, show -c + (1 - c) * (u : ℝ) + c = (1 - c) * u by ring,
          min_eq_left (by nlinarith), mul_div_cancel_left₀ _ (by linarith)]
      have := h v (by rw [hcv]; nlinarith) bb
      rw [hR, h3, h4, hX] at this
      rw [hZ]
      have e : (√(1 - c))⁻¹ * ((√(1 - s))⁻¹ * crd bb z + √c * crd bb (a tNeg)) + crd bb (b u) =
          (√(1 - c))⁻¹ * ((√(1 - s))⁻¹ * crd bb z + (√c * crd bb (a tNeg) +
            √(1 - c) * crd bb (b u))) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg (inv_nonneg.2 hq1.le) (by linarith)
  · rintro ⟨ha, hb'⟩ v hv bb
    rw [hR, hX]
    by_cases hvc : -c ≤ (v : ℝ)
    · rw [gmsm_tau4_of_ge hs hsζ hζ hvc, hb, gmsm_crd_zero, mul_zero, add_zero]
      have := ha _ (gmsm_coe_tau3_nonpos hs hsζ hζ hv) bb
      rw [hY] at this
      have e : (√(1 - s))⁻¹ * crd bb z + √c * crd bb (a (gmsm_tau3 c v)) =
          √c * ((√c)⁻¹ * ((√(1 - s))⁻¹ * crd bb z) + crd bb (a (gmsm_tau3 c v))) := by
        field_simp
      rw [e]
      exact mul_nonneg hq0.le this
    · push Not at hvc
      rw [gmsm_tau3_of_le hs hsζ hζ hvc.le]
      have := hb' _ (gmsm_coe_tau4_nonpos hs hsζ hζ v) bb
      rw [hZ] at this
      have e : (√(1 - s))⁻¹ * crd bb z + (√c * crd bb (a tNeg) +
          √(1 - c) * crd bb (b (gmsm_tau4 c v))) =
          √(1 - c) * ((√(1 - c))⁻¹ * ((√(1 - s))⁻¹ * crd bb z + √c * crd bb (a tNeg)) +
            crd bb (b (gmsm_tau4 c v))) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg hq1.le this

end split

end PS
end GMS
