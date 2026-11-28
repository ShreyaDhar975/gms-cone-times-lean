import Mathlib

/-!
# The harmonic function of a planar cone — Stage C3(a)

For the cone `K_θ = {z : 0 < arg z < θ}` (`0 < θ ≤ π`) and `α = π/θ`, the function
`h(z) = Im(z^α) = |z|^α sin(α arg z)` is harmonic on `K_θ`, positive on `K_θ`, and vanishes on the
two boundary rays. It is the function behind Shimura's exponent `π/θ`: `h(W_{t∧τ})` is a
martingale for planar Brownian motion `W` killed at the exit time `τ` of `K_θ`.
-/

open Complex Real

noncomputable section

namespace GMS

/-- `h(z) = Im(z^α)`. -/
def coneHarm (α : ℝ) (z : ℂ) : ℝ := (z ^ (α : ℂ)).im

/-- The open cone `K_θ = {z ≠ 0 : 0 < arg z < θ}`. -/
def openCone (θ : ℝ) : Set ℂ := {z | 0 < arg z ∧ arg z < θ}

/-- `h` is harmonic on the slit plane `ℂ ∖ (−∞, 0]`, in particular on every cone `K_θ` with
`θ ≤ π`. -/
theorem coneHarm_harmonicAt (α : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    InnerProductSpace.HarmonicAt (coneHarm α) z := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (α : ℂ)) slitPlane := fun w hw =>
    (differentiableAt_id.cpow_const hw).differentiableWithinAt
  have ha : AnalyticAt ℂ (fun w : ℂ => w ^ (α : ℂ)) z := hd.analyticAt (isOpen_slitPlane.mem_nhds hz)
  exact ha.harmonicAt_im

lemma openCone_subset_slitPlane {θ : ℝ} (hθ : θ ≤ π) : openCone θ ⊆ slitPlane := by
  intro z hz
  rw [mem_slitPlane_iff_arg]
  refine ⟨ne_of_lt (lt_of_lt_of_le hz.2 hθ), fun h0 => ?_⟩
  have h1 := hz.1
  rw [h0, arg_zero] at h1
  exact lt_irrefl _ h1

/-- `h(z) = |z|^α sin(α arg z)` for `z ≠ 0`. -/
theorem coneHarm_eq (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    coneHarm α z = ‖z‖ ^ α * Real.sin (α * arg z) := by
  unfold coneHarm
  rw [cpow_def_of_ne_zero hz, exp_im]
  have hre : (log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
    simp [log_re, Complex.mul_re]
  have him : (log z * (α : ℂ)).im = arg z * α := by
    simp [log_im, Complex.mul_im]
  rw [hre, him, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm (arg z) α]

/-- With `α = π/θ`, `h > 0` on `K_θ`. -/
theorem coneHarm_pos {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : z ∈ openCone θ) :
    0 < coneHarm (π / θ) z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp [openCone] at hz
  rw [coneHarm_eq _ hz0]
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos (div_pos pi_pos hθ) hz.1
  · calc π / θ * arg z < π / θ * θ := mul_lt_mul_of_pos_left hz.2 (div_pos pi_pos hθ)
      _ = π := div_mul_cancel₀ π hθ.ne'

/-- With `α = π/θ`, `h = 0` on the two boundary rays `arg z = 0` and `arg z = θ`. -/
theorem coneHarm_boundary {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : arg z = 0 ∨ arg z = θ) :
    coneHarm (π / θ) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hne : ((π / θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos pi_pos hθ).ne'
    unfold coneHarm
    rw [Complex.zero_cpow hne, Complex.zero_im]
  rw [coneHarm_eq _ hz0]
  rcases hz with h | h
  · simp [h]
  · rw [h, div_mul_cancel₀ π hθ.ne', Real.sin_pi, mul_zero]

/-- Scaling: `h(c z) = c^α h(z)` for `c > 0`. -/
theorem coneHarm_smul (α : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    coneHarm α ((c : ℂ) * z) = c ^ α * coneHarm α z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · by_cases hα : α = 0
    · simp [coneHarm, hα]
    · simp [coneHarm, Complex.zero_cpow (by exact_mod_cast hα : (α : ℂ) ≠ 0)]
  have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') hz0
  rw [coneHarm_eq _ hcz, coneHarm_eq _ hz0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _), arg_real_mul _ hc]
  ring

end GMS
