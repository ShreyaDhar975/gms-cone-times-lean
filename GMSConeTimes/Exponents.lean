import SheffieldHamburger.All

/-!
# The cone exponents `μ`, `μ'` (eq. `eqn-cone-exponent`) and the `p ↔ κ` relation (`eqn-p-kappa`)

Paper (GMS, §3, l.5–8): for `p ∈ (0, 1/2)` and `κ ∈ (4, 8)` related by
`p = √(2 + 2cos(8π/κ)) / (2 + √(2 + 2cos(8π/κ)))`,
`μ := π / (2(π − arctan(√(1−2p)/p))) = κ/8` and `μ' := π / (2(π + arctan(√(1−2p)/p))) = κ/(4(κ−2))`.
-/

open Real

noncomputable section

namespace GMS

/-- The parameter `p` as a function of `κ` (eq. `eqn-p-kappa`). -/
def pOfKappa (κ : ℝ) : ℝ := √(2 + 2 * cos (8 * π / κ)) / (2 + √(2 + 2 * cos (8 * π / κ)))

/-- The half-opening angle quantity `arctan(√(1−2p)/p)` appearing in `μ`, `μ'` and the cones
`F_p`, `F_p'` (eqs. `eqn-F-cone`, `eqn-F'-cone`). -/
def coneAngle (p : ℝ) : ℝ := arctan (√(1 - 2 * p) / p)

/-- `μ` (eq. `eqn-cone-exponent`): the `π/2`-cone exponent. -/
def coneMu (p : ℝ) : ℝ := π / (2 * (π - coneAngle p))

/-- `μ'` (eq. `eqn-cone-exponent`): the `3π/2`-cone exponent. -/
def coneMu' (p : ℝ) : ℝ := π / (2 * (π + coneAngle p))

/-- For `κ ∈ (4,8)`, `arctan(√(1−2p)/p) = π − 4π/κ` where `p = pOfKappa κ`. -/
theorem coneAngle_pOfKappa (κ : ℝ) (h4 : 4 < κ) (h8 : κ < 8) :
    coneAngle (pOfKappa κ) = π - 4 * π / κ := by
  have hdms := Sheffield.dms_parameters κ h4 h8.le
  simp only at hdms
  obtain ⟨-, -, ⟨hp0, hp12⟩, hκ8, hratio, -⟩ := hdms
  set p := pOfKappa κ with hpdef
  have hp' : p = √(2 + 2 * cos (8 * π / κ)) / (2 + √(2 + 2 * cos (8 * π / κ))) := rfl
  rw [← hp'] at hp0 hp12 hκ8 hratio
  have hppos : 0 < p := lt_of_le_of_ne hp0 (fun h => by linarith [hκ8.mpr h.symm])
  have hκ0 : 0 < κ := by linarith
  set x := 4 * π / κ with hx
  have hxlo : π / 2 < x := by
    rw [hx, lt_div_iff₀ hκ0]; nlinarith [pi_pos]
  have hxhi : x < π := by
    rw [hx, div_lt_iff₀ hκ0]; nlinarith [pi_pos]
  have h1p : 0 < 1 - p := by linarith
  have hc : cos x = -(p / (1 - p)) := by linarith
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hxhi
  have h12p : 0 ≤ 1 - 2 * p := by linarith
  -- sin x = √(1−2p)/(1−p)
  have hsx : sin x = √(1 - 2 * p) / (1 - p) := by
    have hsq : sin x ^ 2 = (√(1 - 2 * p) / (1 - p)) ^ 2 := by
      rw [div_pow, sq_sqrt h12p, sin_sq, hc]; field_simp; ring
    have hr : 0 ≤ √(1 - 2 * p) / (1 - p) := div_nonneg (sqrt_nonneg _) h1p.le
    nlinarith [sq_nonneg (sin x - √(1 - 2 * p) / (1 - p)),
      sq_nonneg (sin x + √(1 - 2 * p) / (1 - p))]
  have htan : tan (π - x) = √(1 - 2 * p) / p := by
    rw [tan_pi_sub, tan_eq_sin_div_cos, hsx, hc]
    field_simp
  unfold coneAngle
  rw [← htan, arctan_tan] <;> linarith [pi_pos]

/-- **Eq. `eqn-cone-exponent`**: `μ = κ/8` and `μ' = κ/(4(κ−2))` for `κ ∈ (4,8)` and
`p = pOfKappa κ`. -/
theorem coneMu_pOfKappa (κ : ℝ) (h4 : 4 < κ) (h8 : κ < 8) :
    coneMu (pOfKappa κ) = κ / 8 ∧ coneMu' (pOfKappa κ) = κ / (4 * (κ - 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hπ := pi_pos
  unfold coneMu coneMu'
  rw [coneAngle_pOfKappa κ h4 h8]
  constructor
  · rw [show π - (π - 4 * π / κ) = 4 * π / κ by ring]
    field_simp
    norm_num
  · rw [show π + (π - 4 * π / κ) = 2 * π * (κ - 2) / κ by field_simp; ring]
    have : κ - 2 ≠ 0 := by linarith
    field_simp
    ring

end GMS
