import GMSConeTimes.CorrBM
import GMSConeTimes.Exponents

/-!
# The whitening matrix `A` (eq. `eqn-bm-matrix`) — Stage C1

`A = √(2(1−p)/(1−2p)) · [[1, −p/(1−p)], [0, √(1−2p)/(1−p)]]`, so that if `Z` has the covariances
of eq. `eqn-bm-cov` then `AZ` has identity covariance (per unit time). `A` maps the first
quadrant onto the cone spanned by `A e₁` (argument `0`) and `A e₂` (argument
`π − arctan(√(1−2p)/p)`), i.e. the cone `F_p` of eq. `eqn-F-cone`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section

namespace GMS

/-- The scalar prefactor `√(2(1−p)/(1−2p))`. -/
def kA (p : ℝ) : ℝ := √(2 * (1 - p) / (1 - 2 * p))

/-- The whitening map `A` of eq. `eqn-bm-matrix`. -/
def Amap (p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (kA p * (z.1 - p / (1 - p) * z.2), kA p * (√(1 - 2 * p) / (1 - p) * z.2))

lemma kA_sq {p : ℝ} (hp : p < 1 / 2) : kA p ^ 2 = 2 * (1 - p) / (1 - 2 * p) := by
  unfold kA
  rw [sq_sqrt]
  apply div_nonneg <;> linarith

/-- The covariance form of eq. `eqn-bm-cov` (per unit time), as a quadratic polynomial identity:
if `Var U = Var V = (1−p)/2`, `Cov(U,V) = p/2`, then the coordinates of `A(U, V)` have variances
`1, 1` and covariance `0`. We state it for the bilinear form
`σ((a,b),(c,d)) = (1−p)/2 (ac + bd) + p/2 (ad + bc)`. -/
def sigmaForm (p : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (1 - p) / 2 * (x.1 * y.1 + x.2 * y.2) + p / 2 * (x.1 * y.2 + x.2 * y.1)

/-- The rows of `A` are orthonormal for `σ`: `A σ Aᵀ = I`. -/
theorem Amap_whitens {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    let r₁ : ℝ × ℝ := (kA p, -(kA p * (p / (1 - p))))
    let r₂ : ℝ × ℝ := (0, kA p * (√(1 - 2 * p) / (1 - p)))
    sigmaForm p r₁ r₁ = 1 ∧ sigmaForm p r₂ r₂ = 1 ∧ sigmaForm p r₁ r₂ = 0 := by
  intro r₁ r₂
  have h1p : 0 < 1 - p := by linarith
  have h12 : 0 < 1 - 2 * p := by linarith
  have hk := kA_sq hp
  have hs : √(1 - 2 * p) ^ 2 = 1 - 2 * p := sq_sqrt h12.le
  simp only [sigmaForm, r₁, r₂]
  refine ⟨?_, ?_, ?_⟩
  · have : (1 - p) / 2 * (kA p * kA p + -(kA p * (p / (1 - p))) * -(kA p * (p / (1 - p)))) +
        p / 2 * (kA p * -(kA p * (p / (1 - p))) + -(kA p * (p / (1 - p))) * kA p) =
        kA p ^ 2 * ((1 - 2 * p) / (2 * (1 - p))) := by
      field_simp; ring
    rw [this, hk]; field_simp
  · have : (1 - p) / 2 * (0 * 0 + kA p * (√(1 - 2 * p) / (1 - p)) * (kA p * (√(1 - 2 * p) / (1 - p)))) +
        p / 2 * (0 * (kA p * (√(1 - 2 * p) / (1 - p))) + kA p * (√(1 - 2 * p) / (1 - p)) * 0) =
        kA p ^ 2 * (√(1 - 2 * p) ^ 2 / (2 * (1 - p))) := by
      field_simp; ring
    rw [this, hk, hs]; field_simp
  · field_simp; ring

/-- `A e₁` points along the positive real axis and `A e₂` has argument
`π − arctan(√(1−2p)/p)` (the opening angle of the cone `F_p`, eq. `eqn-F-cone`). -/
theorem Amap_basis_args {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    Complex.arg ⟨(Amap p (1, 0)).1, (Amap p (1, 0)).2⟩ = 0 ∧
      Complex.arg ⟨(Amap p (0, 1)).1, (Amap p (0, 1)).2⟩ = π - coneAngle p := by
  have h1p : 0 < 1 - p := by linarith
  have h12 : 0 < 1 - 2 * p := by linarith
  have hk : 0 < kA p := Real.sqrt_pos.mpr (div_pos (by linarith) h12)
  have hs : 0 < √(1 - 2 * p) := Real.sqrt_pos.mpr h12
  constructor
  · simp only [Amap, mul_zero, sub_zero, mul_one]
    rw [show (⟨kA p, 0⟩ : ℂ) = ((kA p : ℝ) : ℂ) from Complex.ext rfl rfl]
    exact Complex.arg_ofReal_of_nonneg hk.le
  · simp only [Amap, zero_sub, mul_one]
    set w : ℂ := ⟨kA p * -(p / (1 - p)), kA p * (√(1 - 2 * p) / (1 - p))⟩
    have hre : w.re < 0 := by
      show kA p * -(p / (1 - p)) < 0
      have : 0 < p / (1 - p) := div_pos hp0 h1p
      nlinarith
    have him : 0 < w.im := by
      show 0 < kA p * (√(1 - 2 * p) / (1 - p)); positivity
    have hratio : w.im / w.re = -(√(1 - 2 * p) / p) := by
      show kA p * (√(1 - 2 * p) / (1 - p)) / (kA p * -(p / (1 - p))) = _
      field_simp
    have hpos : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him.le
    have hltpi : Complex.arg w < π := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
    have hgt : π / 2 < Complex.arg w := by
      have h := mt Complex.abs_arg_le_pi_div_two_iff.mp (not_le.mpr hre)
      rw [abs_of_nonneg hpos] at h
      exact not_le.mp h
    have htan : Real.tan (Complex.arg w - π) = w.im / w.re := by
      rw [Real.tan_periodic.sub_eq, Complex.tan_arg]
    have harc : Real.arctan (w.im / w.re) = Complex.arg w - π := by
      rw [← htan, Real.arctan_tan] <;> linarith
    rw [hratio, Real.arctan_neg] at harc
    unfold coneAngle
    linarith

end GMS
