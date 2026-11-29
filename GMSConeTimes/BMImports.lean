import GMSConeTimes.Walk

/-!
# Imported facts about Brownian motion

Mathlib does not yet contain the support theorem for Brownian motion. It is stated here as an
explicit hypothesis, in the same way as Shimura's results (`Imported.Shimura43`,
`Imported.Shimura2`), and is used as a premise of the theorems that need it.

* `Imported.BMSupport`: for the limiting process `Z` of Theorem `prop-burger-limit` (a
  two-sided planar Brownian motion with the non-degenerate covariance of eq. `eqn-bm-cov` when
  `p < 1/2`), every continuous path `f` on `[−T, T]` with `f(0) = 0` is in the support of the law
  of `Z|_{[−T,T]}`: `P(‖Z − f‖_∞ < r) > 0` for every `r > 0`.

This is the classical support theorem (e.g. a consequence of the Cameron–Martin theorem, or
elementary for Brownian motion via independent increments).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GMS
namespace Imported

/-- **Support theorem** for the limit `Z` (built from four independent standard Brownian
motions as in `Zlimit`). -/
def BMSupport : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 → ∀ (T : ℝ) (h0 : (0 : ℝ) ∈ Set.Icc (-T) T)
      (f : C(Set.Icc (-T) T, ℝ × ℝ)), f ⟨0, h0⟩ = 0 → ∀ r : ℝ, 0 < r →
      0 < P' {ω | dist (Zlimit B p T ω) f < r}

end Imported
end GMS
