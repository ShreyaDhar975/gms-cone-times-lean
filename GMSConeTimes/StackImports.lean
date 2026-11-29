import GMSConeTimes.FRegSub

/-!
# Imported facts for §4.3–4.4: Brownian motion started inside the quadrant

Both statements concern the negative-time half `t ∈ [−1, 0]` of the limit `Z = Zlimit B p 1`
(by `XA.Zlimit_neg` this is a planar Brownian motion with the covariance of eq. `eqn-bm-cov`), and
are stated as explicit hypotheses, like the Shimura imports.

* `Imported.MeanderUniform` (**uniform positivity of the conditioned endpoint**): for every
  `q > 0` there is `δ > 0` such that for every starting point `z` in the open quadrant,
  `P(z + Z stays in the open quadrant on [−1,0] and ends in (δ,∞)²) ≥ (1 − q) P(z + Z stays in
  the closed quadrant)`.
  This is the corrected form of eq. `eqn-delta-inf` in the proof of Lemma `prop-pos-stack`
  (stated there for increments; see `PROGRESS_LOG.md`). It follows from Shimura's Theorem 2
  (the conditional laws converge to the meander as `z → 0`), the half-plane case of the same
  theorem near the two edges, and continuity in `z` elsewhere; the paper uses it in this
  uniform form. Unlike the other imports it is not a textbook statement.
* `Imported.MinCDFCont` (**the running minimum has a continuous law**): for each coordinate `b`,
  `a ↦ P(min_{[−1,0]} Z_b ≥ −a)` is continuous on `ℝ`. (Reflection principle: `−min` is
  distributed as `|N(0, σ²)|`; in particular the value at `a = 0` is `0`.)
-/

open Sheffield MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GMS
namespace Imported

/-- **Uniform positivity of the endpoint of Brownian motion conditioned to stay in the
quadrant**, uniformly in the starting point. -/
def MeanderUniform : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 → ∀ q : ℝ, 0 < q → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 →
        (1 - q) * (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b : Burger,
            0 ≤ XA.crd b z + XA.crd b (Zlimit B p 1 ω t)}).toReal ≤
          (P' {ω | (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b : Burger,
            0 < XA.crd b z + XA.crd b (Zlimit B p 1 ω t)) ∧
            ∀ b : Burger, δ < XA.crd b z + XA.crd b (Zlimit B p 1 ω XA.tNeg)}).toReal

/-- **The running minimum of each coordinate has a continuous distribution function.** -/
def MinCDFCont : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 → ∀ b : Burger,
      Continuous fun a : ℝ => (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
        -a ≤ XA.crd b (Zlimit B p 1 ω t)}).toReal

end Imported
end GMS
