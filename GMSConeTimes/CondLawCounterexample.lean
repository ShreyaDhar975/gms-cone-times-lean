import Mathlib

/-!
# Lemma `prop-cond-law-conv` is false as stated (counterexample)

**Lemma `prop-cond-law-conv`** (§5). Let `(X_n, Y_n) → (X, Y)` in law, let `{μ_y}` be probability
measures, and let `E_n ∈ σ(Y_n)` with `P(E_n) → 1` be such that for every bounded continuous `f`,
`E(f(X_n) | Y_n) 𝟙_{E_n} → E_{μ_Y}(f)` *in law*. Then `μ_Y` is the regular conditional law of `X`
given `Y`.

The proof uses `E(E(f(X_n)|Y_n) 𝟙_{E_n} g(Y_n)) → E(E_{μ_Y}(f) g(Y))`. This needs the *joint*
convergence of `(E(f(X_n)|Y_n) 𝟙_{E_n}, Y_n)`, which convergence in law of the first coordinate
alone does not give.

**Counterexample** (constant sequences). Let `Y` be uniform on `{−1, 1}`, `X = Y`, `X_n = X`,
`Y_n = Y`, `E_n = Ω`, and `μ_y = δ_{−y}`. Then `E(f(X)|Y) = f(Y)` and `E_{μ_Y}(f) = f(−Y)`,
which have the same law since `Y` is symmetric, so the hypothesis holds (the sequence is constant
and equal in law to the target). But `μ_Y = δ_{−Y}` is not the conditional law of `X = Y` given
`Y`: with `F(x,y) = 𝟙_{x = y}`, `E F(X,Y) = 1` while `E ∫ F(x,Y) dμ_Y(x) = 0`.

**Impact.** In the application (proof of `thm-no-burger-conv`, eq. `eqn-cond-conv`) the
convergence holds under a Skorokhod coupling with `Y_n → Y` a.s., which gives the needed joint
convergence. So the theorem is unaffected; the lemma needs the hypothesis "jointly with `Y_n`".
-/

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

noncomputable section

namespace GMS.CondLaw

/-- The uniform measure on `Bool`. -/
def P : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure P := by
  constructor
  simp only [P, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

/-- `Y = ±1`. -/
def Y (ω : Bool) : ℝ := if ω then 1 else -1

/-- `X = Y`. -/
def X : Bool → ℝ := Y

/-- The proposed kernel `μ_y = δ_{−y}`. -/
def μ (y : ℝ) : Measure ℝ := Measure.dirac (-y)

lemma map_P {β : Type*} [MeasurableSpace β] (g : Bool → β) :
    P.map g = (1 / 2 : ENNReal) • (Measure.dirac (g true) + Measure.dirac (g false)) := by
  have hg : Measurable g := measurable_of_countable g
  rw [P, Measure.map_smul, Measure.map_add _ _ hg, Measure.map_dirac' hg, Measure.map_dirac' hg]
  exact hg.aemeasurable

/-- The hypothesis of Lemma `prop-cond-law-conv` holds (with constant sequences and `E_n = Ω`):
for every bounded continuous `f`, `E(f(X) | Y)` and `E_{μ_Y}(f)` have the same law. -/
theorem hypothesis_holds (f : ℝ →ᵇ ℝ) :
    P.map (P[fun ω => f (X ω) | MeasurableSpace.comap Y inferInstance]) =
      P.map (fun ω => ∫ x, f x ∂(μ (Y ω))) := by
  have hm : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Bool) :=
    (measurable_of_countable Y).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω => f (X ω)) :=
    (f.continuous.measurable.comp (comap_measurable Y)).stronglyMeasurable
  have hint : Integrable (fun ω => f (X ω)) P := Integrable.of_finite
  rw [condExp_of_stronglyMeasurable hm hsm hint, map_P, map_P]
  simp only [X, Y, μ, if_true, Bool.false_eq_true, if_false, integral_dirac, neg_neg]
  rw [add_comm]

/-- The conclusion of Lemma `prop-cond-law-conv` fails: `μ_Y` is not the regular conditional law
of `X` given `Y`, since `E F(X,Y) ≠ E ∫ F(x,Y) dμ_Y(x)` for `F(x,y) = 𝟙_{x = y}`. -/
theorem conclusion_fails :
    ¬ ∀ F : ℝ × ℝ → ℝ, Measurable F → (∃ C, ∀ z, |F z| ≤ C) →
      ∫ ω, F (X ω, Y ω) ∂P = ∫ ω, (∫ x, F (x, Y ω) ∂(μ (Y ω))) ∂P := by
  intro h
  classical
  set F : ℝ × ℝ → ℝ := fun z => if z.1 = z.2 then 1 else 0
  have hF : Measurable F := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_diagonal
  have hb : ∃ C, ∀ z, |F z| ≤ C := ⟨1, fun z => by simp only [F]; split_ifs <;> simp⟩
  have := h F hF hb
  have hl : ∫ ω, F (X ω, Y ω) ∂P = 1 := by
    simp only [F, X, ite_true]
    simp only [integral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hr : ∫ ω, (∫ x, F (x, Y ω) ∂(μ (Y ω))) ∂P = 0 := by
    have : ∀ ω, (∫ x, F (x, Y ω) ∂(μ (Y ω))) = 0 := by
      intro ω
      simp only [μ, integral_dirac, F]
      rw [if_neg]
      cases ω <;> simp [Y] <;> norm_num
    simp [this]
  rw [hl, hr] at this
  exact one_ne_zero this

end GMS.CondLaw
