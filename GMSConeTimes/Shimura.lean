import GMSConeTimes.CorrBM
import GMSConeTimes.Exponents

/-!
# Shimura's cone estimate (imported) and Lemma `prop-bm-cone-asymp` (second part)

**Imported result.** [Shi] = M. Shimura, *Excursions in a cone for two-dimensional Brownian
motion*, J. Math. Kyoto Univ. 25 (1985), Eq. (4.3): for a planar cone `K` of opening
`θ ∈ (0, 2π)` and `z` in the interior of `K`, `t^{π/(2θ)} · P(z + W[0,t] ⊂ K) → c(z) ∈ (0,∞)`
as `t → ∞`, for standard planar Brownian motion `W`. It is not proved here (Mathlib has no
continuous-time optional stopping); it enters only as the explicit hypothesis
`Imported.Shimura43`, never as an axiom. Every theorem depending on it has it as a premise.

FAITHFULNESS NOTES on the imported statement.
* Cones are written as `K_s = {w : s·|w₁| ≤ w₂}`, `s ∈ ℝ`, opening `π − 2 arctan s ∈ (0, 2π)`.
  This is every cone symmetric about the upward vertical axis, which by rotation invariance is no
  loss for [Shi]. The cone is closed; [Shi] uses the open cone. The two survival probabilities
  agree, since Brownian motion a.s. does not touch a boundary ray without crossing it.
* Uniformity in `W`: the probability depends only on the law of `W`, which is unique, so the
  limit is the same for every standard planar Brownian motion on every probability space.
  The statement records this uniformity explicitly, because the identification of laws of
  processes on path space is not available here.
* The paper's `E_δ` uses `δ^{1/2}`; time is restricted to `[0,1]` (forward time).

**Derived here (proved, conditional on `Imported.Shimura43`).** Lemma `prop-bm-cone-asymp`,
second parts of `eqn-bm-cone-asymp` and `eqn-bm-cone-asymp'`: `δ^{−μ} P(E_δ) → c > 0` and
`δ^{−μ'} P(E'_δ) → c' > 0`, hence `P(E_δ) ≍ δ^μ`, `P(E'_δ) ≍ δ^{μ'}`. In the coordinates
`W = (α^{−1/2} B¹(α·), B²)` (`α = 1 − 2p`), `E_δ` is *exactly* the event
`W[0,1] + (0, 2δ^{1/2}) ⊂ K_{√α}` and `E'_δ` is exactly `W[0,1] + (0, 2δ^{1/2}) ⊂ K_{−√α}`,
so no sandwich between cone neighbourhoods is needed; Brownian scaling
(`IsBrownianReal.smul`) turns `[0,1]` into `[0, δ^{−1}]`.
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology

noncomputable section

namespace GMS

/-- The closed cone `K_s = {w : s |w₁| ≤ w₂}`. -/
def slopeCone (s : ℝ) : Set (ℝ × ℝ) := {w | s * |w.1| ≤ w.2}

/-- The opening angle of `K_s`. -/
def slopeConeAngle (s : ℝ) : ℝ := π - 2 * arctan s

/-- A standard planar Brownian motion: two independent standard real Brownian motions. -/
structure IsStdPlanarBM {Ω : Type*} [MeasurableSpace Ω] (W₀ W₁ : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  bm₀ : IsBrownianReal W₀ P
  bm₁ : IsBrownianReal W₁ P
  indep : IndepFun (fun ω t => W₀ t ω) (fun ω t => W₁ t ω) P

/-- `P(z + W[0,t] ⊂ K)`. -/
def stayProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W₀ W₁ : ℝ≥0 → Ω → ℝ)
    (z : ℝ × ℝ) (K : Set (ℝ × ℝ)) (t : ℝ≥0) : ℝ :=
  (P {ω | ∀ u ≤ t, (z.1 + W₀ u ω, z.2 + W₁ u ω) ∈ K}).toReal

namespace Imported

/-- **[Shi, Eq. (4.3)]** (imported, uniform form; see the faithfulness notes above). -/
def Shimura43 : Prop :=
  ∀ s : ℝ, ∀ z : ℝ × ℝ, s * |z.1| < z.2 → ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ t₀ : ℝ≥0,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W₀ W₁ : ℝ≥0 → Ω → ℝ), IsStdPlanarBM W₀ W₁ P → ∀ t ≥ t₀,
        |(t : ℝ) ^ (π / (2 * slopeConeAngle s)) * stayProb P W₀ W₁ z (slopeCone s) t - c| < ε

end Imported

/-! ### Scaling -/

lemma slope_scale {s x y a : ℝ} (ha : 0 < a) :
    s * |x| ≤ y + 2 * a ↔ s * |a⁻¹ * x| ≤ a⁻¹ * y + 2 := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  rw [abs_mul, abs_of_pos hai]
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hai.le
    calc s * (a⁻¹ * |x|) = a⁻¹ * (s * |x|) := by ring
      _ ≤ a⁻¹ * (y + 2 * a) := this
      _ = a⁻¹ * y + 2 := by field_simp
  · intro h
    have := mul_le_mul_of_nonneg_left h ha.le
    calc s * |x| = a * (s * (a⁻¹ * |x|)) := by field_simp
      _ ≤ a * (a⁻¹ * y + 2) := this
      _ = y + 2 * a := by field_simp

/-- Measurability of the scaling map on path space. -/
lemma measurable_scalePath (k : ℝ) (m : ℝ≥0) :
    Measurable (fun (f : ℝ≥0 → ℝ) (v : ℝ≥0) => k * f (m * v)) := by
  refine measurable_pi_iff.mpr (fun v => ?_)
  exact (measurable_pi_apply _).const_mul _

/-- **Brownian scaling + [Shi, (4.3)].** For a standard planar BM `W` and every slope `s`,
`δ^{−π/(2θ_s)} P(∀ u ≤ 1, s|W₀(u)| ≤ W₁(u) + 2δ^{1/2}) → c > 0` as `δ → 0⁺`. -/
theorem stay_scaling (Shi : Imported.Shimura43) (s : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W₀ W₁ : ℝ≥0 → Ω → ℝ)
    (hW : IsStdPlanarBM W₀ W₁ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      |δ ^ (-(π / (2 * slopeConeAngle s))) *
        (P {ω | ∀ u : ℝ≥0, u ≤ 1 → s * |W₀ u ω| ≤ W₁ u ω + 2 * √δ}).toReal - c| < ε := by
  obtain ⟨c, hc, hconv⟩ := Shi s (0, 2) (by simp)
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨t₀, ht₀⟩ := hconv ε hε
  refine ⟨1 / ((t₀ : ℝ) + 1), by positivity, fun δ hδ hδ₀ => ?_⟩
  set d : ℝ≥0 := ⟨δ, hδ.le⟩ with hd
  have hd0 : d ≠ 0 := by intro h; rw [hd] at h; exact hδ.ne' (congrArg NNReal.toReal h)
  have hdR : (d : ℝ) = δ := rfl
  -- the rescaled Brownian motion `V(v) = d^{−1/2} W(d v)`
  set V₀ : ℝ≥0 → Ω → ℝ := fun v ω => (√(d : ℝ))⁻¹ * W₀ (d * v) ω
  set V₁ : ℝ≥0 → Ω → ℝ := fun v ω => (√(d : ℝ))⁻¹ * W₁ (d * v) ω
  have hV : IsStdPlanarBM V₀ V₁ P :=
    ⟨hW.bm₀.smul hd0, hW.bm₁.smul hd0,
      hW.indep.comp (measurable_scalePath _ d) (measurable_scalePath _ d)⟩
  have ht : d⁻¹ ≥ t₀ := by
    have h1 : δ * ((t₀ : ℝ) + 1) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hδ₀; exact hδ₀
    have h2 : (t₀ : ℝ) ≤ δ⁻¹ := by
      have h3 := (lt_div_iff₀ hδ).mpr (by linarith [h1] : ((t₀ : ℝ) + 1) * δ < 1)
      rw [one_div] at h3; linarith
    show t₀ ≤ d⁻¹
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, hdR]; exact h2
  have key := ht₀ Ω P V₀ V₁ hV d⁻¹ ht
  have hsq : 0 < √δ := Real.sqrt_pos.mpr hδ
  -- the two events coincide
  have hset : {ω | ∀ u : ℝ≥0, u ≤ 1 → s * |W₀ u ω| ≤ W₁ u ω + 2 * √δ} =
      {ω | ∀ v ≤ d⁻¹, (((0, 2) : ℝ × ℝ).1 + V₀ v ω, ((0, 2) : ℝ × ℝ).2 + V₁ v ω) ∈
        slopeCone s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, slopeCone, zero_add, V₀, V₁, hdR]
    constructor
    · intro h v hv
      have hu : d * v ≤ 1 := by
        rw [← NNReal.coe_le_coe] at hv ⊢
        rw [NNReal.coe_mul, NNReal.coe_one]
        rw [NNReal.coe_inv] at hv
        calc (d : ℝ) * v ≤ d * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hv d.2
          _ = 1 := mul_inv_cancel₀ (by rw [hdR]; exact hδ.ne')
      have := (slope_scale hsq).mp (h _ hu)
      linarith
    · intro h u hu
      have hv : d⁻¹ * u ≤ d⁻¹ := by
        calc d⁻¹ * u ≤ d⁻¹ * 1 := mul_le_mul_of_nonneg_left hu (by positivity)
          _ = d⁻¹ := mul_one _
      have h' := h _ hv
      rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] at h'
      exact (slope_scale hsq).mpr (by linarith)
  rw [hset]
  have hexp : δ ^ (-(π / (2 * slopeConeAngle s))) =
      ((d⁻¹ : ℝ≥0) : ℝ) ^ (π / (2 * slopeConeAngle s)) := by
    rw [NNReal.coe_inv, hdR, Real.rpow_neg hδ.le, Real.inv_rpow hδ.le]
  rw [hexp]
  unfold stayProb at key
  exact key

/-! ### The event `E_δ` for the correlated Brownian motion `Z` -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- `E_δ` of Lemma `prop-bm-cone-asymp` (forward time `[0,1]`): `U, V ≥ −δ^{1/2}`. -/
def Edelta (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (δ : ℝ) : Set Ω' :=
  {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
    -√δ ≤ (Zlimit B p 1 ω t).1 ∧ -√δ ≤ (Zlimit B p 1 ω t).2}

/-- `E'_δ` of Lemma `prop-bm-cone-asymp`: `U ≥ −δ^{1/2}` or `V ≥ −δ^{1/2}` at each time. -/
def Edelta' (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (δ : ℝ) : Set Ω' :=
  {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
    -√δ ≤ (Zlimit B p 1 ω t).1 ∨ -√δ ≤ (Zlimit B p 1 ω t).2}

/-- The slope `√α`, `α = 1 − 2p`. -/
def slopeP (p : ℝ) : ℝ := √(1 - 2 * p)

lemma coneAngle_eq_two_arctan {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    coneAngle p = 2 * arctan (slopeP p) := by
  have h12 : 0 ≤ 1 - 2 * p := by linarith
  have hs2 : slopeP p ^ 2 = 1 - 2 * p := sq_sqrt h12
  have hlt : slopeP p < 1 := by
    unfold slopeP
    rw [Real.sqrt_lt' one_pos]; linarith
  have hgt : -1 < slopeP p := lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)
  rw [two_mul_arctan hgt hlt, coneAngle]
  congr 1
  rw [hs2]
  unfold slopeP
  field_simp
  ring

lemma coneMu_eq {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    coneMu p = π / (2 * slopeConeAngle (slopeP p)) := by
  rw [coneMu, slopeConeAngle, coneAngle_eq_two_arctan hp0 hp]

lemma coneMu'_eq {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    coneMu' p = π / (2 * slopeConeAngle (-slopeP p)) := by
  rw [coneMu', slopeConeAngle, coneAngle_eq_two_arctan hp0 hp, arctan_neg]
  ring_nf

/-- `W = (α^{−1/2} B¹(α·), B²)`, the standard planar BM underlying `Z` on forward time. -/
def W0 (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : ℝ) : ℝ≥0 → Ω' → ℝ :=
  fun u ω => (√((1 - 2 * p).toNNReal : ℝ))⁻¹ * B 0 ((1 - 2 * p).toNNReal * u) ω

lemma isStdPlanarBM_W (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) {p : ℝ} (hp : p < 1 / 2) :
    IsStdPlanarBM (W0 B p) (B 1) P := by
  have ha : (1 - 2 * p).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith
  refine ⟨(hB 0).smul ha, hB 1, ?_⟩
  exact (hind.indepFun (by decide : (0 : Fin 4) ≠ 1)).comp
    (measurable_scalePath _ _) measurable_id

/-- On the a.s. event where Sheffield's raw limit is continuous, `Z(u) = ((y + x)/2, (y − x)/2)`
with `x = √α W₀(u)`, `y = B²(u)`, for `u ∈ [0,1]`. -/
lemma Zlimit_fwd (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (ω : Ω')
    (hω : Continuous (Sheffield.Proved.BM.bmRaw B (Sheffield.alpha p) 1 ω))
    (t : Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) :
    Zlimit B p 1 ω t =
      ((B 1 (t : ℝ).toNNReal ω + slopeP p * W0 B p (t : ℝ).toNNReal ω) / 2,
        (B 1 (t : ℝ).toNNReal ω - slopeP p * W0 B p (t : ℝ).toNNReal ω) / 2) := by
  have hα : Sheffield.alpha p = 1 - 2 * p := by
    unfold Sheffield.alpha; rw [max_eq_left]; linarith
  have h12 : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hsa : slopeP p * W0 B p (t : ℝ).toNNReal ω = B 0 (Real.toNNReal ((1 - 2 * p) * t)) ω := by
    unfold slopeP W0
    rw [Real.coe_toNNReal _ h12.le, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr h12).ne',
      one_mul, Real.toNNReal_mul h12.le]
  simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw B _ 1 ω hω t, hsa]
  simp [Sheffield.Proved.BM.bmRaw, ht, hα, Lmap]

lemma Edelta_ae_eq (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (δ : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (if σ = 1 then Edelta B p δ else Edelta' B p δ) =ᵐ[P]
      {ω | ∀ u : ℝ≥0, u ≤ 1 → σ * slopeP p * |W0 B p u ω| ≤ B 1 u ω + 2 * √δ} := by
  have hae := Sheffield.Proved.BM.ae_bmRaw_continuous P B hB (Sheffield.alpha p) 1
  have hs0 : 0 ≤ slopeP p := Real.sqrt_nonneg _
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hae] with ω hω
  -- pointwise algebra
  have alg : ∀ x y : ℝ,
      ((if σ = 1 then (-√δ ≤ (y + slopeP p * x) / 2 ∧ -√δ ≤ (y - slopeP p * x) / 2)
        else (-√δ ≤ (y + slopeP p * x) / 2 ∨ -√δ ≤ (y - slopeP p * x) / 2)) ↔
        σ * slopeP p * |x| ≤ y + 2 * √δ) := by
    intro x y
    rcases hσ with rfl | rfl
    · simp only [ite_true]
      have : slopeP p * |x| = |slopeP p * x| := by rw [abs_mul, abs_of_nonneg hs0]
      rw [one_mul, this, abs_le]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        have : 0 ≤ slopeP p * x := mul_nonneg hs0 hx
        constructor
        · rintro (h | h) <;> nlinarith
        · intro h; left; nlinarith
      · rw [abs_of_nonpos hx]
        have : slopeP p * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hx
        constructor
        · rintro (h | h) <;> nlinarith
        · intro h; right; nlinarith
  have hmem : ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
      ((if σ = 1 then (-√δ ≤ (Zlimit B p 1 ω t).1 ∧ -√δ ≤ (Zlimit B p 1 ω t).2)
        else (-√δ ≤ (Zlimit B p 1 ω t).1 ∨ -√δ ≤ (Zlimit B p 1 ω t).2)) ↔
        σ * slopeP p * |W0 B p (t : ℝ).toNNReal ω| ≤ B 1 (t : ℝ).toNNReal ω + 2 * √δ) := by
    intro t ht
    rw [Zlimit_fwd B p hp ω hω t ht]
    exact alg _ _
  have hE : (ω ∈ (if σ = 1 then Edelta B p δ else Edelta' B p δ)) ↔
      ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
        ((if σ = 1 then (-√δ ≤ (Zlimit B p 1 ω t).1 ∧ -√δ ≤ (Zlimit B p 1 ω t).2)
          else (-√δ ≤ (Zlimit B p 1 ω t).1 ∨ -√δ ≤ (Zlimit B p 1 ω t).2))) := by
    by_cases h : σ = 1 <;> simp [h, Edelta, Edelta']
  rw [hE]
  show _ ↔ ∀ u : ℝ≥0, u ≤ 1 → _
  constructor
  · intro h u hu
    have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    have := (hmem ⟨u, by linarith [u.coe_nonneg], hu'⟩ u.2).mp (h _ u.2)
    simpa using this
  · intro h t ht
    refine (hmem t ht).mpr (h _ ?_)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht, NNReal.coe_one]; exact t.2.2

/-- **Lemma `prop-bm-cone-asymp`, second proportionality of `eqn-bm-cone-asymp`**
(conditional on [Shi, (4.3)]): `δ^{−μ} P(E_δ) → c ∈ (0, ∞)` as `δ → 0⁺`. -/
theorem bm_cone_asymp (Shi : Imported.Shimura43) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      |δ ^ (-coneMu p) * (P (Edelta B p δ)).toReal - c| < ε := by
  obtain ⟨c, hc, h⟩ := stay_scaling Shi (slopeP p) P _ _ (isStdPlanarBM_W B hB hind hp)
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, h'⟩ := h ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt => ?_⟩
  have he := measure_congr (Edelta_ae_eq B hB p hp δ 1 (Or.inl rfl))
  simp only [ite_true, one_mul] at he
  rw [he, coneMu_eq hp0 hp]
  exact h' δ hδ hlt

/-- **Lemma `prop-bm-cone-asymp`, second proportionality of `eqn-bm-cone-asymp'`**
(conditional on [Shi, (4.3)]): `δ^{−μ'} P(E'_δ) → c ∈ (0, ∞)` as `δ → 0⁺`. -/
theorem bm_cone_asymp' (Shi : Imported.Shimura43) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      |δ ^ (-coneMu' p) * (P (Edelta' B p δ)).toReal - c| < ε := by
  obtain ⟨c, hc, h⟩ := stay_scaling Shi (-slopeP p) P _ _ (isStdPlanarBM_W B hB hind hp)
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, h'⟩ := h ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt => ?_⟩
  have he := measure_congr (Edelta_ae_eq B hB p hp δ (-1) (Or.inr rfl))
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false, neg_one_mul] at he
  rw [he, coneMu'_eq hp0 hp]
  exact h' δ hδ hlt

/-- From a positive limit to `≍`: if `δ^{−μ} f(δ) → c > 0` then
`(c/2) δ^μ ≤ f(δ) ≤ (3c/2) δ^μ` for all small `δ > 0`. -/
lemma asymp_of_limit {f : ℝ → ℝ} {μ c : ℝ} (hc : 0 < c)
    (h : ∀ ε > 0, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → |δ ^ (-μ) * f δ - c| < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      c / 2 * δ ^ μ ≤ f δ ∧ f δ ≤ 3 * c / 2 * δ ^ μ := by
  obtain ⟨δ₀, hδ₀, h'⟩ := h (c / 2) (by linarith)
  refine ⟨δ₀, hδ₀, fun δ hδ hlt => ?_⟩
  have hb := abs_lt.mp (h' δ hδ hlt)
  have hpos : 0 < δ ^ μ := Real.rpow_pos_of_pos hδ μ
  have hinv : δ ^ (-μ) * δ ^ μ = 1 := by
    rw [Real.rpow_neg hδ.le, inv_mul_cancel₀ hpos.ne']
  have hf : f δ = (δ ^ (-μ) * f δ) * δ ^ μ := by
    rw [mul_comm (δ ^ (-μ)), mul_assoc, hinv, mul_one]
  constructor
  · rw [hf]; exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  · rw [hf]; exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

/-- **Lemma `prop-bm-cone-asymp`** (second proportionalities, `≍` form; conditional on [Shi]):
`P(E_δ) ≍ δ^μ` and `P(E'_δ) ≍ δ^{μ'}` for small `δ > 0`. -/
theorem bm_cone_asymp_asymp (Shi : Imported.Shimura43) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    (∃ c₁ c₂ δ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      c₁ * δ ^ coneMu p ≤ (P (Edelta B p δ)).toReal ∧
        (P (Edelta B p δ)).toReal ≤ c₂ * δ ^ coneMu p) ∧
    (∃ c₁ c₂ δ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      c₁ * δ ^ coneMu' p ≤ (P (Edelta' B p δ)).toReal ∧
        (P (Edelta' B p δ)).toReal ≤ c₂ * δ ^ coneMu' p) := by
  constructor
  · obtain ⟨c, hc, h⟩ := bm_cone_asymp Shi B hB hind p hp0 hp
    obtain ⟨δ₀, hδ₀, h'⟩ := asymp_of_limit hc h
    exact ⟨c / 2, 3 * c / 2, δ₀, by linarith, by linarith, hδ₀, h'⟩
  · obtain ⟨c, hc, h⟩ := bm_cone_asymp' Shi B hB hind p hp0 hp
    obtain ⟨δ₀, hδ₀, h'⟩ := asymp_of_limit hc h
    exact ⟨c / 2, 3 * c / 2, δ₀, by linarith, by linarith, hδ₀, h'⟩

end GMS
