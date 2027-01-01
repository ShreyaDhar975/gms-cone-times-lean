import GMSConeTimes.MissingMeander

/-!
# Lemma `prop-bm-meander`, existence half: path surgery and the Markov/scaling premise

The existence half of Lemma `prop-bm-meander` (the meander law `M̂` satisfies conditions 1–2)
needs the simple Markov property of Brownian motion at a fixed time, together with Brownian
scaling, at the level of paths. Mathlib and the library do not have either, so it is added
here as a classical premise `Imported.BMMarkovScale`, stated for the library's Brownian motion
`Z = Zlimit B p 1`.

## Path surgery

All maps below only look at the negative-time half `[−1, 0]`. Here `c ∈ (0,1)`.
* `gmsm_scD c w` is `v ↦ c^{−1/2} w(c·v)` for `v ≤ 0`, and the constant `c^{−1/2} w(0)` on
  `[0,1]`. It is `w|_{[−c,0]}`, rescaled to run on `[−1,0]`.
* `gmsm_inc c w` is `v ↦ (1−c)^{−1/2} (w(−c + (1−c)v) − w(−c))` for `v ≤ 0`, and `0` on `[0,1]`.
  It is the increment of `w` after reversed time `c`, rescaled to run on `[−1,0]`.
* `gmsm_recon c a b` is `v ↦ √c a(max(v,−c)/c) + √(1−c) b(min(v+c,0)/(1−c))`. It glues the
  two pieces back together: `gmsm_recon c (gmsm_scD c w) (gmsm_inc c w) = negHalf w` for every
  `w` (`gmsm_recon_scD_inc`).

## The premise

`Imported.BMMarkovScale`: for every `c ∈ (0,1)`, under the law `W` of `Z`, the pair
`(gmsm_scD c w, gmsm_inc c w)` has law `W⁻ ⊗ W⁻`, where `W⁻ = W.map negHalf` is the law of
`Z|_{[−1,0]}`, extended to be constant on `[0,1]`.

**Why it is true (classical).** For `t ≤ 0`, `Z(t) = L(B₂(α(−t)), B₃(−t))` with `B₂, B₃`
independent standard Brownian motions, `α ≥ 0` and `L` linear (`Zlimit`, `bmLimitPath`). So
`r ↦ Z(−r)`, `r ∈ [0,1]`, is a planar Brownian motion with a fixed covariance and
`Z(0) = 0` a.s. Then:
* *independent increments*: `(Z(−c − r) − Z(−c))_{r ∈ [0, 1−c]}` is independent of
  `(Z(−r))_{r ∈ [0,c]}`;
* *stationarity* and *scaling*: the first process, rescaled as `(1−c)^{−1/2} (·)((1−c) r)`, and
  the second, rescaled as `c^{−1/2} (·)(c r)`, each have the law of `(Z(−r))_{r ∈ [0,1]}`.

On `[0,1]` both coordinates of the pair are a.s. `0`, as is `negHalf w` under `W`. The paper
uses this implicitly: "By the Markov property, … the conditional law of `Z|_{[ζ,1]}` given
`Z|_{[0,ζ]}` …", together with Brownian scaling for the time-`ζ` marginal. **Flagged for
review** as a new premise.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Points of `[−1,1]` -/

/-- The projection of `x` into `[−1,1]`. -/
def gmsm_P (x : ℝ) : Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 neg_one_le_one' x

lemma gmsm_coe_P (x : ℝ) : ((gmsm_P x : Set.Icc (-1 : ℝ) 1) : ℝ) = max (-1) (min 1 x) :=
  Set.coe_projIcc _ _ _ _

lemma gmsm_coe_P_of {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    ((gmsm_P x : Set.Icc (-1 : ℝ) 1) : ℝ) = x := by
  rw [gmsm_coe_P, min_eq_right h2, max_eq_right h1]

lemma gmsm_P_eq {x : ℝ} {t : Set.Icc (-1 : ℝ) 1} (h : (t : ℝ) = x) : gmsm_P x = t := by
  apply Subtype.ext
  rw [← h, gmsm_coe_P_of t.2.1 t.2.2]

lemma gmsm_continuous_P : Continuous gmsm_P := continuous_projIcc (h := neg_one_le_one')

/-! ### Time maps -/

/-- `v ↦ c · min(v, 0)`. -/
def gmsm_tau1 (c : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun v => gmsm_P (c * min (v : ℝ) 0),
    gmsm_continuous_P.comp (continuous_const.mul (continuous_subtype_val.min continuous_const))⟩

/-- `v ↦ −c + (1 − c) · min(v, 0)`. -/
def gmsm_tau2 (c : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun v => gmsm_P (-c + (1 - c) * min (v : ℝ) 0),
    gmsm_continuous_P.comp (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.min continuous_const)))⟩

/-- `v ↦ max(v, −c) / c`. -/
def gmsm_tau3 (c : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun v => gmsm_P (max (v : ℝ) (-c) / c),
    gmsm_continuous_P.comp ((continuous_subtype_val.max continuous_const).div_const _)⟩

/-- `v ↦ min(v + c, 0) / (1 − c)`. -/
def gmsm_tau4 (c : ℝ) : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun v => gmsm_P (min ((v : ℝ) + c) 0 / (1 - c)),
    gmsm_continuous_P.comp (((continuous_subtype_val.add continuous_const).min
      continuous_const).div_const _)⟩

lemma gmsm_tau1_apply (c : ℝ) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_tau1 c v = gmsm_P (c * min (v : ℝ) 0) := rfl
lemma gmsm_tau2_apply (c : ℝ) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_tau2 c v = gmsm_P (-c + (1 - c) * min (v : ℝ) 0) := rfl
lemma gmsm_tau3_apply (c : ℝ) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_tau3 c v = gmsm_P (max (v : ℝ) (-c) / c) := rfl
lemma gmsm_tau4_apply (c : ℝ) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_tau4 c v = gmsm_P (min ((v : ℝ) + c) 0 / (1 - c)) := rfl

/-! ### The surgery maps -/

/-- `w|_{[−c,0]}`, rescaled to `[−1,0]`. -/
def gmsm_scD (c : ℝ) (w : PathT) : PathT := (√c)⁻¹ • w.comp (gmsm_tau1 c)

/-- The increment of `w` after reversed time `c`, rescaled to `[−1,0]`. -/
def gmsm_inc (c : ℝ) (w : PathT) : PathT :=
  (√(1 - c))⁻¹ • (w.comp (gmsm_tau2 c) - w.comp (ContinuousMap.const _ (gmsm_P (-c))))

/-- Gluing the two pieces back together. -/
def gmsm_recon (c : ℝ) (a b : PathT) : PathT :=
  √c • a.comp (gmsm_tau3 c) + √(1 - c) • b.comp (gmsm_tau4 c)

lemma gmsm_scD_apply (c : ℝ) (w : PathT) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_scD c w v = (√c)⁻¹ • w (gmsm_P (c * min (v : ℝ) 0)) := rfl

lemma gmsm_inc_apply (c : ℝ) (w : PathT) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_inc c w v = (√(1 - c))⁻¹ • (w (gmsm_P (-c + (1 - c) * min (v : ℝ) 0)) - w (gmsm_P (-c))) :=
  rfl

lemma gmsm_recon_apply (c : ℝ) (a b : PathT) (v : Set.Icc (-1 : ℝ) 1) :
    gmsm_recon c a b v = √c • a (gmsm_P (max (v : ℝ) (-c) / c)) +
      √(1 - c) • b (gmsm_P (min ((v : ℝ) + c) 0 / (1 - c))) := rfl

lemma gmsm_continuous_scD (c : ℝ) : Continuous (gmsm_scD c) := by
  have a : Continuous fun w : PathT => w.comp (gmsm_tau1 c) := ContinuousMap.continuous_precomp _
  exact a.const_smul ((√c)⁻¹)

lemma gmsm_continuous_inc (c : ℝ) : Continuous (gmsm_inc c) := by
  have a : Continuous fun w : PathT =>
      w.comp (gmsm_tau2 c) - w.comp (ContinuousMap.const _ (gmsm_P (-c))) :=
    (ContinuousMap.continuous_precomp _).sub (ContinuousMap.continuous_precomp _)
  exact a.const_smul ((√(1 - c))⁻¹)

lemma gmsm_continuous_recon (c : ℝ) : Continuous fun q : PathT × PathT => gmsm_recon c q.1 q.2 := by
  have a : Continuous fun q : PathT × PathT => q.1.comp (gmsm_tau3 c) :=
    (ContinuousMap.continuous_precomp _).comp continuous_fst
  have b : Continuous fun q : PathT × PathT => q.2.comp (gmsm_tau4 c) :=
    (ContinuousMap.continuous_precomp _).comp continuous_snd
  exact (a.const_smul (√c)).add (b.const_smul (√(1 - c)))

/-- **Reconstruction**: `negHalf w` is recovered from its two pieces. -/
lemma gmsm_recon_scD_inc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (w : PathT) :
    gmsm_recon c (gmsm_scD c w) (gmsm_inc c w) = negHalf w := by
  have hs : √c ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
  have hs' : √(1 - c) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h1c : 0 < 1 - c := by linarith
  ext1 v
  rw [gmsm_recon_apply, gmsm_scD_apply, gmsm_inc_apply, negHalf_apply, smul_smul, smul_smul,
    mul_inv_cancel₀ hs, mul_inv_cancel₀ hs', one_smul, one_smul]
  have v1 := v.2.1
  have v2 := v.2.2
  -- the first time
  have e3 : ((gmsm_P (max (v : ℝ) (-c) / c) : Set.Icc (-1 : ℝ) 1) : ℝ) =
      max (-1) (min 1 (max (v : ℝ) (-c) / c)) := gmsm_coe_P _
  have e4 : ((gmsm_P (min ((v : ℝ) + c) 0 / (1 - c)) : Set.Icc (-1 : ℝ) 1) : ℝ) =
      min ((v : ℝ) + c) 0 / (1 - c) := by
    apply gmsm_coe_P_of
    · rw [le_div_iff₀ h1c]
      have := le_min (show -1 + c ≤ (v : ℝ) + c by linarith) (show -1 + c ≤ 0 by linarith)
      linarith
    · exact (div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) h1c.le).trans zero_le_one
  by_cases hv : -c ≤ (v : ℝ)
  · have hA : gmsm_P (c * min ((gmsm_P (max (v : ℝ) (-c) / c) : Set.Icc (-1 : ℝ) 1) : ℝ) 0) =
        rhoN v := by
      apply gmsm_P_eq
      rw [coe_rhoN, e3, max_eq_left hv]
      rcases le_total (v : ℝ) 0 with h0 | h0
      · have : -1 ≤ (v : ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
        have h' : (v : ℝ) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hc0.le
        rw [min_eq_right (h'.trans zero_le_one), max_eq_right this, min_eq_left h',
          min_eq_left h0]
        field_simp
      · have h' : 0 ≤ (v : ℝ) / c := div_nonneg h0 hc0.le
        have h'' : (0 : ℝ) ≤ max (-1) (min 1 ((v : ℝ) / c)) :=
          (le_min zero_le_one h').trans (le_max_right _ _)
        rw [min_eq_right h0, min_eq_right h'', mul_zero]
    have hB : gmsm_P (-c + (1 - c) *
        min ((gmsm_P (min ((v : ℝ) + c) 0 / (1 - c)) : Set.Icc (-1 : ℝ) 1) : ℝ) 0) =
        gmsm_P (-c) := by
      rw [e4, show min ((v : ℝ) + c) 0 = 0 from min_eq_right (by linarith), zero_div, min_self,
        mul_zero, add_zero]
    rw [hA, hB, sub_self, add_zero]
  · push Not at hv
    have hA : gmsm_P (c * min ((gmsm_P (max (v : ℝ) (-c) / c) : Set.Icc (-1 : ℝ) 1) : ℝ) 0) =
        gmsm_P (-c) := by
      rw [e3, max_eq_right hv.le, neg_div, div_self hc0.ne', min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        max_self, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
      ring_nf
    have hB : gmsm_P (-c + (1 - c) *
        min ((gmsm_P (min ((v : ℝ) + c) 0 / (1 - c)) : Set.Icc (-1 : ℝ) 1) : ℝ) 0) =
        rhoN v := by
      apply gmsm_P_eq
      rw [e4, coe_rhoN, min_eq_left (by linarith : (v : ℝ) + c ≤ 0),
        min_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1c.le),
        min_eq_left (by linarith : (v : ℝ) ≤ 0)]
      field_simp
      ring
    rw [hA, hB]
    abel

end PS

namespace Imported

/-- **Simple Markov property + Brownian scaling at a fixed time, at path level** (classical;
see the module docstring). For `c ∈ (0,1)`, under the law `W` of the Brownian motion
`Z = Zlimit B p 1` of eq. `eqn-bm-cov`, the rescaled piece `Z|_{[−c,0]}` (`gmsm_scD c`) and the
rescaled increment after reversed time `c` (`gmsm_inc c`) are independent, and each has the law
`W.map negHalf` of `Z|_{[−1,0]}`. Used by the paper implicitly ("by the Markov property", and
Brownian scaling) in the proof of Lemma `prop-bm-meander`. **Flagged for review.** -/
def BMMarkovScale : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), (p : ℝ) < 1 / 2 → ∀ c : ℝ, 0 < c → c < 1 →
      (P'.map (Zlimit B p 1)).map (fun w => (GMS.PS.gmsm_scD c w, GMS.PS.gmsm_inc c w)) =
        ((P'.map (Zlimit B p 1)).map GMS.PS.negHalf).prod
          ((P'.map (Zlimit B p 1)).map GMS.PS.negHalf)

end Imported

end GMS
