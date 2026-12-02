import GMSConeTimes.LoopDefs

/-!
# §2: continuum facts for `thm-loop-limit`

**Imported hypothesis `Imported.LoopRegular`.** These are a.s. properties of the correlated
Brownian motion `Z` that §2.4 uses without proof. Throughout, `σ` is a run start.
1. `runs`: if two root cone times `s < t` have opposite directions, some run start `σ` lies in
   `(s, t]`. Direction changes in the chain of cone intervals around `0` happen only at run
   starts, i.e. the FK loops around a point are discrete.
2. `cover`: Lebesgue-a.e. point of `(v(σ), σ)` lies in `(v(t), t)` for some maximal cone time `t`
   in `(v(σ), σ)` (proofs of `prop-bubble-sum` and of the theorem).
3. `lengths`: distinct maximal cone times in `(v(σ), σ)` have distinct lengths `t − v(t)`. The
   ordering `s_{j,k} − v(s_{j,k}) > s_{j,k+1} − v(s_{j,k+1})` of §1.3 presupposes this.
4. `u_ne_v`: `u(t) ≠ v(σ)` for maximal cone times `t` in `(v(σ), σ)`. This is used to pass the
   classification `u(t) < v(σ)` versus `u(t) ≥ v(σ)` to the limit.

Proved here:
* `bdd_coneSet`;
* `cone_laminar` (two cone intervals are nested or have disjoint interiors);
* `root_nested`;
* `left_or_right` and `not_left_and_right`;
* `start_eq_tau`: every run start is `τ^{0,r}` for a rational `r`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS

namespace Imported

/-- A.s. path properties of the correlated Brownian motion used in §2.4 (see the module
docstring). -/
def LoopRegular : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ᵐ ω ∂P',
      let Z := PS.ZB B p ω
      (∀ s t, LP.RootC Z s → LP.RootC Z t → s < t →
        (IsLeftConeTime Z s ↔ ¬ IsLeftConeTime Z t) → ∃ σ, LP.IsStart Z σ ∧ s < σ ∧ σ ≤ t) ∧
      (∀ σ, LP.IsStart Z σ → ∀ᵐ x ∂(volume.restrict (Ioo (vZ Z σ) σ)),
        ∃ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ x ∈ Ioo (vZ Z t) t) ∧
      (∀ σ, LP.IsStart Z σ → ∀ t t', IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t →
        IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t' → t ≠ t' → t - vZ Z t ≠ t' - vZ Z t') ∧
      (∀ σ, LP.IsStart Z σ → ∀ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t → uZ Z t ≠ vZ Z σ)

end Imported

namespace LP

open PS

variable {Z : ℝ → ℝ × ℝ}

lemma bdd_coneSet (hreg : ConeReg Z) (t : ℝ) : BddBelow (coneSet Z t) := by
  obtain ⟨s, hs, hlt⟩ := hreg.2.2.1 (Z t).1 t
  refine ⟨s, fun t' ht' => ?_⟩
  by_contra h
  push Not at h
  exact absurd (ht'.2 s ⟨h.le, hs⟩).1 (not_le.mpr hlt)

lemma vZ_lt' (hreg : ConeReg Z) {t : ℝ} (ht : IsConeTime Z t) : vZ Z t < t :=
  vZ_lt ht (bdd_coneSet hreg t)

/-- Two cone intervals are nested, or their interiors are disjoint. -/
lemma cone_laminar (hZ : Continuous Z) (hreg : ConeReg Z) {s t : ℝ} (hs : IsConeTime Z s)
    (ht : IsConeTime Z t) :
    (s ≤ vZ Z t ∨ t ≤ vZ Z s) ∨ (vZ Z t ≤ vZ Z s ∧ s ≤ t) ∨ (vZ Z s ≤ vZ Z t ∧ t ≤ s) := by
  -- the crossing configuration `v s < v t < s ≤ t` is impossible
  have cross : ∀ {s t : ℝ}, IsConeTime Z s → IsConeTime Z t → vZ Z s < vZ Z t →
      vZ Z t < s → s ≤ t → False := by
    intro s t hs ht h1 h2 h3
    have hst := (hreg.1 s hs (vZ Z t) ⟨h1, h2⟩)
    have hin := inCone_Icc_vZ hZ ht (bdd_coneSet hreg t) s ⟨h2.le, h3⟩
    rcases vZ_boundary hZ ht (bdd_coneSet hreg t) with e | e
    · linarith [hin.1, hst.1]
    · linarith [hin.2, hst.2]
  rcases le_total s t with hst | hts
  · by_cases h1 : s ≤ vZ Z t
    · exact Or.inl (Or.inl h1)
    · push Not at h1
      by_cases h2 : vZ Z t ≤ vZ Z s
      · exact Or.inr (Or.inl ⟨h2, hst⟩)
      · push Not at h2
        exact (cross hs ht h2 h1 hst).elim
  · by_cases h1 : t ≤ vZ Z s
    · exact Or.inl (Or.inr h1)
    · push Not at h1
      by_cases h2 : vZ Z s ≤ vZ Z t
      · exact Or.inr (Or.inr ⟨h2, hts⟩)
      · push Not at h2
        exact (cross ht hs h2 h1 hts).elim

/-- Distinct cone times have distinct `v` (third part of `Imported.MaximalRegular`). -/
def DistinctV (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s'

/-- Two root cone times are strictly nested. -/
lemma root_nested (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s t : ℝ}
    (hs : RootC Z s) (ht : RootC Z t) (hst : s < t) : vZ Z t < vZ Z s := by
  rcases cone_laminar hZ hreg hs.1 ht.1 with (h | h) | ⟨h1, -⟩ | ⟨-, h2⟩
  · linarith [ht.2.1, hs.2.2]
  · linarith [hs.2.1, ht.2.2]
  · exact lt_of_le_of_ne h1 (fun e => hst.ne (hdv s t hs.1 ht.1 e.symm))
  · linarith

lemma left_or_right (hZ : Continuous Z) (hreg : ConeReg Z) {t : ℝ} (ht : IsConeTime Z t) :
    IsLeftConeTime Z t ∨ IsRightConeTime Z t := by
  rcases vZ_boundary hZ ht (bdd_coneSet hreg t) with e | e
  · exact Or.inr ⟨ht, e.symm⟩
  · exact Or.inl ⟨ht, e.symm⟩

lemma not_left_and_right (hreg : ConeReg Z) {t : ℝ} (hl : IsLeftConeTime Z t)
    (hr : IsRightConeTime Z t) : False :=
  hreg.2.1 t hl.1 (Prod.ext hr.2.symm hl.2.symm)

lemma right_iff_not_left (hZ : Continuous Z) (hreg : ConeReg Z) {t : ℝ} (ht : IsConeTime Z t) :
    IsRightConeTime Z t ↔ ¬ IsLeftConeTime Z t :=
  ⟨fun hr hl => not_left_and_right hreg hl hr, fun h => (left_or_right hZ hreg ht).resolve_left h⟩

/-- `coneR Z r t` with `r > 0` makes `t` a cone time with `v_Z(t) ≤ t − r`. -/
lemma cone_of_coneR (hreg : ConeReg Z) {r t : ℝ} (hr : 0 < r) (h : coneR Z r t) :
    IsConeTime Z t ∧ vZ Z t ≤ t - r := by
  have hmem : t - r ∈ coneSet Z t := ⟨by linarith, h⟩
  exact ⟨⟨_, hmem⟩, csInf_le (bdd_coneSet hreg t) hmem⟩

/-- Cone times are not rational (second part of `Imported.MaximalRegular`, at `0`). -/
def NotZero (Z : ℝ → ℝ × ℝ) : Prop := ∀ s, IsConeTime Z s → s ≠ 0 ∧ vZ Z s ≠ 0

/-- Every run start is `τ^{0,r}` for some rational `r > 0`. -/
lemma start_eq_tau (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) (h0 : NotZero Z)
    {σ : ℝ} (hσ : IsStart Z σ) :
    ∃ r : ℚ, 0 < r ∧ (r : ℝ) < σ - vZ Z σ ∧ tauZ Z 0 r = σ := by
  obtain ⟨hσR, τ, ⟨hτR, hτσ, hpred⟩, -⟩ := hσ
  have hv := root_nested hZ hreg hdv hτR hσR hτσ
  have hlo : max σ (τ - vZ Z τ) < σ - vZ Z σ := max_lt (by linarith [hσR.2.1]) (by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlo
  have hrσ : σ < r := (le_max_left _ _).trans_lt hr1
  have hrτ : τ - vZ Z τ < r := (le_max_right _ _).trans_lt hr1
  have hr0 : (0 : ℝ) < r := by linarith [hσR.2.2]
  refine ⟨r, by exact_mod_cast hr0, hr2, ?_⟩
  have hmem : σ ∈ tauSet Z 0 r := by
    refine ⟨hσR.2.2.le, fun s hs => ?_⟩
    exact inCone_Icc_vZ hZ hσR.1 (bdd_coneSet hreg σ) s ⟨by linarith [hs.1], hs.2⟩
  have hge : ∀ t ∈ tauSet Z 0 r, σ ≤ t := by
    rintro t ⟨ht0, hcone⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨htc, hvt⟩ := cone_of_coneR hreg hr0 hcone
    have htR : RootC Z t := ⟨htc, by linarith, lt_of_le_of_ne ht0 (h0 t htc).1.symm⟩
    have htτ : t ≤ τ := by
      by_contra h; push Not at h; exact absurd (hpred t htR h) (not_le.mpr hlt)
    rcases eq_or_lt_of_le htτ with e | e
    · subst e; linarith
    · have := root_nested hZ hreg hdv htR hτR e
      linarith
  exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) (le_csInf ⟨σ, hmem⟩ hge)

end LP
end GMS
