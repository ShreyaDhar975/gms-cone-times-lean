import Mathlib

/-!
# `π/2`-cone times of planar paths (Definitions `def-cone-time`, `def-strict-cone-time`,
`def-maximal`) and the first part of Lemma `prop-cone-conv`

All statements in this file are deterministic, about functions `Z = (U, V) : ℝ → ℝ × ℝ`.
-/

open Set Filter Topology

noncomputable section

namespace GMS

variable (Z : ℝ → ℝ × ℝ)

/-- `Z(s)` lies in the closed cone `Z(t) + {arg ∈ [0, π/2]}`: `U(s) ≥ U(t)` and `V(s) ≥ V(t)`. -/
def InCone (t s : ℝ) : Prop := (Z t).1 ≤ (Z s).1 ∧ (Z t).2 ≤ (Z s).2

/-- The times `t' < t` with `Z([t', t]) ⊂ Z(t) + {arg ∈ [0, π/2]}` (Definition `def-cone-time`). -/
def coneSet (t : ℝ) : Set ℝ := {t' | t' < t ∧ ∀ s ∈ Icc t' t, InCone Z t s}

/-- `t` is a (weak) `π/2`-cone time for `Z` (Definition `def-cone-time`). -/
def IsConeTime (t : ℝ) : Prop := (coneSet Z t).Nonempty

/-- `v_Z(t)`, the infimum of the times `t'` in Definition `def-cone-time` (the last entrance time
of the cone before `t`).

FAITHFULNESS NOTE: if the set of such `t'` is unbounded below the paper's infimum is `−∞`; Lean's
`sInf` then returns the junk value `0`. For the paths considered in the paper
(`liminf_{t→−∞} U = liminf_{t→−∞} V = −∞`) the set is bounded below. -/
def vZ (t : ℝ) : ℝ := sInf (coneSet Z t)

/-- `t` is a left `π/2`-cone time: `V(t) = V(v_Z(t))` (Definition `def-cone-time`). -/
def IsLeftConeTime (t : ℝ) : Prop := IsConeTime Z t ∧ (Z t).2 = (Z (vZ Z t)).2

/-- `t` is a right `π/2`-cone time: `U(t) = U(v_Z(t))` (Definition `def-cone-time`). -/
def IsRightConeTime (t : ℝ) : Prop := IsConeTime Z t ∧ (Z t).1 = (Z (vZ Z t)).1

/-- The times `t* < t` with `inf_{[t*,t]} U < U(t)` and `inf_{[t*,t]} V < V(t)`. -/
def uSet (t : ℝ) : Set ℝ :=
  {ts | ts < t ∧ (∃ s ∈ Icc ts t, (Z s).1 < (Z t).1) ∧ ∃ s ∈ Icc ts t, (Z s).2 < (Z t).2}

/-- `u_Z(t)`, the supremum of the times `t*` in Definition `def-cone-time`. -/
def uZ (t : ℝ) : ℝ := sSup (uSet Z t)

/-- `t` is a strict `π/2`-cone time (Definition `def-strict-cone-time`). -/
def IsStrictConeTime (t : ℝ) : Prop :=
  ∃ t' < t, ∀ s ∈ Ioo t' t, (Z t).1 < (Z s).1 ∧ (Z t).2 < (Z s).2

/-- A `π/2`-cone time `t` is maximal in `I` (Definition `def-maximal`). -/
def IsMaximalConeTime (I : Set ℝ) (t : ℝ) : Prop :=
  IsConeTime Z t ∧ Icc (vZ Z t) t ⊆ I ∧
    ¬∃ t', IsConeTime Z t' ∧ Icc (vZ Z t') t' ⊆ I ∧ Icc (vZ Z t) t ⊆ Ioo (vZ Z t') t'

variable {Z}

/-- If `t` is a cone time and `v_Z(t) < s₀ ≤ t`, then `Z` stays in the cone on `[s₀, t]`. -/
lemma inCone_of_vZ_lt {t s₀ : ℝ} (ht : IsConeTime Z t) (hs₀ : vZ Z t < s₀) :
    ∀ s ∈ Icc s₀ t, InCone Z t s := by
  have : ∃ t' ∈ coneSet Z t, t' < s₀ := by
    by_cases hb : BddBelow (coneSet Z t)
    · exact exists_lt_of_csInf_lt ht hs₀
    · rw [not_bddBelow_iff] at hb
      obtain ⟨t', ht', hlt⟩ := hb s₀
      exact ⟨t', ht', hlt⟩
  obtain ⟨t', ⟨-, hcone⟩, hlt⟩ := this
  intro s hs
  exact hcone s ⟨hlt.le.trans hs.1, hs.2⟩

/-- **Lemma `prop-cone-conv`, first assertion** (weak form): if `Zⁿ → Z` locally uniformly,
`Z` is continuous, `t_n` is a cone time for `Zⁿ`, `liminf (t_n − v_{Zⁿ}(t_n)) > 0` and
`t_n → t`, then `t` is a (weak) `π/2`-cone time for `Z`. (Under hypothesis 1 of the lemma it is
then a strict cone time.)

The liminf hypothesis is stated as: there is `δ > 0` with `t_n − v_{Zⁿ}(t_n) > δ` eventually. -/
theorem isConeTime_of_tendsto {Zn : ℕ → ℝ → ℝ × ℝ} (hZ : Continuous Z)
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t)) :
    IsConeTime Z t := by
  refine ⟨t - δ / 2, by linarith, fun s hs => ?_⟩
  have hZt : Tendsto (fun n => Zn n (tn n)) atTop (𝓝 (Z t)) :=
    hconv.tendsto_comp hZ.continuousAt ht
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · exact ⟨le_rfl, le_rfl⟩
  have hZs : Tendsto (fun n => Zn n s) atTop (𝓝 (Z s)) :=
    hconv.tendsto_comp hZ.continuousAt tendsto_const_nhds
  -- eventually `s ∈ [t_n − δ, t_n]`, so `Zⁿ(s)` is in the cone of `Zⁿ(t_n)`
  have hev : ∀ᶠ n in atTop, InCone (Zn n) (tn n) s := by
    have h1 : ∀ᶠ n in atTop, s < tn n := ht.eventually (lt_mem_nhds hst)
    have h2 : ∀ᶠ n in atTop, tn n - δ < s := by
      have : t - δ < s := by linarith [hs.1]
      exact ht.eventually (Ioo_mem_nhds (by linarith : t - δ / 2 - δ / 2 < t)
        (by linarith : t < s + δ)) |>.mono fun n hn => by linarith [hn.2]
    filter_upwards [h1, h2, hgap] with n hn1 hn2 hn3
    exact inCone_of_vZ_lt (hcone n) (by linarith) s ⟨hn2.le, hn1.le⟩
  constructor
  · exact le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZt)
      ((continuous_fst.tendsto _).comp hZs) (hev.mono fun n hn => hn.1)
  · exact le_of_tendsto_of_tendsto ((continuous_snd.tendsto _).comp hZt)
      ((continuous_snd.tendsto _).comp hZs) (hev.mono fun n hn => hn.2)

end GMS
