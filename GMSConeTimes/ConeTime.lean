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


/-! ### Boundary behaviour at `v_Z(t)` -/

/-- A point `s < t` strictly below `U(t)` bounds `coneSet Z t` from below. -/
lemma lt_of_mem_coneSet_fst {t s t' : ℝ} (hs : s ≤ t) (hU : (Z s).1 < (Z t).1)
    (ht' : t' ∈ coneSet Z t) : s < t' := by
  by_contra h
  push Not at h
  exact absurd (ht'.2 s ⟨h, hs⟩).1 (not_le.mpr hU)

lemma vZ_lt {t : ℝ} (ht : IsConeTime Z t) (hb : BddBelow (coneSet Z t)) : vZ Z t < t := by
  obtain ⟨t', ht'⟩ := ht
  exact (csInf_le hb ht').trans_lt ht'.1

/-- `Z` is in the cone of `Z(t)` on the closed interval `[v_Z(t), t]`. -/
lemma inCone_Icc_vZ (hZ : Continuous Z) {t : ℝ} (ht : IsConeTime Z t)
    (hb : BddBelow (coneSet Z t)) : ∀ s ∈ Icc (vZ Z t) t, InCone Z t s := by
  have hvt := vZ_lt ht hb
  have hA : IsClosed {s | InCone Z t s} :=
    (isClosed_le continuous_const (continuous_fst.comp hZ)).inter
      (isClosed_le continuous_const (continuous_snd.comp hZ))
  have hIoc : Ioc (vZ Z t) t ⊆ {s | InCone Z t s} := fun s hs =>
    inCone_of_vZ_lt ht hs.1 s ⟨le_rfl, hs.2⟩
  have hcl : Icc (vZ Z t) t ⊆ {s | InCone Z t s} := by
    rw [← closure_Ioc hvt.ne]
    exact closure_minimal hIoc hA
  exact fun s hs => hcl hs

/-- At `v_Z(t)` the path touches one of the two boundary lines of the cone. -/
lemma vZ_boundary (hZ : Continuous Z) {t : ℝ} (ht : IsConeTime Z t)
    (hb : BddBelow (coneSet Z t)) :
    (Z (vZ Z t)).1 = (Z t).1 ∨ (Z (vZ Z t)).2 = (Z t).2 := by
  set v := vZ Z t
  have hin := inCone_Icc_vZ hZ ht hb v ⟨le_rfl, (vZ_lt ht hb).le⟩
  by_contra hne
  push Not at hne
  have h1 : (Z t).1 < (Z v).1 := lt_of_le_of_ne hin.1 (Ne.symm hne.1)
  have h2 : (Z t).2 < (Z v).2 := lt_of_le_of_ne hin.2 (Ne.symm hne.2)
  have hev : ∀ᶠ s in 𝓝 v, (Z t).1 < (Z s).1 ∧ (Z t).2 < (Z s).2 :=
    ((continuous_fst.comp hZ).continuousAt.eventually (lt_mem_nhds h1)).and
      ((continuous_snd.comp hZ).continuousAt.eventually (lt_mem_nhds h2))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : v - ε / 2 ∈ coneSet Z t := by
    refine ⟨by linarith [vZ_lt ht hb], fun s hs => ?_⟩
    rcases lt_or_ge s v with hsv | hsv
    · have := hball (show dist s v < ε by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hs.1])
      exact ⟨this.1.le, this.2.le⟩
    · exact inCone_Icc_vZ hZ ht hb s ⟨hsv, hs.2⟩
  have hle : v ≤ v - ε / 2 := csInf_le hb hmem
  linarith

/-- Locally uniform convergence passes to subsequences. -/
lemma TendstoLocallyUniformly.comp_tendsto_atTop {Zn : ℕ → ℝ → ℝ × ℝ}
    (h : TendstoLocallyUniformly Zn Z atTop) {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    TendstoLocallyUniformly (fun k => Zn (w k)) Z atTop := by
  intro u hu x
  obtain ⟨t, ht, hev⟩ := h u hu x
  exact ⟨t, ht, hw.eventually hev⟩

/-- Core of Lemma `prop-cone-conv`: every limit `v` of the entrance times `v_{Zᵏ}(t_k)` equals
`v_Z(t)`. Hypotheses on `Z`: (H1') `Z` is strictly inside the cone on `(v_Z(s), s)` for every
cone time `s` (implied by the paper's hypothesis 1), and (H2) `Z(v_Z(s)) ≠ Z(s)`. -/
lemma limit_vZ_eq (hZ : Continuous Z) {Zk : ℕ → ℝ → ℝ × ℝ} (hZk : ∀ k, Continuous (Zk k))
    (hconv : TendstoLocallyUniformly Zk Z atTop) {tk : ℕ → ℝ} {t v δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ k, IsConeTime (Zk k) (tk k))
    (hbdd : ∀ᶠ k in atTop, BddBelow (coneSet (Zk k) (tk k)))
    (hgap : ∀ᶠ k in atTop, δ < tk k - vZ (Zk k) (tk k)) (ht : Tendsto tk atTop (𝓝 t))
    (hv : Tendsto (fun k => vZ (Zk k) (tk k)) atTop (𝓝 v))
    (H1 : ∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2)
    (hZb : BddBelow (coneSet Z t)) :
    v = vZ Z t := by
  have hZt : Tendsto (fun k => Zk k (tk k)) atTop (𝓝 (Z t)) :=
    hconv.tendsto_comp hZ.continuousAt ht
  have hZv : Tendsto (fun k => Zk k (vZ (Zk k) (tk k))) atTop (𝓝 (Z v)) :=
    hconv.tendsto_comp hZ.continuousAt hv
  have htc : IsConeTime Z t := isConeTime_of_tendsto hZ hconv hδ hcone hgap ht
  -- `v ≤ t − δ`
  have hvt : v ≤ t - δ := le_of_tendsto_of_tendsto hv (ht.sub_const δ)
    (hgap.mono fun k hk => by linarith)
  -- `Z` is in the cone of `Z(t)` on `[v, t]`
  have hcone_v : ∀ s ∈ Icc v t, InCone Z t s := by
    intro s hs
    have hZs : Tendsto (fun k => Zk k s) atTop (𝓝 (Z s)) :=
      hconv.tendsto_comp hZ.continuousAt tendsto_const_nhds
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · exact ⟨le_rfl, le_rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hvs
    · -- `s = v`: pass to the limit in `InCone (Zᵏ) (t_k) (v_k)`
      have hev : ∀ᶠ k in atTop, InCone (Zk k) (tk k) (vZ (Zk k) (tk k)) := by
        filter_upwards [hbdd] with k hk
        exact inCone_Icc_vZ (hZk k) (hcone k) hk _ ⟨le_rfl, (vZ_lt (hcone k) hk).le⟩
      exact ⟨le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZt)
          ((continuous_fst.tendsto _).comp hZv) (hev.mono fun k hk => hk.1),
        le_of_tendsto_of_tendsto ((continuous_snd.tendsto _).comp hZt)
          ((continuous_snd.tendsto _).comp hZv) (hev.mono fun k hk => hk.2)⟩
    · have hev : ∀ᶠ k in atTop, InCone (Zk k) (tk k) s := by
        filter_upwards [hv.eventually (gt_mem_nhds hvs), ht.eventually (lt_mem_nhds hst)]
          with k h1 h2
        exact inCone_of_vZ_lt (hcone k) h1 s ⟨le_rfl, h2.le⟩
      exact ⟨le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZt)
          ((continuous_fst.tendsto _).comp hZs) (hev.mono fun k hk => hk.1),
        le_of_tendsto_of_tendsto ((continuous_snd.tendsto _).comp hZt)
          ((continuous_snd.tendsto _).comp hZs) (hev.mono fun k hk => hk.2)⟩
  have hvmem : v ∈ coneSet Z t := ⟨by linarith, hcone_v⟩
  have hge : vZ Z t ≤ v := csInf_le hZb hvmem
  by_contra hne
  have hgt : vZ Z t < v := lt_of_le_of_ne hge (Ne.symm hne)
  -- strictly inside the cone at `v`
  have hstrict := H1 t htc v ⟨hgt, by linarith⟩
  -- eventually `Zᵏ(v_k)` is strictly inside the cone of `Zᵏ(t_k)`, contradicting `vZ_boundary`
  have h1 : ∀ᶠ k in atTop, (Zk k (tk k)).1 < (Zk k (vZ (Zk k) (tk k))).1 :=
    ((continuous_fst.tendsto _).comp hZt).eventually_lt ((continuous_fst.tendsto _).comp hZv)
      hstrict.1
  have h2 : ∀ᶠ k in atTop, (Zk k (tk k)).2 < (Zk k (vZ (Zk k) (tk k))).2 :=
    ((continuous_snd.tendsto _).comp hZt).eventually_lt ((continuous_snd.tendsto _).comp hZv)
      hstrict.2
  obtain ⟨k, hk1, hk2, hkb⟩ := (h1.and (h2.and hbdd)).exists
  rcases vZ_boundary (hZk k) (hcone k) hkb with h | h
  · exact absurd h (ne_of_gt hk1)
  · exact absurd h (ne_of_gt hk2)

/-- **Lemma `prop-cone-conv`** (the `v_Z` and direction assertions). Let `Z` be continuous with
(H1') `Z` strictly inside the cone of `Z(s)` on `(v_Z(s), s)` for every cone time `s` (implied by
the paper's hypothesis 1), (H2) no cone time with `Z(v_Z(s)) = Z(s)`, and (H3')
`liminf_{s→−∞} U(s) = −∞`. If `Zⁿ → Z` locally uniformly (each `Zⁿ` continuous), `t_n` is a
cone time for `Zⁿ` with `liminf (t_n − v_{Zⁿ}(t_n)) > 0`, and `t_n → t`, then
`v_{Zⁿ}(t_n) → v_Z(t)`, and `t_n` eventually has the same direction as `t`.

FAITHFULNESS NOTES:
* Only `liminf_{s→−∞} U = −∞` is used (the paper also assumes it for `V`).
* The `u_Z` assertion of the paper's lemma is not included here: its proof has a gap (see
  `PROGRESS_LOG.md`) and it needs an additional non-degeneracy hypothesis. -/
theorem vZ_tendsto (hZ : Continuous Z) {Zn : ℕ → ℝ → ℝ × ℝ} (hZn : ∀ n, Continuous (Zn n))
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t))
    (H1 : ∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2)
    (H2 : ∀ s, IsConeTime Z s → Z (vZ Z s) ≠ Z s)
    (H3 : ∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) :
    Tendsto (fun n => vZ (Zn n) (tn n)) atTop (𝓝 (vZ Z t)) ∧
      (IsLeftConeTime Z t → ∀ᶠ n in atTop, IsLeftConeTime (Zn n) (tn n)) ∧
      (IsRightConeTime Z t → ∀ᶠ n in atTop, IsRightConeTime (Zn n) (tn n)) := by
  have hZt : Tendsto (fun n => Zn n (tn n)) atTop (𝓝 (Z t)) :=
    hconv.tendsto_comp hZ.continuousAt ht
  have htc : IsConeTime Z t := isConeTime_of_tendsto hZ hconv hδ hcone hgap ht
  -- a point `s₀` far to the left with `U(s₀) < U(t) − 1`
  obtain ⟨s₀, hs₀t, hs₀U⟩ := H3 ((Z t).1 - 1) (t - 1)
  have hZs₀ : Tendsto (fun n => Zn n s₀) atTop (𝓝 (Z s₀)) :=
    hconv.tendsto_comp hZ.continuousAt tendsto_const_nhds
  have hlow : ∀ᶠ n in atTop, (Zn n s₀).1 < (Zn n (tn n)).1 ∧ s₀ ≤ tn n := by
    refine (((continuous_fst.tendsto _).comp hZs₀).eventually_lt
      ((continuous_fst.tendsto _).comp hZt) (by linarith)).and ?_
    exact ht.eventually (Ioi_mem_nhds (by linarith : s₀ < t)) |>.mono fun n hn => le_of_lt hn
  have hbdd : ∀ᶠ n in atTop, BddBelow (coneSet (Zn n) (tn n)) := by
    filter_upwards [hlow] with n hn
    exact ⟨s₀, fun t' ht' => (lt_of_mem_coneSet_fst hn.2 hn.1 ht').le⟩
  have hZb : BddBelow (coneSet Z t) :=
    ⟨s₀, fun t' ht' => (lt_of_mem_coneSet_fst (by linarith) (by linarith) ht').le⟩
  have hK : ∀ᶠ n in atTop, vZ (Zn n) (tn n) ∈ Icc s₀ (t + 1) := by
    filter_upwards [hlow, hgap, ht.eventually (Iio_mem_nhds (by linarith : t < t + 1))]
      with n hn hg hlt
    refine ⟨le_csInf (hcone n) fun t' ht' => (lt_of_mem_coneSet_fst hn.2 hn.1 ht').le, ?_⟩
    have : tn n < t + 1 := hlt
    linarith
  -- convergence of `v_{Zⁿ}(t_n)` by the subsequence criterion
  have hv : Tendsto (fun n => vZ (Zn n) (tn n)) atTop (𝓝 (vZ Z t)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := s₀) (b := t + 1)).tendsto_subseq'
      (x := fun k => vZ (Zn (ns k)) (tn (ns k))) (hns.eventually hK).frequently
    have hw : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
    have ha := limit_vZ_eq hZ (fun k => hZn (ns (φ k)))
      (GMS.TendstoLocallyUniformly.comp_tendsto_atTop hconv hw) hδ (fun k => hcone (ns (φ k))) (hw.eventually hbdd)
      (hw.eventually hgap) (ht.comp hw) hlim H1 hZb
    exact ⟨φ, ha ▸ hlim⟩
  refine ⟨hv, ?_, ?_⟩
  · -- left cone time: `U(v_Z(t)) > U(t)`, so eventually `V^n(v_n) = V^n(t_n)`
    rintro ⟨-, hleft⟩
    have hin := inCone_Icc_vZ hZ htc hZb (vZ Z t) ⟨le_rfl, (vZ_lt htc hZb).le⟩
    have hU : (Z t).1 < (Z (vZ Z t)).1 := by
      refine lt_of_le_of_ne hin.1 fun h => H2 t htc ?_
      exact Prod.ext h.symm hleft.symm
    have hZv : Tendsto (fun n => Zn n (vZ (Zn n) (tn n))) atTop (𝓝 (Z (vZ Z t))) :=
      hconv.tendsto_comp hZ.continuousAt hv
    filter_upwards [((continuous_fst.tendsto _).comp hZt).eventually_lt
      ((continuous_fst.tendsto _).comp hZv) hU, hbdd] with n hn hb
    refine ⟨hcone n, ?_⟩
    rcases vZ_boundary (hZn n) (hcone n) hb with h | h
    · exact absurd h (ne_of_gt hn)
    · exact h.symm
  · rintro ⟨-, hright⟩
    have hin := inCone_Icc_vZ hZ htc hZb (vZ Z t) ⟨le_rfl, (vZ_lt htc hZb).le⟩
    have hV : (Z t).2 < (Z (vZ Z t)).2 := by
      refine lt_of_le_of_ne hin.2 fun h => H2 t htc ?_
      exact Prod.ext hright.symm h.symm
    have hZv : Tendsto (fun n => Zn n (vZ (Zn n) (tn n))) atTop (𝓝 (Z (vZ Z t))) :=
      hconv.tendsto_comp hZ.continuousAt hv
    filter_upwards [((continuous_snd.tendsto _).comp hZt).eventually_lt
      ((continuous_snd.tendsto _).comp hZv) hV, hbdd] with n hn hb
    refine ⟨hcone n, ?_⟩
    rcases vZ_boundary (hZn n) (hcone n) hb with h | h
    · exact h.symm
    · exact absurd h (ne_of_gt hn)

end GMS
