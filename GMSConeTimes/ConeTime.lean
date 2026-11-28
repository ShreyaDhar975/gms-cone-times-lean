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

/-! ### `u_Z` for left cone times -/

/-- The times before `t` at which `U` is strictly below `U(t)`. -/
def belowU (Z : ℝ → ℝ × ℝ) (t : ℝ) : Set ℝ := {s | s < t ∧ (Z s).1 < (Z t).1}

/-- For a left cone time with `U(v_Z(t)) > U(t)`, `V` dips below `V(t)` arbitrarily close before
`v_Z(t)`. -/
lemma exists_V_dip (hZ : Continuous Z) {t : ℝ} (ht : IsConeTime Z t)
    (hb : BddBelow (coneSet Z t)) (hU : (Z t).1 < (Z (vZ Z t)).1) {ts : ℝ}
    (hts : ts < vZ Z t) : ∃ s ∈ Icc ts (vZ Z t), (Z s).2 < (Z t).2 := by
  set v := vZ Z t
  by_contra hno
  push Not at hno
  have hev : ∀ᶠ s in 𝓝 v, (Z t).1 < (Z s).1 :=
    (continuous_fst.comp hZ).continuousAt.eventually (lt_mem_nhds hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r := max ts (v - ε / 2)
  have hrv : r < v := max_lt hts (by linarith)
  have hmem : r ∈ coneSet Z t := by
    refine ⟨hrv.trans (vZ_lt ht hb), fun s hs => ?_⟩
    rcases lt_or_ge s v with hsv | hsv
    · refine ⟨(hball ?_).le, hno s ⟨(le_max_left _ _).trans hs.1, hsv.le⟩⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right ts (v - ε / 2), hs.1]
    · exact inCone_Icc_vZ hZ ht hb s ⟨hsv, hs.2⟩
  have hle : v ≤ r := csInf_le hb hmem
  linarith

/-- For a left cone time with `U(v_Z(t)) > U(t)`, `u_Z(t) = sup {s < t : U(s) < U(t)}`. -/
lemma uZ_eq_sSup_belowU (hZ : Continuous Z) {t : ℝ} (ht : IsConeTime Z t)
    (hb : BddBelow (coneSet Z t)) (hU : (Z t).1 < (Z (vZ Z t)).1)
    (hne : (belowU Z t).Nonempty) : uZ Z t = sSup (belowU Z t) := by
  have hin := inCone_Icc_vZ hZ ht hb
  -- `belowU ⊆ (−∞, v)`
  have hA_lt : ∀ a ∈ belowU Z t, a < vZ Z t := by
    intro a ha
    by_contra h; push Not at h
    exact absurd (hin a ⟨h, ha.1.le⟩).1 (not_le.mpr ha.2)
  have hAbdd : BddAbove (belowU Z t) := ⟨t, fun a ha => ha.1.le⟩
  have hsub1 : belowU Z t ⊆ uSet Z t := by
    intro a ha
    refine ⟨ha.1, ⟨a, ⟨le_rfl, ha.1.le⟩, ha.2⟩, ?_⟩
    obtain ⟨s, hs, hs2⟩ := exists_V_dip hZ ht hb hU (hA_lt a ha)
    exact ⟨s, ⟨hs.1, hs.2.trans (vZ_lt ht hb).le⟩, hs2⟩
  have hub : ∀ x ∈ uSet Z t, x ≤ sSup (belowU Z t) := by
    rintro x ⟨hxt, ⟨s, hs, hsU⟩, -⟩
    exact hs.1.trans (le_csSup hAbdd ⟨lt_of_le_of_ne hs.2 (fun h => by
      rw [h] at hsU; exact lt_irrefl _ hsU), hsU⟩)
  apply le_antisymm
  · exact csSup_le (hne.mono hsub1) hub
  · exact csSup_le_csSup ⟨sSup (belowU Z t), hub⟩ hne hsub1

/-- Convergence of `w_n = sup {s < t_n : Uⁿ(s) < Uⁿ(t_n)}` to `w = sup {s < t : U(s) < U(t)}`,
under the non-degeneracy hypothesis (H4): `U` does not touch the level `U(t)` from above before
`t` without immediately going below it. -/
lemma sSup_belowU_tendsto (hZ : Continuous Z) {Zn : ℕ → ℝ → ℝ × ℝ}
    (hZn : ∀ n, Continuous (Zn n)) (hconv : TendstoLocallyUniformly Zn Z atTop)
    {tn : ℕ → ℝ} {t δ s₀ : ℝ} (hδ : 0 < δ) (ht : Tendsto tn atTop (𝓝 t))
    (hs₀ : s₀ ∈ belowU Z t) (hs₀n : ∀ᶠ n in atTop, s₀ ∈ belowU (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, sSup (belowU (Zn n) (tn n)) ≤ tn n - δ)
    (H4 : ∀ s < t, (Z s).1 = (Z t).1 → (∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) →
      ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).1 < (Z t).1) :
    Tendsto (fun n => sSup (belowU (Zn n) (tn n))) atTop (𝓝 (sSup (belowU Z t))) := by
  have hZt : Tendsto (fun n => Zn n (tn n)) atTop (𝓝 (Z t)) :=
    hconv.tendsto_comp hZ.continuousAt ht
  have hbddA : ∀ n, BddAbove (belowU (Zn n) (tn n)) := fun n => ⟨tn n, fun a ha => ha.1.le⟩
  have hK : ∀ᶠ n in atTop, sSup (belowU (Zn n) (tn n)) ∈ Icc s₀ (t + 1) := by
    filter_upwards [hs₀n, hgap, ht.eventually (Iio_mem_nhds (by linarith : t < t + 1))]
      with n h1 h2 h3
    exact ⟨le_csSup (hbddA n) h1, by have : tn n < t + 1 := h3; linarith⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨u', -, φ, hφ, hlim⟩ := (isCompact_Icc (a := s₀) (b := t + 1)).tendsto_subseq'
    (x := fun k => sSup (belowU (Zn (ns k)) (tn (ns k)))) (hns.eventually hK).frequently
  refine ⟨φ, ?_⟩
  have hw : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  set Zk := fun k => Zn (ns (φ k))
  set tk := fun k => tn (ns (φ k))
  set wk := fun k => sSup (belowU (Zn (ns (φ k))) (tn (ns (φ k))))
  have hconvk := GMS.TendstoLocallyUniformly.comp_tendsto_atTop hconv hw
  have htk : Tendsto tk atTop (𝓝 t) := ht.comp hw
  have hZtk : Tendsto (fun k => Zk k (tk k)) atTop (𝓝 (Z t)) := hZt.comp hw
  have hwk : Tendsto wk atTop (𝓝 u') := hlim
  have hZwk : Tendsto (fun k => Zk k (wk k)) atTop (𝓝 (Z u')) :=
    hconvk.tendsto_comp hZ.continuousAt hwk
  have hu't : u' ≤ t - δ := le_of_tendsto_of_tendsto hwk (htk.sub_const δ)
    ((hw.eventually hgap).mono fun k hk => hk)
  -- (a) `w ≤ u'`
  have ha : sSup (belowU Z t) ≤ u' := by
    refine csSup_le ⟨s₀, hs₀⟩ fun a haA => ?_
    have hZa : Tendsto (fun k => Zk k a) atTop (𝓝 (Z a)) :=
      hconvk.tendsto_comp hZ.continuousAt tendsto_const_nhds
    have hev : ∀ᶠ k in atTop, a ∈ belowU (Zk k) (tk k) :=
      (htk.eventually (lt_mem_nhds haA.1)).and
        (((continuous_fst.tendsto _).comp hZa).eventually_lt
          ((continuous_fst.tendsto _).comp hZtk) haA.2)
    exact ge_of_tendsto hwk (hev.mono fun k hk => le_csSup (hbddA _) hk)
  -- (b) `U ≥ U(t)` on `[u', t]`
  have hb : ∀ r ∈ Icc u' t, (Z t).1 ≤ (Z r).1 := by
    have hclosed : IsClosed {r | (Z t).1 ≤ (Z r).1} :=
      isClosed_le continuous_const (continuous_fst.comp hZ)
    have hIoo : Ioo u' t ⊆ {r | (Z t).1 ≤ (Z r).1} := by
      intro r hr
      have hZr : Tendsto (fun k => Zk k r) atTop (𝓝 (Z r)) :=
        hconvk.tendsto_comp hZ.continuousAt tendsto_const_nhds
      have hev : ∀ᶠ k in atTop, (Zk k (tk k)).1 ≤ (Zk k r).1 := by
        filter_upwards [hwk.eventually (gt_mem_nhds hr.1), htk.eventually (lt_mem_nhds hr.2)]
          with k h1 h2
        by_contra hlt; push Not at hlt
        exact absurd (le_csSup (hbddA _) ⟨h2, hlt⟩) (not_le.mpr h1)
      exact le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZtk)
        ((continuous_fst.tendsto _).comp hZr) hev
    have hut : u' < t := by linarith
    have : Icc u' t ⊆ {r | (Z t).1 ≤ (Z r).1} := by
      rw [← closure_Ioo hut.ne]; exact closure_minimal hIoo hclosed
    exact fun r hr => this hr
  -- (c) `U(u') ≤ U(t)`, from `Uᵏ(w_k) ≤ Uᵏ(t_k)`
  have hc : (Z u').1 ≤ (Z t).1 := by
    have hev : ∀ᶠ k in atTop, (Zk k (wk k)).1 ≤ (Zk k (tk k)).1 := by
      filter_upwards [hw.eventually hs₀n] with k hk
      have hne : (belowU (Zk k) (tk k)).Nonempty := ⟨s₀, hk⟩
      have hcl : IsClosed {r | (Zk k r).1 ≤ (Zk k (tk k)).1} :=
        isClosed_le (continuous_fst.comp (hZn _)) continuous_const
      have hsub : belowU (Zk k) (tk k) ⊆ {r | (Zk k r).1 ≤ (Zk k (tk k)).1} :=
        fun r hr => le_of_lt hr.2
      exact (closure_minimal hsub hcl) (csSup_mem_closure hne (hbddA _))
    exact le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZwk)
      ((continuous_fst.tendsto _).comp hZtk) hev
  have heq : (Z u').1 = (Z t).1 := le_antisymm hc (hb u' ⟨le_rfl, by linarith⟩)
  -- (d) H4 forbids `w < u'`
  have hfinal : u' = sSup (belowU Z t) := by
    by_contra hne
    have hlt : sSup (belowU Z t) < u' := lt_of_le_of_ne ha (Ne.symm hne)
    obtain ⟨r, hr, hrU⟩ := H4 u' (by linarith) heq hb (u' - sSup (belowU Z t)) (by linarith)
    have hrA : r ∈ belowU Z t := ⟨by linarith [hr.2], hrU⟩
    have := le_csSup (⟨t, fun a ha => ha.1.le⟩ : BddAbove (belowU Z t)) hrA
    linarith [hr.1]
  rw [← hfinal]
  exact hlim

/-- **Lemma `prop-cone-conv`, `u_Z` assertion, for left cone times** (repaired). In addition
to the hypotheses of `vZ_tendsto`, assume the non-degeneracy condition (H4) at level `U(t)`.
If `t` is a left `π/2`-cone time for `Z`, then `u_{Zⁿ}(t_n) → u_Z(t)`.

FAITHFULNESS NOTE: (H4) is not among the paper's hypotheses; the paper's proof needs it at the
step "therefore `u = u_Z(t)`" (see `PROGRESS_LOG.md`). It holds a.s. for Brownian motion. The
right-cone-time case is symmetric (swap the coordinates). -/
theorem uZ_tendsto_left (hZ : Continuous Z) {Zn : ℕ → ℝ → ℝ × ℝ} (hZn : ∀ n, Continuous (Zn n))
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t))
    (H1 : ∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2)
    (H2 : ∀ s, IsConeTime Z s → Z (vZ Z s) ≠ Z s)
    (H3 : ∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M)
    (H4 : ∀ s < t, (Z s).1 = (Z t).1 → (∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) →
      ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).1 < (Z t).1)
    (hleft : IsLeftConeTime Z t) :
    Tendsto (fun n => uZ (Zn n) (tn n)) atTop (𝓝 (uZ Z t)) := by
  obtain ⟨hv, hleftn, -⟩ := vZ_tendsto hZ hZn hconv hδ hcone hgap ht H1 H2 H3
  have hZt : Tendsto (fun n => Zn n (tn n)) atTop (𝓝 (Z t)) :=
    hconv.tendsto_comp hZ.continuousAt ht
  have htc : IsConeTime Z t := isConeTime_of_tendsto hZ hconv hδ hcone hgap ht
  obtain ⟨s₀, hs₀t, hs₀U⟩ := H3 ((Z t).1 - 1) (t - 1)
  have hs₀ : s₀ ∈ belowU Z t := ⟨by linarith, by linarith⟩
  have hZs₀ : Tendsto (fun n => Zn n s₀) atTop (𝓝 (Z s₀)) :=
    hconv.tendsto_comp hZ.continuousAt tendsto_const_nhds
  have hs₀n : ∀ᶠ n in atTop, s₀ ∈ belowU (Zn n) (tn n) :=
    (ht.eventually (lt_mem_nhds (by linarith : s₀ < t))).and
      (((continuous_fst.tendsto _).comp hZs₀).eventually_lt
        ((continuous_fst.tendsto _).comp hZt) (by linarith))
  have hbddn : ∀ᶠ n in atTop, BddBelow (coneSet (Zn n) (tn n)) :=
    hs₀n.mono fun n hn => ⟨s₀, fun t' ht' => (lt_of_mem_coneSet_fst hn.1.le hn.2 ht').le⟩
  have hZb : BddBelow (coneSet Z t) :=
    ⟨s₀, fun t' ht' => (lt_of_mem_coneSet_fst hs₀.1.le hs₀.2 ht').le⟩
  -- `U(v_Z(t)) > U(t)` and eventually the same for `Zⁿ`
  have hin := inCone_Icc_vZ hZ htc hZb (vZ Z t) ⟨le_rfl, (vZ_lt htc hZb).le⟩
  have hU : (Z t).1 < (Z (vZ Z t)).1 :=
    lt_of_le_of_ne hin.1 fun h => H2 t htc (Prod.ext h.symm hleft.2.symm)
  have hZv : Tendsto (fun n => Zn n (vZ (Zn n) (tn n))) atTop (𝓝 (Z (vZ Z t))) :=
    hconv.tendsto_comp hZ.continuousAt hv
  have hUn : ∀ᶠ n in atTop, (Zn n (tn n)).1 < (Zn n (vZ (Zn n) (tn n))).1 :=
    ((continuous_fst.tendsto _).comp hZt).eventually_lt ((continuous_fst.tendsto _).comp hZv) hU
  -- identify `u_Z` with the suprema
  have hid : ∀ᶠ n in atTop, uZ (Zn n) (tn n) = sSup (belowU (Zn n) (tn n)) := by
    filter_upwards [hUn, hbddn, hs₀n] with n h1 h2 h3
    exact uZ_eq_sSup_belowU (hZn n) (hcone n) h2 h1 ⟨s₀, h3⟩
  have hidZ : uZ Z t = sSup (belowU Z t) := uZ_eq_sSup_belowU hZ htc hZb hU ⟨s₀, hs₀⟩
  -- `w_n ≤ v_n ≤ t_n − δ`
  have hgapw : ∀ᶠ n in atTop, sSup (belowU (Zn n) (tn n)) ≤ tn n - δ := by
    filter_upwards [hbddn, hs₀n, hgap] with n hb hs hg
    refine csSup_le ⟨s₀, hs⟩ fun a ha => ?_
    have : a < vZ (Zn n) (tn n) := by
      by_contra h; push Not at h
      exact absurd (inCone_Icc_vZ (hZn n) (hcone n) hb a ⟨h, ha.1.le⟩).1 (not_le.mpr ha.2)
    linarith
  rw [hidZ]
  exact (sSup_belowU_tendsto hZ hZn hconv hδ ht hs₀ hs₀n hgapw H4).congr'
    (hid.mono fun n hn => hn.symm)

/-! ### The right-cone-time case, by swapping coordinates -/

lemma coneSet_swap (t : ℝ) : coneSet (fun s => (Z s).swap) t = coneSet Z t := by
  ext t'
  simp only [coneSet, InCone, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  exact and_congr Iff.rfl (forall₂_congr fun _ _ => and_comm)

lemma vZ_swap (t : ℝ) : vZ (fun s => (Z s).swap) t = vZ Z t := by
  unfold vZ; rw [coneSet_swap]

lemma isConeTime_swap (t : ℝ) : IsConeTime (fun s => (Z s).swap) t ↔ IsConeTime Z t := by
  unfold IsConeTime; rw [coneSet_swap]

lemma uZ_swap (t : ℝ) : uZ (fun s => (Z s).swap) t = uZ Z t := by
  unfold uZ
  congr 1
  ext ts
  simp only [uSet, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  exact and_congr Iff.rfl and_comm

/-- **Lemma `prop-cone-conv`, `u_Z` assertion, for right cone times** (repaired; the hypotheses
H3 and H4 are now about the second coordinate `V`). -/
theorem uZ_tendsto_right (hZ : Continuous Z) {Zn : ℕ → ℝ → ℝ × ℝ} (hZn : ∀ n, Continuous (Zn n))
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t))
    (H1 : ∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2)
    (H2 : ∀ s, IsConeTime Z s → Z (vZ Z s) ≠ Z s)
    (H3 : ∀ M c : ℝ, ∃ s ≤ c, (Z s).2 < M)
    (H4 : ∀ s < t, (Z s).2 = (Z t).2 → (∀ r ∈ Icc s t, (Z t).2 ≤ (Z r).2) →
      ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).2 < (Z t).2)
    (hright : IsRightConeTime Z t) :
    Tendsto (fun n => uZ (Zn n) (tn n)) atTop (𝓝 (uZ Z t)) := by
  set Zs : ℝ → ℝ × ℝ := fun s => (Z s).swap
  set Zns : ℕ → ℝ → ℝ × ℝ := fun n s => (Zn n s).swap
  have h := uZ_tendsto_left (Z := Zs) (continuous_swap.comp hZ) (Zn := Zns)
    (fun n => continuous_swap.comp (hZn n))
    (uniformContinuous_swap.comp_tendstoLocallyUniformly hconv) hδ
    (fun n => (isConeTime_swap (Z := Zn n) (tn n)).2 (hcone n))
    (hgap.mono fun n hn => by simpa [Zns, vZ_swap] using hn) ht
    (fun s hs r hr => by
      rw [isConeTime_swap] at hs
      rw [show vZ Zs s = vZ Z s from vZ_swap (Z := Z) s] at hr
      have := H1 s hs r hr
      exact ⟨this.2, this.1⟩)
    (fun s hs => by
      rw [isConeTime_swap] at hs
      intro heq
      apply H2 s hs
      have := congrArg Prod.swap heq
      simpa [Zs, vZ_swap] using this)
    (fun M c => H3 M c) H4
    ⟨(isConeTime_swap (Z := Z) t).2 hright.1, by simpa [Zs, vZ_swap] using hright.2⟩
  simpa [Zs, Zns, uZ_swap] using h

end GMS
