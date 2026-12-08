import GMSConeTimes.ConeLimit4

/-!
# Theorem `thm-cone-limit`, item (4)

**Imported hypothesis `Imported.ConeRegular`**: a.s. the correlated Brownian motion satisfies the
hypotheses H1–H4 of Lemma `prop-cone-conv` (the paper: "the conditions on `Z` of
Proposition `prop-cone-conv` are a.s. satisfied for the correlated Brownian motion"): every weak
cone time is strict with `ṽ = v`, `Z(v_Z(t)) ≠ Z(t)`, `liminf_{t→−∞} U = liminf V = −∞`, and the
running-minimum condition H4 identified in Stage B, required only at cone times `t` (the
version over all `t` is a.s. false; see `ConeReg`).

**`cone_limit_4`**: in any coupling, a.s., for all `n_k → ∞` (strictly increasing) and `F`-times
`i_k` of `X^{n_k}` matched to `m_k = φ(i_k)` with `i_k/n_k → t` and `liminf (i_k − m_k)/n_k > 0`:
`t` is a `π/2`-cone time of `Z`, `m_k/n_k → v_Z(t)`, the direction of the discrete cone time
`(i_k − 1)/n_k` of `Z^{n_k}` agrees with that of `t` for large `k`, and
`u_{Z^{n_k}}((i_k−1)/n_k) → u_Z(t)`. FAITHFULNESS: the paper states the last convergence as
`φ_*(i_k)/n_k → u_Z(t)`; `u_{Zⁿ}((i−1)/n)` equals `φ_*(i)/n` only up to `O(1/n)` (the path crosses
the level between grid points), so we state it with `u_{Zⁿ}`. The paper's condition
`liminf (i_k − φ(i_k)) > 0` is read with the normalization by `n_k` used in Lemma
`prop-cone-conv`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS

/-- The hypotheses H1–H4 of Lemma `prop-cone-conv` for a path `Z`.

H4 (level avoidance) is required **only at cone times `t`**: if `t` is a `π/2`-cone time, `s < t`,
`U(s) = U(t)` and `U ≥ U(t)` on `[s, t]`, then `U < U(t)` somewhere in every left neighbourhood
of `s` (and likewise for `V`). CORRECTION: an earlier version quantified H4 over *all* `t`, which
is a.s. false for Brownian motion (take `s` the argmin of `U` on `[0, 1]` and `t` the first return
of `U` to `U(s)` after time `1`; then `U ≥ U(s)` just left of `s`), so `Imported.ConeRegular` was
false and every result assuming it vacuous. Every use of H4 (Lemma 6.6 of GMS I, i.e.
`uZ_tendsto_left/right`, and `LP.reg_H4`) only needs it at a cone time. -/
def ConeReg (Z : ℝ → ℝ × ℝ) : Prop :=
  (∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2) ∧
  (∀ s, IsConeTime Z s → Z (vZ Z s) ≠ Z s) ∧
  (∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) ∧ (∀ M c : ℝ, ∃ s ≤ c, (Z s).2 < M) ∧
  (∀ t, IsConeTime Z t → ∀ s < t, (Z s).1 = (Z t).1 → (∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) →
    ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).1 < (Z t).1) ∧
  (∀ t, IsConeTime Z t → ∀ s < t, (Z s).2 = (Z t).2 → (∀ r ∈ Icc s t, (Z t).2 ≤ (Z r).2) →
    ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).2 < (Z t).2)

namespace Imported

/-- A.s. path regularity of the correlated Brownian motion (H1–H4 of `prop-cone-conv`, with H4
at cone times only; see `ConeReg`). True for Brownian motion: H1 is strictness of cone times, H2
non-return, H3 recurrence, and H4-at-cone-times level avoidance at cone times. -/
def ConeRegular : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ᵐ ω ∂P', ConeReg (PS.ZB B p ω)

end Imported

namespace PS

open XA FS KR Sheffield.Proved.IS

lemma tendstoLocallyUniformly_comp {F : ℕ → ℝ → ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (h : TendstoLocallyUniformly F f atTop) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    TendstoLocallyUniformly (fun k => F (g k)) f atTop := by
  intro u hu x
  obtain ⟨t, ht, hev⟩ := h u hu x
  exact ⟨t, ht, hg.eventually hev⟩

lemma ae_noflex_all {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := by
  rw [ae_all_iff]
  intro n
  have h := ae_noflex p
  rw [← C.hlaw n] at h
  exact ae_of_ae_map (C.hXm n).aemeasurable h

set_option maxHeartbeats 2000000 in
/-- **Theorem `thm-cone-limit`, item (4)** (conditional on `Imported.ConeRegular`; valid in any
coupling, in particular in that of `cone_limit_13`). -/
theorem cone_limit_4 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (CR : Imported.ConeRegular) (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
      (∀ k, C.Xs (nk k) ω (ik k) = .flex) → (∀ k, IsMatch (C.Xs (nk k) ω) (mk k) (ik k)) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
      IsConeTime (ZB C.B p ω) t ∧
      Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (ZB C.B p ω) t)) ∧
      (IsLeftConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
        IsLeftConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
      (IsRightConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
        IsRightConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
      Tendsto (fun k => uZ (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) atTop
        (𝓝 (uZ (ZB C.B p ω) t)) := by
  filter_upwards [C.hconv, CR C.P C.B C.hB C.hind p hp0 hp, ae_continuous_ZB C.B C.hB p,
    ae_noflex_all C] with ω hconv hreg hZc hnoflex
  intro nk ik mk t δ hmono hF hM ht hδ hgap
  obtain ⟨H1, H2, H3a, H3b, H4a, H4b⟩ := hreg
  set Z := ZB C.B p ω
  have hnk : Tendsto nk atTop atTop := hmono.tendsto_atTop
  -- a shift making all discrete statements valid
  have hbig : ∀ᶠ k in atTop, 8 / δ ≤ (nk k : ℝ) ∧ 1 ≤ nk k :=
    ((tendsto_natCast_atTop_atTop.comp hnk).eventually_ge_atTop _).and (hnk.eventually_ge_atTop 1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hgap.and hbig)
  set n' : ℕ → ℕ := fun k => nk (k + K)
  set i' : ℕ → ℤ := fun k => ik (k + K)
  set m' : ℕ → ℤ := fun k => mk (k + K)
  have hn' : ∀ k, 1 ≤ n' k ∧ δ ≤ ((i' k - m' k : ℤ) : ℝ) / n' k ∧ 8 / δ ≤ (n' k : ℝ) :=
    fun k => by
      obtain ⟨h1, h2, h3⟩ := hK (k + K) (by omega)
      exact ⟨h3, h1, h2⟩
  have hgap2 : ∀ k, 2 ≤ i' k - m' k ∧ δ / 2 ≤ ((i' k - 1 - m' k : ℤ) : ℝ) / n' k := fun k => by
    obtain ⟨h1, h2, h3⟩ := hn' k
    have hn0 : (0 : ℝ) < n' k := by exact_mod_cast h1
    rw [le_div_iff₀ hn0] at h2
    have h4 : 8 ≤ δ * n' k := by rw [div_le_iff₀ hδ] at h3; linarith
    constructor
    · have : (2 : ℝ) ≤ ((i' k - m' k : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    · rw [le_div_iff₀ hn0]; push_cast at h2 ⊢; linarith
  set Zn : ℕ → ℝ → ℝ × ℝ := fun k => Zfull (n' k) (C.Xs (n' k) ω)
  set tn : ℕ → ℝ := fun k => ((i' k - 1 : ℤ) : ℝ) / n' k
  have hdisc : ∀ k, IsConeTime (Zn k) (tn k) ∧ vZ (Zn k) (tn k) = (m' k : ℝ) / n' k := fun k => by
    obtain ⟨b, hb⟩ := (hM (k + K)).2
    obtain ⟨-, b', hb', -⟩ := hM (k + K)
    have h := cone_discrete (hn' k).1 (hnoflex _) (hM (k + K)) (hF (k + K)) hb'
      (by have := (hgap2 k).1; simp only [i', m'] at this; omega)
    exact ⟨h.1, h.2.1⟩
  have hcone : ∀ k, IsConeTime (Zn k) (tn k) := fun k => (hdisc k).1
  have hgapv : ∀ᶠ k in atTop, δ / 4 < tn k - vZ (Zn k) (tn k) := Eventually.of_forall fun k => by
    rw [(hdisc k).2]
    have h := (hgap2 k).2
    have hn0 : (0 : ℝ) < n' k := by exact_mod_cast (hn' k).1
    have e : tn k - (m' k : ℝ) / n' k = ((i' k - 1 - m' k : ℤ) : ℝ) / n' k := by
      simp only [tn]; push_cast; ring
    rw [e]; linarith
  have hn'tend : Tendsto n' atTop atTop := hnk.comp (tendsto_add_atTop_nat K)
  have htn : Tendsto tn atTop (𝓝 t) := by
    have h1 : Tendsto (fun k => (i' k : ℝ) / n' k) atTop (𝓝 t) :=
      ht.comp (tendsto_add_atTop_nat K)
    have h2 : Tendsto (fun k => 1 / (n' k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn'tend
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    simp only [tn]; push_cast; ring
  have hconv' : TendstoLocallyUniformly Zn Z atTop := tendstoLocallyUniformly_comp hconv hn'tend
  have hZnc : ∀ k, Continuous (Zn k) := fun k => continuous_Zfull _ _
  have hδ4 : 0 < δ / 4 := by positivity
  have hct := isConeTime_of_tendsto hZc hconv' hδ4 hcone hgapv htn
  obtain ⟨hv, hl, hr⟩ := vZ_tendsto hZc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3a
  -- shifting back
  have back_ev : ∀ {P : ℕ → Prop}, (∀ᶠ k in atTop, P (k + K)) → ∀ᶠ k in atTop, P k := by
    intro P h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N + K, fun k hk => ?_⟩
    have := hN (k - K) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨hct, ?_, fun hlt => back_ev (hl hlt), fun hrt => back_ev (hr hrt), ?_⟩
  · have := hv
    simp only [fun k => (hdisc k).2] at this
    exact (tendsto_add_atTop_iff_nat K).1 this
  · have hu : Tendsto (fun k => uZ (Zn k) (tn k)) atTop (𝓝 (uZ Z t)) := by
      rcases vZ_boundary hZc hct (by
        obtain ⟨s, hs, hsZ⟩ := H3a ((Z t).1 - 1) t
        refine ⟨s, fun t' ht' => ?_⟩
        by_contra hlt
        push Not at hlt
        have := ht'.2 s ⟨hlt.le, hs⟩
        linarith [this.1]) with h | h
      · exact uZ_tendsto_right hZc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3b (H4b t hct)
          ⟨hct, h.symm⟩
      · exact uZ_tendsto_left hZc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3a (H4a t hct)
          ⟨hct, h.symm⟩
    exact (tendsto_add_atTop_iff_nat K).1 hu

end PS
end GMS
