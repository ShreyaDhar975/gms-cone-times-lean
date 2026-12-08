import GMSConeTimes.AppFConvB3

/-!
# Appendix A: Theorem `thm-cone-limit-forward`, item (8)

Forward cone-time data are defined by reflection (Definition `def-cone-time-forward`: "a forward
`π/2`-cone time for `Z` is a `π/2`-cone time for the time reversal of `Z`"):
`IsConeTimeB Z t = IsConeTime (reflZ Z) (−t)`, `v̄_Z(t) = vZB Z t = −v_{reflZ Z}(−t)` (the exit time
from the cone), `ū_Z(t) = uZB Z t = −u_{reflZ Z}(−t)`.

* `pre_burger_cone`: a pre-burger time `i` (`X_{i+1}` a burger) gives a forward cone time `i/n` of
  `Zⁿ` (the burger's coordinate increases, the other is constant, on `[i/n, (i+1)/n]`).
* `cone_limit_8`: in any coupling, a.s., for `n_k → ∞` and pre-burger times `i_k` of `X^{n_k}`
  with `i_k/n_k → t` and `v̄_{Z^{n_k}}(i_k/n_k) − i_k/n_k ≥ δ > 0` eventually (the paper's
  `liminf > 0`): `t` is a forward cone time of `Z` and `v̄_{Z^{n_k}}(i_k/n_k) → v̄_Z(t)`,
  `ū_{Z^{n_k}}(i_k/n_k) → ū_Z(t)`. Proof: Lemma `prop-cone-conv` (`isConeTime_of_tendsto`,
  `vZ_tendsto`, `uZ_tendsto_left/right`) for the reflected paths `reflZ Zⁿ → reflZ Z = ZB (Bs B)`,
  with `Imported.ConeRegular` applied to `Bs B`.
FAITHFULNESS: the paper writes `v_{Z^{n_k}}`, `u_{Z^{n_k}}` and `v_Z(t), u_Z(t)` in item (8); for
forward cone times the meaningful (and intended) objects are `v̄`, `ū`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-- `t` is a forward `π/2`-cone time of `Z`. -/
def IsConeTimeB (Z : ℝ → ℝ × ℝ) (t : ℝ) : Prop := IsConeTime (reflZ Z) (-t)

/-- `v̄_Z(t)`: the exit time from the cone after the forward cone time `t`. -/
def vZB (Z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := -vZ (reflZ Z) (-t)

/-- `ū_Z(t)`. -/
def uZB (Z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := -uZ (reflZ Z) (-t)

lemma val_burger_nonneg (b b' : Burger) : 0 ≤ val b (.burger b') := by
  rw [val_burger]; split_ifs <;> norm_num

/-- A pre-burger time gives a forward cone time of `Zⁿ`. -/
lemma pre_burger_cone {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {i : ℤ}
    (hb : (X (i + 1)).isBurger = true) :
    IsConeTimeB (Zfull n X) ((i : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  obtain ⟨b0, hb0⟩ : ∃ b0, X (i + 1) = .burger b0 := by
    rcases h : X (i + 1) with b | b | _
    · exact ⟨b, rfl⟩
    · exact absurd hb (by simp [h, Sym.isBurger])
    · exact absurd hb (by simp [h, Sym.isBurger])
  refine ⟨-(((i + 1 : ℤ) : ℝ) / n), ?_, fun s hs => ?_⟩
  · have : (i : ℝ) / n < ((i + 1 : ℤ) : ℝ) / n := by
      rw [div_lt_div_iff_of_pos_right hn0]; push_cast; linarith
    linarith
  · have key : ∀ c, crd c (Zfull n X ((i : ℝ) / n)) ≤ crd c (Zfull n X (-s)) := by
      intro c
      rw [Zfull_grid hn hX, Zfull_apply hn X hX, KR.crd_smul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (linInterp_crd_ge (k1 := i) (k2 := i + 1)
        (fun k hk1 hk2 => ?_) ?_ ?_) (by positivity)
      · rw [crd_Dint]
        rcases eq_or_lt_of_le hk1 with h | h
        · rw [← h]
        · have hk : k = i + 1 := by omega
          rw [hk]
          have h1 := Sheffield.walk_sub_walk (fun j => val c (Y X j)) (i + 1)
          rw [show i + 1 - 1 = i by ring] at h1
          have h2 : Y X (i + 1) = .burger b0 := by
            rw [Sheffield.Proved.Y_of_ne_flex X (i + 1) (by rw [hb0]; simp)]; exact hb0
          have : dB X c (i + 1) - dB X c i = val c (Y X (i + 1)) := h1
          rw [h2] at this
          have h3 := val_burger_nonneg c b0
          have : (dB X c i : ℤ) ≤ dB X c (i + 1) := by linarith
          exact_mod_cast this
      · have h2 := hs.2
        have h3 : (i : ℝ) / n ≤ -s := by linarith
        rw [div_le_iff₀ hn0] at h3; linarith
      · have := hs.1
        have h1 : -s ≤ ((i + 1 : ℤ) : ℝ) / n := by linarith
        rw [le_div_iff₀ hn0] at h1; push_cast at h1 ⊢; linarith
    have h1 := key .H
    have h2 := key .C
    simp only [reflZ, InCone, neg_neg]
    exact ⟨h1, h2⟩

lemma tendstoLocallyUniformly_reflZ {F : ℕ → ℝ → ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (h : TendstoLocallyUniformly F f atTop) :
    TendstoLocallyUniformly (fun n => reflZ (F n)) (reflZ f) atTop :=
  h.comp (fun s => -s) continuous_neg

variable {p : unitInterval}

set_option maxHeartbeats 2000000 in
/-- **Theorem `thm-cone-limit-forward`, item (8)** (in any coupling; conditional on
`Imported.ConeRegular`). -/
theorem cone_limit_8 (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (CR : Imported.ConeRegular)
    (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∀ (nk : ℕ → ℕ) (ik : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
      (∀ k, (C.Xs (nk k) ω (ik k + 1)).isBurger = true) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ vZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k) -
        (ik k : ℝ) / nk k) →
      IsConeTimeB (ZB C.B p ω) t ∧
      Tendsto (fun k => vZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k)) atTop
        (𝓝 (vZB (ZB C.B p ω) t)) ∧
      Tendsto (fun k => uZB (Zfull (nk k) (C.Xs (nk k) ω)) ((ik k : ℝ) / nk k)) atTop
        (𝓝 (uZB (ZB C.B p ω) t)) := by
  filter_upwards [C.hconv, CR C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p hp0 hp,
    ae_continuous_ZB (Bs C.B) (hB_s C.hB) p, ae_ZB_Bs C.B C.hB p, ae_noflex_all C]
    with ω hconv hreg hZc hrefl hnoflex
  intro nk ik t δ hmono hb ht hδ hgap
  obtain ⟨H1, H2, H3a, H3b, H4a, H4b⟩ := hreg
  set Z' := ZB (Bs C.B) p ω
  have hnk : Tendsto nk atTop atTop := hmono.tendsto_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hgap.and (hnk.eventually_ge_atTop 1))
  set n' : ℕ → ℕ := fun k => nk (k + K)
  set i' : ℕ → ℤ := fun k => ik (k + K)
  set Zn : ℕ → ℝ → ℝ × ℝ := fun k => reflZ (Zfull (n' k) (C.Xs (n' k) ω))
  set tn : ℕ → ℝ := fun k => -((i' k : ℝ) / n' k)
  have hcone : ∀ k, IsConeTime (Zn k) (tn k) := fun k =>
    pre_burger_cone (hK (k + K) (by omega)).2 (hnoflex _) (hb (k + K))
  have hgapv : ∀ᶠ k in atTop, δ / 2 < tn k - vZ (Zn k) (tn k) := Eventually.of_forall fun k => by
    have h := (hK (k + K) (by omega)).1
    simp only [vZB] at h
    simp only [tn, Zn]
    linarith
  have hn'tend : Tendsto n' atTop atTop := hnk.comp (tendsto_add_atTop_nat K)
  have htn : Tendsto tn atTop (𝓝 (-t)) := (ht.comp (tendsto_add_atTop_nat K)).neg
  have hconv' : TendstoLocallyUniformly Zn Z' atTop := by
    have := tendstoLocallyUniformly_reflZ (tendstoLocallyUniformly_comp hconv hn'tend)
    rwa [← hrefl] at this
  have hZnc : ∀ k, Continuous (Zn k) := fun k => continuous_reflZ (continuous_Zfull _ _)
  have hδ2 : 0 < δ / 2 := by positivity
  have hct := isConeTime_of_tendsto hZc hconv' hδ2 hcone hgapv htn
  obtain ⟨hv, -, -⟩ := vZ_tendsto hZc hZnc hconv' hδ2 hcone hgapv htn H1 H2 H3a
  have hu : Tendsto (fun k => uZ (Zn k) (tn k)) atTop (𝓝 (uZ Z' (-t))) := by
    rcases vZ_boundary hZc hct (by
      obtain ⟨s, hs, hsZ⟩ := H3a ((Z' (-t)).1 - 1) (-t)
      refine ⟨s, fun t' ht' => ?_⟩
      by_contra hlt
      push Not at hlt
      have := ht'.2 s ⟨hlt.le, hs⟩
      linarith [this.1]) with h | h
    · exact uZ_tendsto_right hZc hZnc hconv' hδ2 hcone hgapv htn H1 H2 H3b (H4b (-t) hct)
        ⟨hct, h.symm⟩
    · exact uZ_tendsto_left hZc hZnc hconv' hδ2 hcone hgapv htn H1 H2 H3a (H4a (-t) hct)
        ⟨hct, h.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · show IsConeTime (reflZ (ZB C.B p ω)) (-t)
    rw [← hrefl]; exact hct
  · have := hv.neg
    have e : vZB (ZB C.B p ω) t = -vZ Z' (-t) := by simp only [vZB, Z', hrefl]
    rw [e]
    exact (tendsto_add_atTop_iff_nat K).1 (this.congr fun k => rfl)
  · have := hu.neg
    have e : uZB (ZB C.B p ω) t = -uZ Z' (-t) := by simp only [uZB, Z', hrefl]
    rw [e]
    exact (tendsto_add_atTop_iff_nat K).1 (this.congr fun k => rfl)

end AO
end GMS
