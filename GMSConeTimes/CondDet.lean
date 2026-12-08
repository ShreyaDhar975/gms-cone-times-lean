import GMSConeTimes.CondDefs

/-!
# Corollary `prop-cone-limit-no-burger`, items (2) and (4): the pathwise arguments

The arguments of `cone_limit_4` and `cone_limit_2` for one realization, with the limit path
`extUp Ẑ` (`= Ẑ` on `(−∞, 0]`, no cone times in `(0, ∞)`) and discrete times `≤ 0`:
* `tendstoLocallyUniformly_extUp`: uniform convergence on every `[−T, 0]` gives local uniform
  convergence of the `extUp` paths on `ℝ`;
* `cond_item4`: item (4) (via `isConeTime_of_tendsto`, `vZ_tendsto`, `uZ_tendsto_left/right`,
  `cone_discrete`, and the congruence lemmas `cone_congr`);
* `tauClose_of_tauValN`: item (3) in the form used by item (2) when `τ̂ < 0`;
* `lower_step_c`, `cond_item2`: item (2) for `I = (α, β)` with `β < 0`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma tendstoLocallyUniformly_extUp {Fn : ℕ → ℝ → ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (h : ∀ T : ℝ, TendstoUniformlyOn Fn f atTop (Icc (-T) 0)) :
    TendstoLocallyUniformly (fun n => extUp (Fn n)) (extUp f) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨m, hm⟩ := hK.isBounded.bddBelow
  have hU := h |m|
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  filter_upwards [hU ε hε] with n hn x hx
  have hmem : min x 0 ∈ Icc (-|m|) 0 :=
    ⟨le_min (by linarith [hm hx, neg_abs_le m]) (by linarith [abs_nonneg m]), min_le_right _ _⟩
  simp only [extUp, dist_add_right]
  exact hn _ hmem

lemma int_nonpos_of_div_neg {x : ℤ} {n : ℕ} (h : (x : ℝ) / n < 0) : x ≤ 0 := by
  by_contra hx
  push Not at hx
  have : (0 : ℝ) ≤ (x : ℝ) / n := div_nonneg (by exact_mod_cast hx.le) (Nat.cast_nonneg _)
  linarith

set_option maxHeartbeats 2000000 in
/-- **Item (4)**, for one realization. -/
theorem cond_item4 {Z : ℝ → ℝ × ℝ} (hZc : Continuous Z) (hreg : ConeReg (extUp Z))
    {X : ℕ → Seq} (hnoflex : ∀ n k, Y (X n) k ≠ .flex)
    (hconv : TendstoLocallyUniformly (fun n => extUp (Zfull n (X n))) (extUp Z) atTop) :
    ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk → (∀ k, ik k ≤ 0) →
      (∀ k, X (nk k) (ik k) = .flex) → (∀ k, IsMatch (X (nk k)) (mk k) (ik k)) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
      IsConeTime (extUp Z) t ∧
      Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (extUp Z) t)) ∧
      (IsLeftConeTime (extUp Z) t → ∀ᶠ k in atTop,
        IsLeftConeTime (Zfull (nk k) (X (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
      (IsRightConeTime (extUp Z) t → ∀ᶠ k in atTop,
        IsRightConeTime (Zfull (nk k) (X (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
      Tendsto (fun k => uZ (Zfull (nk k) (X (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) atTop
        (𝓝 (uZ (extUp Z) t)) := by
  intro nk ik mk t δ hmono hik hF hM ht hδ hgap
  obtain ⟨H1, H2, H3a, H3b, H4a, H4b⟩ := hreg
  set Zx := extUp Z
  have hZxc : Continuous Zx := continuous_extUp hZc
  have hnk : Tendsto nk atTop atTop := hmono.tendsto_atTop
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
  set Zf : ℕ → ℝ → ℝ × ℝ := fun k => Zfull (n' k) (X (n' k))
  set Zn : ℕ → ℝ → ℝ × ℝ := fun k => extUp (Zf k)
  set tn : ℕ → ℝ := fun k => ((i' k - 1 : ℤ) : ℝ) / n' k
  have htn0 : ∀ k, tn k ≤ 0 := fun k => by
    have hn0 : (0 : ℝ) < n' k := by exact_mod_cast (hn' k).1
    have : ((i' k - 1 : ℤ) : ℝ) ≤ 0 := by have := hik (k + K); push_cast; simp only [i']; linarith [
      (show ((ik (k + K) : ℤ) : ℝ) ≤ 0 by exact_mod_cast this)]
    exact div_nonpos_of_nonpos_of_nonneg this hn0.le
  have hagree : ∀ k, ∀ s ≤ max (tn k) 0, Zn k s = Zf k s := fun k s hs => by
    rw [max_eq_right (htn0 k)] at hs
    exact extUp_of_nonpos _ hs
  have hagree' : ∀ k, ∀ s ≤ tn k, Zn k s = Zf k s := fun k s hs =>
    hagree k s (hs.trans (le_max_left _ _))
  have hdisc : ∀ k, IsConeTime (Zn k) (tn k) ∧ vZ (Zn k) (tn k) = (m' k : ℝ) / n' k := fun k => by
    obtain ⟨-, b', hb', -⟩ := hM (k + K)
    have h := cone_discrete (hn' k).1 (hnoflex _) (hM (k + K)) (hF (k + K)) hb'
      (by have := (hgap2 k).1; simp only [i', m'] at this; omega)
    exact ⟨(isConeTime_congr (hagree' k)).2 h.1, (vZ_congr (hagree' k)).trans h.2.1⟩
  have hcone : ∀ k, IsConeTime (Zn k) (tn k) := fun k => (hdisc k).1
  have hgapv : ∀ᶠ k in atTop, δ / 4 < tn k - vZ (Zn k) (tn k) := Eventually.of_forall fun k => by
    rw [(hdisc k).2]
    have h := (hgap2 k).2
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
  have hconv' : TendstoLocallyUniformly Zn Zx atTop := tendstoLocallyUniformly_comp hconv hn'tend
  have hZnc : ∀ k, Continuous (Zn k) := fun k => continuous_extUp (continuous_Zfull _ _)
  have hδ4 : 0 < δ / 4 := by positivity
  have hct := isConeTime_of_tendsto hZxc hconv' hδ4 hcone hgapv htn
  obtain ⟨hv, hl, hr⟩ := vZ_tendsto hZxc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3a
  have back_ev : ∀ {P : ℕ → Prop}, (∀ᶠ k in atTop, P (k + K)) → ∀ᶠ k in atTop, P k := by
    intro P h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N + K, fun k hk => ?_⟩
    have := hN (k - K) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨hct, ?_, fun hlt => back_ev ((hl hlt).mono fun k hk =>
      (isLeftConeTime_congr (hagree k)).1 hk),
    fun hrt => back_ev ((hr hrt).mono fun k hk => (isRightConeTime_congr (hagree k)).1 hk), ?_⟩
  · have := hv
    simp only [fun k => (hdisc k).2] at this
    exact (tendsto_add_atTop_iff_nat K).1 this
  · have hu : Tendsto (fun k => uZ (Zn k) (tn k)) atTop (𝓝 (uZ Zx t)) := by
      rcases vZ_boundary hZxc hct (by
        obtain ⟨s, hs, hsZ⟩ := H3a ((Zx t).1 - 1) t
        refine ⟨s, fun t' ht' => ?_⟩
        by_contra hlt
        push Not at hlt
        have := ht'.2 s ⟨hlt.le, hs⟩
        linarith [this.1]) with h | h
      · exact uZ_tendsto_right hZxc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3b (H4b t hct)
          ⟨hct, h.symm⟩
      · exact uZ_tendsto_left hZxc hZnc hconv' hδ4 hcone hgapv htn H1 H2 H3a (H4a t hct)
          ⟨hct, h.symm⟩
    have hu' : Tendsto (fun k => uZ (Zf k) (tn k)) atTop (𝓝 (uZ Zx t)) :=
      hu.congr fun k => uZ_congr (hagree' k)
    exact (tendsto_add_atTop_iff_nat K).1 hu'

/-- Item (4) for sequences eventually `≤ 0` (cone time and `v`). -/
theorem cond_item4_ev {Z : ℝ → ℝ × ℝ} (hZc : Continuous Z) (hreg : ConeReg (extUp Z))
    {X : ℕ → Seq} (hnoflex : ∀ n k, Y (X n) k ≠ .flex)
    (hconv : TendstoLocallyUniformly (fun n => extUp (Zfull n (X n))) (extUp Z) atTop) :
    ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk → (∀ᶠ k in atTop, ik k ≤ 0) →
      (∀ k, X (nk k) (ik k) = .flex) → (∀ k, IsMatch (X (nk k)) (mk k) (ik k)) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
      IsConeTime (extUp Z) t ∧ Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (extUp Z) t)) := by
  intro nk ik mk t δ hmono hik hF hM ht hδ hgap
  obtain ⟨K, hK⟩ := eventually_atTop.1 hik
  have h := cond_item4 hZc hreg hnoflex hconv (fun k => nk (k + K)) (fun k => ik (k + K))
    (fun k => mk (k + K)) t δ (fun a b hab => hmono (by omega)) (fun k => hK _ (by omega))
    (fun k => hF _) (fun k => hM _) (ht.comp (tendsto_add_atTop_nat K)) hδ
    ((tendsto_add_atTop_nat K).eventually hgap)
  exact ⟨h.1, (tendsto_add_atTop_iff_nat K).1 h.2.1⟩

/-- Item (3) gives `tauClose` when the limit is negative. -/
lemma tauClose_of_tauValN {X : ℕ → Seq} {a r τ : ℝ} (hτ : τ < 0)
    (h : Tendsto (fun n => tauValN n (X n) a r) atTop (𝓝 τ)) :
    ∀ η > 0, ∀ᶠ n in atTop, tauClose n (X n) a r τ η := by
  intro η hη
  filter_upwards [(Metric.tendsto_nhds.1 h) (min η (-τ / 2)) (lt_min hη (by linarith))] with n hn
  rw [Real.dist_eq] at hn
  classical
  by_cases hex : ∃ i, IsLeast (Iset n (X n) a r) i ∧ i ≤ 0
  · obtain ⟨i, hi, hi0⟩ := hex
    rw [tauValN_eq hi hi0] at hn
    exact ⟨i, hi, hn.le.trans (min_le_left _ _)⟩
  · exfalso
    rw [tauValN_eq_zero hex, zero_sub, abs_neg, abs_of_neg hτ] at hn
    have := min_le_right η (-τ / 2)
    linarith

set_option maxHeartbeats 2000000 in
/-- **Step 1** of item (2) for the conditioned words (`β ≤ 0`). -/
lemma lower_step_c {Z : ℝ → ℝ × ℝ} {X : ℕ → Seq} {α a β r ε : ℝ} (hβ : β ≤ 0)
    (hmatch : ∀ n i, X n i = .flex → ∃ m, phi (X n) i = some m ∧ IsMatch (X n) m i)
    (h3 : ∀ η > 0, ∀ᶠ n in atTop, tauClose n (X n) a r (tauZ Z a r) η)
    (h4 : ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t' δ : ℝ), StrictMono nk →
      (∀ᶠ k in atTop, ik k ≤ 0) →
      (∀ k, X (nk k) (ik k) = .flex) → (∀ k, IsMatch (X (nk k)) (mk k) (ik k)) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t') → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
      Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ Z t')))
    (hr : 0 < r) (hε : 0 < ε)
    (hb1 : α < vZ Z (tauZ Z a r) - ε) (hb2 : vZ Z (tauZ Z a r) + ε < a)
    (hb3 : a < tauZ Z a r - ε) (hb4 : tauZ Z a r + ε < β) :
    ∀ᶠ n in atTop, ∃ m i, IsMaxFT n (X n) α β m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i ∧
      tauZ Z a r - ε ≤ (i : ℝ) / n ∧ (m : ℝ) / n ≤ vZ Z (tauZ Z a r) + ε ∧
      r * n - 1 ≤ ((i - m : ℤ) : ℝ) := by
  classical
  set τ' := tauZ Z a r
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h3 1 one_pos)
  set ιf : ℕ → ℤ := fun n => if h : ∃ i, IsLeast (Iset n (X n) a r) i then h.choose else 0
  have hιf : ∀ n, N0 ≤ n → IsLeast (Iset n (X n) a r) (ιf n) := fun n hn => by
    have hex : ∃ i, IsLeast (Iset n (X n) a r) i := by
      obtain ⟨i, hi, -⟩ := hN0 n hn; exact ⟨i, hi⟩
    simp only [ιf, dif_pos hex]; exact hex.choose_spec
  set mf : ℕ → ℤ := fun n => if h : ∃ m, phi (X n) (ιf n) = some m then h.choose else 0
  have hmf : ∀ n, N0 ≤ n → phi (X n) (ιf n) = some (mf n) ∧ IsMatch (X n) (mf n) (ιf n) ∧
      r * n - 1 ≤ ((ιf n - mf n : ℤ) : ℝ) := fun n hn => by
    obtain ⟨-, hF, m, hm, hrm⟩ := (hιf n hn).1
    have hex : ∃ m, phi (X n) (ιf n) = some m := ⟨m, hm⟩
    have e : mf n = m := by
      simp only [mf, dif_pos hex]
      exact (Option.some_inj.1 (hm.symm.trans hex.choose_spec)).symm
    obtain ⟨m', hm', hM⟩ := hmatch n _ hF
    rw [hm] at hm'; cases hm'
    rw [e]; exact ⟨hm, hM, hrm⟩
  have hι : Tendsto (fun n => (ιf n : ℝ) / n) atTop (𝓝 τ') := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h3 (η / 2) (by positivity)).and
      (eventually_ge_atTop N0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨i, hi, hc⟩, hn0⟩ := hN n hn
    rw [(hιf n hn0).unique hi, Real.dist_eq]
    linarith
  set nk : ℕ → ℕ := fun k => k + N0
  have hmono : StrictMono nk := fun a b h => by simp only [nk]; omega
  have hnk : Tendsto nk atTop atTop := tendsto_add_atTop_nat N0
  have hneg : ∀ᶠ k in atTop, ιf (nk k) ≤ 0 :=
    ((hι.comp hnk).eventually (gt_mem_nhds (by linarith : τ' < 0))).mono fun k hk =>
      int_nonpos_of_div_neg hk
  have hv := h4 nk (fun k => ιf (nk k)) (fun k => mf (nk k)) τ' (r / 2) hmono hneg
    (fun k => (hιf (nk k) (by simp [nk])).1.2.1) (fun k => (hmf (nk k) (by simp [nk])).2.1)
    (hι.comp hnk) (by positivity) (by
      filter_upwards [(hnk.eventually (eventually_ge_atTop (⌈2 / r⌉₊ + 1)))] with k hk
      have hk1 := (hmf (nk k) (by simp [nk])).2.2
      have hnk1 : 1 ≤ nk k := by omega
      have hn0 : (0 : ℝ) < nk k := by exact_mod_cast hnk1
      have hceil : ⌈2 / r⌉₊ ≤ nk k := by omega
      have h2r : 2 / r ≤ (nk k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      rw [le_div_iff₀ hn0]
      rw [div_le_iff₀ hr] at h2r
      linarith)
  have hv' : Tendsto (fun n => (mf n : ℝ) / n) atTop (𝓝 (vZ Z τ')) :=
    (tendsto_add_atTop_iff_nat N0).1 hv
  filter_upwards [hι.eventually (Metric.ball_mem_nhds _ hε), hv'.eventually (Metric.ball_mem_nhds _ hε),
    eventually_ge_atTop (max N0 1)] with n hn1 hn2 hn3
  have hN : N0 ≤ n := le_of_max_le_left hn3
  have hn1' : 1 ≤ n := le_of_max_le_right hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  rw [Real.dist_eq, abs_lt] at hn1 hn2
  obtain ⟨hφ, hM, hrm⟩ := hmf n hN
  have hFT : FT (X n) (mf n) (ιf n) := ⟨(hιf n hN).1.2.1, hM⟩
  have hI : InNI n α β (mf n) (ιf n) := by
    constructor
    · have : α < (mf n : ℝ) / n := by linarith
      rw [lt_div_iff₀ hn0] at this; linarith
    · have : (ιf n : ℝ) / n < β := by linarith
      rw [div_lt_iff₀ hn0] at this; linarith
  have ha : (mf n : ℝ) ≤ a * n ∧ a * n ≤ ιf n := by
    constructor
    · have : (mf n : ℝ) / n < a := by linarith
      rw [div_lt_iff₀ hn0] at this; linarith
    · have : a < (ιf n : ℝ) / n := by linarith
      rw [lt_div_iff₀ hn0] at this; linarith
  obtain ⟨m, i, hmax, ham, hai⟩ := maxF_exists hFT hI ha
  obtain ⟨hmm, hii⟩ := maxF_contains hFT hI ha hmax ⟨ham, hai⟩
  refine ⟨m, i, hmax, ham, hai, ?_, ?_, ?_⟩
  · have : (ιf n : ℝ) / n ≤ (i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hii) hn0.le
    linarith
  · have : (m : ℝ) / n ≤ (mf n : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmm) hn0.le
    linarith
  · have : ((ιf n - mf n : ℤ) : ℝ) ≤ ((i - m : ℤ) : ℝ) := by exact_mod_cast (by omega)
    linarith

set_option maxHeartbeats 4000000 in
/-- **Item (2)** for one realization (`I = (α, β)`, `β < 0`). -/
theorem cond_item2 {Z : ℝ → ℝ × ℝ} {X : ℕ → Seq}
    (hmatch : ∀ n i, X n i = .flex → ∃ m, phi (X n) i = some m ∧ IsMatch (X n) m i)
    (h3ω : ∀ a r : ℚ, 0 < r → tauZ Z a r < 0 → ∀ ε > 0, ∀ᶠ n in atTop,
      tauClose n (X n) a r (tauZ Z a r) ε)
    (h4ω : ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t' δ : ℝ), StrictMono nk →
      (∀ᶠ k in atTop, ik k ≤ 0) →
      (∀ k, X (nk k) (ik k) = .flex) → (∀ k, IsMatch (X (nk k)) (mk k) (ik k)) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t') → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
      IsConeTime Z t' ∧ Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ Z t')))
    (hM1 : ∀ α a β : ℚ, α < a → a < β → β < 0 → ∃ t, IsMaximalConeTime Z (Ioo (α : ℝ) β) t ∧
      (vZ Z t < a ∧ (a : ℝ) < t) ∧
      (∀ t', IsMaximalConeTime Z (Ioo (α : ℝ) β) t' → (a : ℝ) ∈ Icc (vZ Z t') t' → t' = t) ∧
      ∀ ε > 0, ∃ r : ℚ, 0 < r ∧ tauZ Z a r ≤ t ∧ t ≤ tauZ Z a r + ε ∧
        vZ Z (tauZ Z a r) - ε ≤ vZ Z t ∧ vZ Z t ≤ vZ Z (tauZ Z a r))
    (hM4 : ∀ s, IsConeTime Z s → ∀ q : ℚ, q < 0 → s ≠ q ∧ vZ Z s ≠ q)
    (hM5 : ∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s') :
    ∀ α a β : ℚ, α < a → a < β → β < 0 → ∀ t,
      IsMaximalConeTime Z (Ioo (α : ℝ) β) t → (a : ℝ) ∈ Icc (vZ Z t) t →
      Tendsto (fun n => tMax n (X n) α β a) atTop (𝓝 t) := by
  intro α a β hαa haβ hβ0 t ht hat
  have hβ0' : (β : ℝ) < 0 := by exact_mod_cast hβ0
  have hα0 : α < 0 := hαa.trans (haβ.trans hβ0)
  obtain ⟨t0, ht0, ⟨hva, hat0⟩, huniq, hM3⟩ := hM1 α a β hαa haβ hβ0
  have htt0 : t = t0 := huniq t ht hat
  subst htt0
  have hvt : (α : ℝ) < vZ Z t ∧ t < β := by
    have h1 := ht.2.1 ⟨le_rfl, (hva.trans hat0).le⟩
    have h2 := ht.2.1 ⟨(hva.trans hat0).le, le_rfl⟩
    exact ⟨h1.1, h2.2⟩
  set ε0 := min (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t)) / 4
  have hε0 : 0 < ε0 := by
    have := hvt.1; have := hvt.2
    simp only [ε0]; refine div_pos (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (by norm_num) <;> linarith
  have hmins : ε0 * 4 = min (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t)) := by
    simp only [ε0]; ring
  have hε0a : 4 * ε0 ≤ (a : ℝ) - vZ Z t := by
    have := min_le_left (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t))
    have := min_le_left ((a : ℝ) - vZ Z t) (t - a); linarith
  have hε0b : 4 * ε0 ≤ t - a := by
    have := min_le_left (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t))
    have := min_le_right ((a : ℝ) - vZ Z t) (t - a); linarith
  have hε0c : 4 * ε0 ≤ vZ Z t - α := by
    have := min_le_right (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t))
    have := min_le_left (vZ Z t - α) (β - t); linarith
  have hε0d : 4 * ε0 ≤ β - t := by
    have := min_le_right (min ((a : ℝ) - vZ Z t) (t - a)) (min (vZ Z t - α) (β - t))
    have := min_le_right (vZ Z t - α) (β - t); linarith
  have LS : ∀ ε, 0 < ε → ε ≤ ε0 → ∃ r : ℚ, 0 < r ∧ ∀ᶠ n in atTop, ∃ m i,
      IsMaxFT n (X n) α β m i ∧ (m : ℝ) ≤ (a : ℝ) * n ∧ (a : ℝ) * n ≤ i ∧ t - 2 * ε ≤ (i : ℝ) / n ∧
      (m : ℝ) / n ≤ vZ Z t + 2 * ε ∧ r * n - 1 ≤ ((i - m : ℤ) : ℝ) := by
    intro ε hε hεε0
    obtain ⟨r, hr, hτ1, hτ2, hv1, hv2⟩ := hM3 ε hε
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨r, hr, ?_⟩
    have hτneg : tauZ Z a r < 0 := by linarith [hvt.2]
    have hL := lower_step_c (Z := Z) (X := X) (α := α) (a := a) (β := β) (r := r) (ε := ε)
      hβ0'.le (fun n i hi => hmatch n i hi) (h3ω a r hr hτneg)
      (fun nk ik mk t' δ hm hik hF hM ht' hδ hg => (h4ω nk ik mk t' δ hm hik hF hM ht' hδ hg).2)
      hr' hε (by linarith) (by linarith) (by linarith) (by linarith)
    filter_upwards [hL] with n hn
    obtain ⟨m, i, h1, h2, h3, h4, h5, h6⟩ := hn
    exact ⟨m, i, h1, h2, h3, by linarith, by linarith, h6⟩
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨r, -, hev⟩ := LS (min ε0 ((t - c) / 3)) (lt_min hε0 (by linarith)) (min_le_left _ _)
    filter_upwards [hev] with n hn
    obtain ⟨m, i, h1, h2, h3, h4, -, -⟩ := hn
    rw [tMax_eq h1 ⟨h2, h3⟩]
    have := min_le_right ε0 ((t - c) / 3)
    linarith
  · intro c hc
    by_contra hfreq
    rw [Filter.not_eventually] at hfreq
    obtain ⟨r1, hr1, hev1⟩ := LS ε0 hε0 le_rfl
    have hr1' : (0 : ℝ) < r1 := by exact_mod_cast hr1
    have hboth := hfreq.and_eventually (hev1.and (eventually_ge_atTop 1))
    obtain ⟨nk, hnk, hP⟩ := Filter.extraction_of_frequently_atTop hboth
    choose mk ik hmax hk1 hk2 hk3 hk4 hk5 using fun k => (hP k).2.1
    have htk : ∀ k, tMax (nk k) (X (nk k)) α β a = (ik k : ℝ) / nk k := fun k =>
      tMax_eq (hmax k) ⟨hk1 k, hk2 k⟩
    have hn0 : ∀ k, (0 : ℝ) < nk k := fun k => by exact_mod_cast (hP k).2.2
    have hmem : ∀ k, (ik k : ℝ) / nk k ∈ Icc c (β : ℝ) := fun k => by
      constructor
      · have := (hP k).1; push Not at this; rw [htk] at this; exact this
      · have := (hmax k).2.1.2; rw [div_le_iff₀ (hn0 k)]; linarith
    obtain ⟨t', ht'mem, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hik0 : ∀ᶠ k in atTop, (ik ∘ ψ) k ≤ 0 := Eventually.of_forall fun k => by
      have h1 := (hmax (ψ k)).2.1.2
      have h2 : (β : ℝ) * nk (ψ k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ0'.le (hn0 _).le
      have : ((ik (ψ k) : ℤ) : ℝ) < 0 := by linarith
      simp only [Function.comp_apply]
      exact_mod_cast this.le
    have h4 := h4ω (nk ∘ ψ) (ik ∘ ψ) (mk ∘ ψ) t' (r1 / 2) (hnk.comp hψ) hik0
      (fun k => (hmax (ψ k)).1.1) (fun k => (hmax (ψ k)).1.2) hlim (by positivity) (by
        have hnψ : Tendsto (nk ∘ ψ) atTop atTop := (hnk.comp hψ).tendsto_atTop
        filter_upwards [hnψ.eventually (eventually_ge_atTop (⌈2 / (r1 : ℝ)⌉₊ + 1))] with k hk
        have hn0' := hn0 (ψ k)
        have h6 := hk5 (ψ k)
        have hceil : ⌈2 / (r1 : ℝ)⌉₊ ≤ nk (ψ k) := by simp only [Function.comp_apply] at hk; omega
        have h2r : 2 / (r1 : ℝ) ≤ (nk (ψ k) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        simp only [Function.comp_apply]
        rw [le_div_iff₀ hn0']
        rw [div_le_iff₀ hr1'] at h2r
        linarith)
    obtain ⟨hct', hvlim⟩ := h4
    have hvle : vZ Z t' ≤ vZ Z t := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      set ε := min ε0 (η / 2)
      have hε : 0 < ε := lt_min hε0 (by positivity)
      obtain ⟨r, -, hev⟩ := LS ε hε (min_le_left _ _)
      have hnψ : Tendsto (nk ∘ ψ) atTop atTop := (hnk.comp hψ).tendsto_atTop
      refine le_of_tendsto hvlim ?_
      filter_upwards [hnψ.eventually hev] with k hk
      obtain ⟨m, i, h1, h2, h3, -, h5, -⟩ := hk
      have hu := maxF_unique h1 ⟨h2, h3⟩ (hmax (ψ k)) ⟨hk1 (ψ k), hk2 (ψ k)⟩
      simp only [Function.comp_apply] at h5 hu ⊢
      rw [← hu.1]
      have := min_le_right ε0 (η / 2)
      linarith
    have hvge : (α : ℝ) ≤ vZ Z t' := by
      refine ge_of_tendsto hvlim (Eventually.of_forall fun k => ?_)
      have := (hmax (ψ k)).2.1.1
      simp only [Function.comp_apply]
      rw [le_div_iff₀ (hn0 (ψ k))]; linarith
    have ht't : t < t' := lt_of_lt_of_le hc ht'mem.1
    obtain ⟨h4a, h4b⟩ := hM4 t' hct' α hα0
    obtain ⟨h4c, h4d⟩ := hM4 t' hct' β hβ0
    have hα' : (α : ℝ) < vZ Z t' := lt_of_le_of_ne hvge (Ne.symm h4b)
    have hβ' : t' < β := lt_of_le_of_ne ht'mem.2 h4c
    have hvlt : vZ Z t' < vZ Z t := by
      refine lt_of_le_of_ne hvle fun heq => ?_
      have := hM5 t' t hct' ht.1 heq
      linarith
    apply ht.2.2
    refine ⟨t', hct', fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end PS
end GMS
