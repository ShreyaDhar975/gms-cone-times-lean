import GMSConeTimes.ConeLimit2b

/-!
# Theorem `thm-cone-limit`, item (2), and the theorem

`tMax n X α β a`: `n⁻¹ iₙ` for the maximal flexible order time `iₙ` in `nI` with
`an ∈ [φ(iₙ), iₙ]` (or `n⁻¹ ⌊an⌋` if there is none).

`lower_step`: the first step of the paper's proof (via `ιₙ^{a,r}`, items (3), (4) and
`excursion_laminar`). `cone_limit_2`: item (2). `thm_cone_limit`: the theorem.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

open scoped Classical in
/-- `tₙ` of item (2). -/
def tMax (n : ℕ) (X : Seq) (α β a : ℝ) : ℝ :=
  if h : ∃ q : ℤ × ℤ, IsMaxFT n X α β q.1 q.2 ∧ (q.1 : ℝ) ≤ a * n ∧ a * n ≤ q.2 then
    (h.choose.2 : ℝ) / n else (⌊a * n⌋ : ℝ) / n

lemma tMax_eq {n : ℕ} {X : Seq} {α β a : ℝ} {m i : ℤ} (h : IsMaxFT n X α β m i)
    (ha : (m : ℝ) ≤ a * n ∧ a * n ≤ i) : tMax n X α β a = (i : ℝ) / n := by
  classical
  have hex : ∃ q : ℤ × ℤ, IsMaxFT n X α β q.1 q.2 ∧ (q.1 : ℝ) ≤ a * n ∧ a * n ≤ q.2 :=
    ⟨(m, i), h, ha⟩
  unfold tMax
  rw [dif_pos hex]
  have := maxF_unique hex.choose_spec.1 hex.choose_spec.2 h ha
  rw [this.2]

/-- The maximal time containing a given `F`-excursion containing `an` dominates it. -/
lemma maxF_contains {n : ℕ} {X : Seq} {α β a : ℝ} {m0 i0 m i : ℤ} (h0 : FT X m0 i0)
    (hI0 : InNI n α β m0 i0) (ha0 : (m0 : ℝ) ≤ a * n ∧ a * n ≤ i0) (h : IsMaxFT n X α β m i)
    (ha : (m : ℝ) ≤ a * n ∧ a * n ≤ i) : m ≤ m0 ∧ i0 ≤ i := by
  rcases excursion_laminar h.1.2 h.1.1 h0.2 h0.1 with (hd | hd) | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have : (i : ℝ) < m0 := by exact_mod_cast hd
    linarith [ha.2, ha0.1]
  · exfalso
    have : (i0 : ℝ) < m := by exact_mod_cast hd
    linarith [ha.1, ha0.2]
  · exact ⟨h1, h2⟩
  · -- `[m, i] ⊆ [m0, i0]`: equality or a contradiction with maximality
    rcases eq_or_lt_of_le h1 with e1 | e1
    · subst e1
      have := Sheffield.isMatch_unique X h0.2 h.1.2
      exact ⟨le_rfl, this.le⟩
    · rcases eq_or_lt_of_le h2 with e2 | e2
      · subst e2
        have := Sheffield.Proved.AM.isMatch_inj X h0.2 h.1.2
        omega
      · exact absurd ⟨m0, i0, h0, hI0, e1, e2⟩ h.2.2

set_option maxHeartbeats 2000000 in
/-- **Step 1** of the proof of item (2), for one realization. -/
lemma lower_step {Z : ℝ → ℝ × ℝ} {X : ℕ → Seq} {α a β r ε : ℝ}
    (hmatch : ∀ n i, X n i = .flex → ∃ m, phi (X n) i = some m ∧ IsMatch (X n) m i)
    (h3 : ∀ η > 0, ∀ᶠ n in atTop, tauClose n (X n) a r (tauZ Z a r) η)
    (h4 : ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t' δ : ℝ), StrictMono nk →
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
  -- convergence of `ιₙ/n` and of `φ(ιₙ)/n`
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
  have hv := h4 nk (fun k => ιf (nk k)) (fun k => mf (nk k)) τ' (r / 2) hmono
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
  -- the final eventual statement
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
/-- **Theorem `thm-cone-limit`, item (2)** (in a coupling satisfying item (3); conditional on
`Imported.ConeRegular` and `Imported.MaximalRegular`). -/
theorem cone_limit_2 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular) (C : Coupling p)
    (h3 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε) :
    ∀ᵐ ω ∂C.P, ∀ α a β : ℚ, α < a → a < β → ∀ t,
      IsMaximalConeTime (ZB C.B p ω) (Ioo (α : ℝ) β) t → (a : ℝ) ∈ Icc (vZ (ZB C.B p ω) t) t →
      Tendsto (fun n => tMax n (C.Xs n ω) α β a) atTop (𝓝 t) := by
  have hmatch_all : ∀ᵐ ω ∂C.P, ∀ n i, C.Xs n ω i = .flex →
      ∃ m, phi (C.Xs n ω) i = some m ∧ IsMatch (C.Xs n ω) m i := by
    rw [ae_all_iff]
    intro n
    have h := ae_flex_match p
    rw [← C.hlaw n] at h
    exact ae_of_ae_map (C.hXm n).aemeasurable h
  filter_upwards [h3, cone_limit_4 hp0 hp CR C, MR C.P C.B C.hB C.hind p hp0 hp, hmatch_all]
    with ω h3ω h4ω hMR hmatch
  intro α a β hαa haβ t ht hat
  obtain ⟨hM1, hM4, hM5⟩ := hMR
  set Z := ZB C.B p ω
  set X := fun n => C.Xs n ω
  obtain ⟨t0, ht0, ⟨hva, hat0⟩, huniq, hM3⟩ := hM1 α a β hαa haβ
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
  -- Step 1 for every small `ε`
  have LS : ∀ ε, 0 < ε → ε ≤ ε0 → ∃ r : ℚ, 0 < r ∧ ∀ᶠ n in atTop, ∃ m i,
      IsMaxFT n (X n) α β m i ∧ (m : ℝ) ≤ (a : ℝ) * n ∧ (a : ℝ) * n ≤ i ∧ t - 2 * ε ≤ (i : ℝ) / n ∧
      (m : ℝ) / n ≤ vZ Z t + 2 * ε ∧ r * n - 1 ≤ ((i - m : ℤ) : ℝ) := by
    intro ε hε hεε0
    obtain ⟨r, hr, hτ1, hτ2, hv1, hv2⟩ := hM3 ε hε
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨r, hr, ?_⟩
    have hL := lower_step (Z := Z) (X := X) (α := α) (a := a) (β := β) (r := r) (ε := ε)
      (fun n i hi => hmatch n i hi) (h3ω a r hr)
      (fun nk ik mk t' δ hm hF hM ht' hδ hg => (h4ω nk ik mk t' δ hm hF hM ht' hδ hg).2.1)
      hr' hε (by linarith) (by linarith) (by linarith) (by linarith)
    filter_upwards [hL] with n hn
    obtain ⟨m, i, h1, h2, h3, h4, h5, h6⟩ := hn
    exact ⟨m, i, h1, h2, h3, by linarith, by linarith, h6⟩
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro c hc
    obtain ⟨r, -, hev⟩ := LS (min ε0 ((t - c) / 3)) (lt_min hε0 (by linarith)) (min_le_left _ _)
    filter_upwards [hev] with n hn
    obtain ⟨m, i, h1, h2, h3, h4, -, -⟩ := hn
    rw [tMax_eq h1 ⟨h2, h3⟩]
    have := min_le_right ε0 ((t - c) / 3)
    linarith
  · -- upper bound
    intro c hc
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
    have h4 := h4ω (nk ∘ ψ) (ik ∘ ψ) (mk ∘ ψ) t' (r1 / 2) (hnk.comp hψ)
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
    obtain ⟨hct', hvlim, -, -, -⟩ := h4
    -- bounds on `v(t')`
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
    -- `[v(t'), t'] ⊆ I`
    obtain ⟨h4a, h4b⟩ := hM4 t' hct' α
    obtain ⟨h4c, h4d⟩ := hM4 t' hct' β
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
