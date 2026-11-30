import GMSConeTimes.AppConeFwd6a

/-!
# Appendix A: Theorem `thm-cone-limit-forward`, item (6)

`IsMaximalConeTimeB Z α β t`: `t` is a maximal forward `π/2`-cone time of `Z` in `(α, β)`
(Definition `def-maximal-forward`: equivalently `−t` is a maximal `π/2`-cone time of `Z(−·)` in
`(−β, −α)`, which we take as the definition).

* `lower_stepB`: Step 1 of the proof (forward): from item (7) (`ῑₙ^{a,r}/n → τ̄^{a,r}`) and item
  (8), eventually the chosen maximal pre-burger time `ι = min MaxSetB` satisfies
  `ι/n ≤ τ̄ + ε`, `φ̄(ι)/n ≥ v̄(τ̄) − ε` and `φ̄(ι) − ι ≥ rn − 1`.
* `cone_limit_6`: item (6): `t̄ₙ → t̄`, `v̄_{Zⁿ}(t̄ₙ) → v̄_Z(t̄)`, `ū_{Zⁿ}(t̄ₙ) → ū_Z(t̄)`, from
  `Imported.MaximalRegular` and `Imported.ConeRegular` applied to `Bs B` (whose path is the
  reflection of `Z`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-- `t` is a maximal forward `π/2`-cone time of `Z` in `(α, β)`. -/
def IsMaximalConeTimeB (Z : ℝ → ℝ × ℝ) (α β t : ℝ) : Prop :=
  IsMaximalConeTime (reflZ Z) (Ioo (-β) (-α)) (-t)

set_option maxHeartbeats 2000000 in
/-- **Step 1** of the proof of item (6), for one realization. -/
lemma lower_stepB {Z : ℝ → ℝ × ℝ} {X : ℕ → Seq} {α a β r ε : ℝ}
    (hX : ∀ n k, Y (X n) k ≠ .flex) (hφ : ∀ n k, HasPhiB (X n) k)
    (h7 : ∀ η > 0, ∀ᶠ n in atTop, tauCloseB n (X n) a r (tauZB Z a r) η)
    (h8 : ∀ (nk : ℕ → ℕ) (ik : ℕ → ℤ) (t' δ : ℝ), StrictMono nk →
      (∀ k, (X (nk k) (ik k + 1)).isBurger = true) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t') → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k) -
        (ik k : ℝ) / nk k) →
      Tendsto (fun k => vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k)) atTop
        (𝓝 (vZB Z t')))
    (hr : 0 < r) (hε : 0 < ε)
    (hb1 : α < tauZB Z a r - ε) (hb2 : tauZB Z a r + ε < a)
    (hb3 : a < vZB Z (tauZB Z a r) - ε) (hb4 : vZB Z (tauZB Z a r) + ε < β) :
    ∀ᶠ n in atTop, ∃ ι q, sInf (MaxSetB n (X n) α β a) = ι ∧ IsMaxFTB n (X n) α β ι q ∧
      (ι : ℝ) ≤ a * n ∧ a * n ≤ q ∧ (ι : ℝ) / n ≤ tauZB Z a r + ε ∧
      vZB Z (tauZB Z a r) - ε ≤ (q : ℝ) / n ∧ r * n - 1 ≤ ((q - ι : ℤ) : ℝ) := by
  classical
  set τ := tauZB Z a r
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((h7 1 one_pos).and (eventually_ge_atTop 1))
  set ιf : ℕ → ℤ := fun n => if h : ∃ i, IsGreatest (IsetB n (X n) a r) i then h.choose else 0
  have hιf : ∀ n, N0 ≤ n → IsGreatest (IsetB n (X n) a r) (ιf n) := fun n hn => by
    have hex : ∃ i, IsGreatest (IsetB n (X n) a r) i := by
      obtain ⟨⟨i, hi, -⟩, -⟩ := hN0 n hn; exact ⟨i, hi⟩
    simp only [ιf, dif_pos hex]; exact hex.choose_spec
  set qf : ℕ → ℤ := fun n => phiB (X n) (ιf n)
  have hFT : ∀ n, N0 ≤ n → FTB (X n) (ιf n) (qf n) := fun n hn =>
    FTB_of_phiB (hιf n hn).1.2.1 (hφ n _)
  have hgap : ∀ n, N0 ≤ n → r * n - 1 ≤ ((qf n - ιf n : ℤ) : ℝ) := fun n hn => by
    have h := hFT n hn
    by_contra hlt
    push Not at hlt
    exact h.2.2.1 ((hιf n hn).1.2.2 (qf n) h.2.1 hlt)
  -- convergence of `ιₙ/n`
  have hι : Tendsto (fun n => (ιf n : ℝ) / n) atTop (𝓝 τ) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h7 (η / 2) (by positivity)).and
      (eventually_ge_atTop N0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨i, hi, hc⟩, hn0⟩ := hN n hn
    rw [(hιf n hn0).unique hi, Real.dist_eq]
    linarith
  -- convergence of `v̄` along `ιₙ` and of `φ̄(ιₙ)/n`
  set nk : ℕ → ℕ := fun k => k + (N0 + ⌈4 / r⌉₊ + 1)
  have hmono : StrictMono nk := fun a b h => by simp only [nk]; omega
  have hnk : Tendsto nk atTop atTop := tendsto_add_atTop_nat _
  have hnkN : ∀ k, N0 ≤ nk k ∧ 1 ≤ nk k ∧ 4 / r ≤ (nk k : ℝ) := fun k => by
    refine ⟨by simp only [nk]; omega, by simp only [nk]; omega, ?_⟩
    have : ⌈4 / r⌉₊ ≤ nk k := by simp only [nk]; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hv := h8 nk (fun k => ιf (nk k)) τ (r / 2) hmono
    (fun k => (hιf (nk k) (hnkN k).1).1.2.1) (hι.comp hnk) (by positivity)
    (Eventually.of_forall fun k => by
      obtain ⟨h1, h2, h3⟩ := hnkN k
      have hn0 : (0 : ℝ) < nk k := by exact_mod_cast h2
      have hb := (vZB_bounds h2 (hX _) (hFT _ h1)).1
      have hg := hgap _ h1
      have : (((qf (nk k) - 1 : ℤ) : ℝ)) / nk k - (ιf (nk k) : ℝ) / nk k ≥ r / 2 := by
        rw [← sub_div, ge_iff_le, le_div_iff₀ hn0]
        push_cast at hg ⊢
        have : 4 ≤ r * nk k := by rw [div_le_iff₀ hr] at h3; linarith
        nlinarith
      linarith)
  have hv' : Tendsto (fun n => vZB (Zfull n (X n)) ((ιf n : ℝ) / n)) atTop (𝓝 (vZB Z τ)) :=
    (tendsto_add_atTop_iff_nat _).1 hv
  have hq : Tendsto (fun n => (qf n : ℝ) / n) atTop (𝓝 (vZB Z τ)) := by
    have hd : Tendsto (fun n => (qf n : ℝ) / n - vZB (Zfull n (X n)) ((ιf n : ℝ) / n)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      obtain ⟨b1, b2⟩ := vZB_bounds hn1 (hX n) (hFT n (le_of_max_le_left hn))
      rw [Real.norm_eq_abs, abs_le]
      push_cast at b1
      have e : ((qf n : ℝ) - 1) / n = (qf n : ℝ) / n - 1 / n := by ring
      constructor <;> linarith
    have := hd.add hv'
    simp only [sub_add_cancel, zero_add] at this
    exact this
  -- the final eventual statement
  filter_upwards [hι.eventually (Metric.ball_mem_nhds _ hε), hq.eventually (Metric.ball_mem_nhds _ hε),
    eventually_ge_atTop (max N0 1)] with n hn1 hn2 hn3
  have hN : N0 ≤ n := le_of_max_le_left hn3
  have hn1' : 1 ≤ n := le_of_max_le_right hn3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  rw [Real.dist_eq, abs_lt] at hn1 hn2
  have hI : InNIB n α β (ιf n) (qf n) := by
    constructor
    · have : α < (ιf n : ℝ) / n := by linarith
      rw [lt_div_iff₀ hn0] at this; linarith
    · have : (qf n : ℝ) / n < β := by linarith
      rw [div_lt_iff₀ hn0] at this; linarith
  obtain ⟨i0, q0, hmax, hi0, hq0⟩ := maxB_exists (hFT n hN) hI
  have ha0 : (i0 : ℝ) < a * n ∧ a * n < q0 := by
    constructor
    · have : (ιf n : ℝ) / n < a := by linarith
      rw [div_lt_iff₀ hn0] at this
      have : (i0 : ℝ) ≤ ιf n := by exact_mod_cast hi0
      linarith
    · have : a < (qf n : ℝ) / n := by linarith
      rw [lt_div_iff₀ hn0] at this
      have : (qf n : ℝ) ≤ q0 := by exact_mod_cast hq0
      linarith
  obtain ⟨ι, hιe, hιmax, hιi0, hιa, haq⟩ := tMaxB_spec hmax ha0
  refine ⟨ι, q0, hιe, hιmax, hιa, haq, ?_, ?_, ?_⟩
  · have : (ι : ℝ) / n ≤ (ιf n : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hιi0.trans hi0) hn0.le
    linarith
  · have : (qf n : ℝ) / n ≤ (q0 : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hq0) hn0.le
    linarith
  · have : ((qf n - ιf n : ℤ) : ℝ) ≤ ((q0 - ι : ℤ) : ℝ) := by exact_mod_cast (by omega)
    linarith [hgap n hN]

variable {p : unitInterval}

lemma ae_hasPhiB_all (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∀ n k, HasPhiB (C.Xs n ω) k := by
  rw [ae_all_iff]
  intro n
  have h := ae_hasPhiB (XA.infinite_flex_of_shimura Shi Shi2 C.B C.hB C.hind p hp0 hp)
  rw [← C.hlaw n] at h
  exact ae_of_ae_map (C.hXm n).aemeasurable h

end AO
end GMS
