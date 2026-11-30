import GMSConeTimes.AppConeFwd6b

/-!
# Appendix A: Theorem `thm-cone-limit-forward`, item (6), the convergence

`cone_limit_6`: in a coupling satisfying item (7), a.s., for rational `α < a < β` and the maximal
forward cone time `t̄` of `Z` in `(α, β)` with `a ∈ [t̄, v̄_Z(t̄)]`:
`t̄ₙ → t̄`, `v̄_{Zⁿ}(t̄ₙ) → v̄_Z(t̄)`, `ū_{Zⁿ}(t̄ₙ) → ū_Z(t̄)`.
Proof: the argument of `cone_limit_2` in reflected coordinates (`Z' = ZB (Bs B) = reflZ Z`), with
`Imported.MaximalRegular` and `Imported.ConeRegular` applied to `Bs B`, `lower_stepB`, item (8)
and `vZB_bounds`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

variable {p : unitInterval}

set_option maxHeartbeats 8000000 in
/-- **Theorem `thm-cone-limit-forward`, item (6)** (in a coupling satisfying item (7);
conditional on `Imported.ConeRegular` and `Imported.MaximalRegular`). -/
theorem cone_limit_6 (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular)
    (C : Coupling p)
    (h7 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauCloseB n (C.Xs n ω) a r (tauZB (ZB C.B p ω) a r) ε) :
    ∀ᵐ ω ∂C.P, ∀ α a β : ℚ, α < a → a < β → ∀ t,
      IsMaximalConeTimeB (ZB C.B p ω) α β t → (a : ℝ) ∈ Icc t (vZB (ZB C.B p ω) t) →
      Tendsto (fun n => tMaxB n (C.Xs n ω) α β a) atTop (𝓝 t) ∧
      Tendsto (fun n => vZB (Zfull n (C.Xs n ω)) (tMaxB n (C.Xs n ω) α β a)) atTop
        (𝓝 (vZB (ZB C.B p ω) t)) ∧
      Tendsto (fun n => uZB (Zfull n (C.Xs n ω)) (tMaxB n (C.Xs n ω) α β a)) atTop
        (𝓝 (uZB (ZB C.B p ω) t)) := by
  filter_upwards [h7, cone_limit_8 hp0 hp CR C,
    MR C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p hp0 hp, ae_noflex_all C,
    ae_hasPhiB_all Shi Shi2 hp0 hp C, ae_ZB_Bs C.B C.hB p] with ω h7ω h8ω hMR hX hφ hrefl
  intro α a β hαa haβ t ht hat
  obtain ⟨hM1, hM4, hM5⟩ := hMR
  set Z := ZB C.B p ω
  set Z' := ZB (Bs C.B) p ω
  set X := fun n => C.Xs n ω
  have hZZ : reflZ Z = Z' := hrefl.symm
  -- the reflected maximal time
  obtain ⟨t0, ht0, ⟨hva, hat0⟩, huniq, hM3⟩ := hM1 (-β) (-a) (-α) (by linarith)
    (by linarith)
  have ht' : IsMaximalConeTime Z' (Ioo ((-β : ℚ) : ℝ) ((-α : ℚ) : ℝ)) (-t) := by
    have := ht; unfold IsMaximalConeTimeB at this; rw [hZZ] at this; push_cast; exact this
  have hat' : ((-a : ℚ) : ℝ) ∈ Icc (vZ Z' (-t)) (-t) := by
    have h1 := hat.1; have h2 := hat.2
    simp only [vZB, hZZ] at h2
    push_cast
    exact ⟨by linarith, by linarith⟩
  have htt0 : -t = t0 := huniq (-t) ht' hat'
  have hvZ : ∀ s, vZB Z s = -vZ Z' (-s) := fun s => by simp only [vZB, hZZ]
  have huZ : ∀ s, uZB Z s = -uZ Z' (-s) := fun s => by simp only [uZB, hZZ]
  have hτZ : ∀ r : ℝ, tauZB Z a r = -tauZ Z' (-a) r := fun r => by rw [tauZB_eq, hZZ]
  push_cast at hva hat0 hM3
  rw [← htt0] at hva hat0 hM3 ht0
  -- `[t, v̄(t)] ⊆ (α, β)`
  have hvt : (α : ℝ) < t ∧ vZB Z t < β := by
    have h1 := ht'.2.1 ⟨le_rfl, (hva.trans hat0).le⟩
    have h2 := ht'.2.1 ⟨(hva.trans hat0).le, le_rfl⟩
    push_cast at h1 h2
    rw [hvZ]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hta : t < a := by linarith
  have hav : (a : ℝ) < vZB Z t := by rw [hvZ]; linarith
  set ε0 := min (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t)) / 4
  have hε0 : 0 < ε0 := by
    have := hvt.1; have := hvt.2
    simp only [ε0]; refine div_pos (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (by norm_num) <;> linarith
  have hmins : ε0 * 4 = min (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t)) := by
    simp only [ε0]; ring
  have hε0a : 4 * ε0 ≤ (a : ℝ) - t := by
    have := min_le_left (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t))
    have := min_le_left ((a : ℝ) - t) (vZB Z t - a); linarith
  have hε0b : 4 * ε0 ≤ vZB Z t - a := by
    have := min_le_left (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t))
    have := min_le_right ((a : ℝ) - t) (vZB Z t - a); linarith
  have hε0c : 4 * ε0 ≤ t - α := by
    have := min_le_right (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t))
    have := min_le_left (t - α) (β - vZB Z t); linarith
  have hε0d : 4 * ε0 ≤ β - vZB Z t := by
    have := min_le_right (min ((a : ℝ) - t) (vZB Z t - a)) (min (t - α) (β - vZB Z t))
    have := min_le_right (t - α) (β - vZB Z t); linarith
  -- Step 1 for every small `ε`
  have h8v : ∀ (nk : ℕ → ℕ) (ik : ℕ → ℤ) (t' δ : ℝ), StrictMono nk →
      (∀ k, (X (nk k) (ik k + 1)).isBurger = true) →
      Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t') → 0 < δ →
      (∀ᶠ k in atTop, δ ≤ vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k) -
        (ik k : ℝ) / nk k) →
      Tendsto (fun k => vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k)) atTop
        (𝓝 (vZB Z t')) := fun nk ik t' δ hm hb ht hδ hg => (h8ω nk ik t' δ hm hb ht hδ hg).2.1
  have LS : ∀ ε, 0 < ε → ε ≤ ε0 → ∃ r : ℚ, 0 < r ∧ ∀ᶠ n in atTop, ∃ ι q,
      sInf (MaxSetB n (X n) α β a) = ι ∧ IsMaxFTB n (X n) α β ι q ∧
      (ι : ℝ) ≤ (a : ℝ) * n ∧ (a : ℝ) * n ≤ q ∧
      (ι : ℝ) / n ≤ t + 2 * ε ∧ vZB Z t - 2 * ε ≤ (q : ℝ) / n ∧ r * n - 1 ≤ ((q - ι : ℤ) : ℝ) := by
    intro ε hε hεε0
    obtain ⟨r, hr, hτ1, hτ2, hv1, hv2⟩ := hM3 ε hε
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨r, hr, ?_⟩
    have e1 : tauZB Z a r = -tauZ Z' (-a) r := hτZ r
    have e2 : vZB Z (tauZB Z a r) = -vZ Z' (tauZ Z' (-a) r) := by rw [hvZ, e1, neg_neg]
    have hvt' : vZB Z t = -vZ Z' (-t) := hvZ t
    have hL := lower_stepB (Z := Z) (X := X) (α := α) (a := a) (β := β) (r := r) (ε := ε)
      (fun n k => hX n k) (fun n k => hφ n k) (h7ω a r hr) h8v hr' hε
      (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith)
      (by rw [e2]; linarith)
    filter_upwards [hL] with n hn
    obtain ⟨ι, q, h1, h2, h3, h4, h5, h6, h7⟩ := hn
    refine ⟨ι, q, h1, h2, h3, h4, ?_, ?_, h7⟩
    · rw [e1] at h5; linarith
    · rw [e2] at h6; linarith
  have hchosen : ∀ n ι q, sInf (MaxSetB n (X n) α β a) = ι → IsMaxFTB n (X n) α β ι q →
      (ι : ℝ) ≤ (a : ℝ) * n → (a : ℝ) * n ≤ q → tMaxB n (X n) α β a = (ι : ℝ) / n := by
    intro n ι q h1 h2 h3 h4
    have hne : (MaxSetB n (X n) α β a).Nonempty := ⟨ι, q, h2, h3, h4⟩
    rw [tMaxB_eq hne, h1]
  -- convergence of `t̄ₙ`
  have hlim : Tendsto (fun n => tMaxB n (X n) α β a) atTop (𝓝 t) := by
    rw [tendsto_order]
    constructor
    · -- lower bound, by subsequences
      intro c hc
      by_contra hfreq
      rw [Filter.not_eventually] at hfreq
      obtain ⟨r1, hr1, hev1⟩ := LS ε0 hε0 le_rfl
      have hr1' : (0 : ℝ) < r1 := by exact_mod_cast hr1
      have hboth := hfreq.and_eventually (hev1.and (eventually_ge_atTop (⌈4 / (r1 : ℝ)⌉₊ + 1)))
      obtain ⟨nk, hnk, hP⟩ := Filter.extraction_of_frequently_atTop hboth
      choose ik qk hinf hmax hk1 hk2 hk3 hk4 hk5 using fun k => (hP k).2.1
      have hn1 : ∀ k, 1 ≤ nk k := fun k => by have := (hP k).2.2; omega
      have hn0 : ∀ k, (0 : ℝ) < nk k := fun k => by exact_mod_cast hn1 k
      have htk : ∀ k, tMaxB (nk k) (X (nk k)) α β a = (ik k : ℝ) / nk k := fun k =>
        hchosen _ _ _ (hinf k) (hmax k) (hk1 k) (hk2 k)
      have hmem : ∀ k, (ik k : ℝ) / nk k ∈ Icc (α : ℝ) c := fun k => by
        constructor
        · have := (hmax k).2.1.1; rw [le_div_iff₀ (hn0 k)]; linarith
        · have := (hP k).1; push Not at this; rw [htk] at this; exact this
      obtain ⟨t', ht'mem, ψ, hψ, hlimt⟩ := isCompact_Icc.tendsto_subseq hmem
      have hgapk : ∀ k, r1 / 2 ≤ vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k) -
          (ik k : ℝ) / nk k := fun k => by
        have hb := (vZB_bounds (hn1 k) (hX _) (hmax k).1).1
        have hg := hk5 k
        have hceil : ⌈4 / (r1 : ℝ)⌉₊ ≤ nk k := by have := (hP k).2.2; omega
        have h4r : 4 / (r1 : ℝ) ≤ (nk k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have : 4 ≤ (r1 : ℝ) * nk k := by rw [div_le_iff₀ hr1'] at h4r; linarith
        have e : (((qk k - 1 : ℤ) : ℝ)) / nk k - (ik k : ℝ) / nk k ≥ r1 / 2 := by
          rw [← sub_div, ge_iff_le, le_div_iff₀ (hn0 k)]
          push_cast at hg ⊢
          nlinarith
        linarith
      have h8 := h8ω (nk ∘ ψ) (ik ∘ ψ) t' (r1 / 2) (hnk.comp hψ)
        (fun k => (hmax (ψ k)).1.1) hlimt (by positivity)
        (Eventually.of_forall fun k => hgapk (ψ k))
      obtain ⟨hct', hvlim, -⟩ := h8
      have hnψ : Tendsto (nk ∘ ψ) atTop atTop := (hnk.comp hψ).tendsto_atTop
      -- `v̄(t') ≥ v̄(t)`
      have hvge : vZB Z t ≤ vZB Z t' := by
        refine le_of_forall_pos_le_add fun η hη => ?_
        set ε := min ε0 (η / 4)
        have hε : 0 < ε := lt_min hε0 (by positivity)
        obtain ⟨r, -, hev⟩ := LS ε hε (min_le_left _ _)
        have h1n : Tendsto (fun k => 1 / ((nk ∘ ψ) k : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp hnψ
        have hlow : ∀ᶠ k in atTop, vZB Z t - 2 * ε - 1 / ((nk ∘ ψ) k : ℝ) ≤
            vZB (Zfull ((nk ∘ ψ) k) (X ((nk ∘ ψ) k))) (((ik ∘ ψ) k : ℝ) / (nk ∘ ψ) k) := by
          filter_upwards [hnψ.eventually hev] with k hk
          obtain ⟨ι, q, h1, h2, -, -, -, h6, -⟩ := hk
          have hιe : ι = ik (ψ k) := h1.symm.trans (hinf (ψ k))
          subst hιe
          have hqe : q = qk (ψ k) := FTB_unique h2.1 (hmax (ψ k)).1
          rw [hqe] at h6
          simp only [Function.comp_apply] at h6
          have hb := (vZB_bounds (hn1 (ψ k)) (hX _) (hmax (ψ k)).1).1
          simp only [Function.comp_apply] at hb ⊢
          push_cast at hb
          have e : ((qk (ψ k) : ℝ) - 1) / nk (ψ k) =
              (qk (ψ k) : ℝ) / nk (ψ k) - 1 / nk (ψ k) := by ring
          linarith
        have hl : vZB Z t - 2 * ε ≤ vZB Z t' + 0 := ge_of_tendsto (hvlim.add h1n) (by
          filter_upwards [hlow] with k hk; simp only [Function.comp_apply] at hk ⊢; linarith)
        simp only [add_zero] at hl
        have := min_le_right ε0 (η / 4)
        linarith
      have hvleβ : vZB Z t' ≤ β := by
        refine le_of_tendsto hvlim (Eventually.of_forall fun k => ?_)
        have hb := (vZB_bounds (hn1 (ψ k)) (hX _) (hmax (ψ k)).1).2
        have := (hmax (ψ k)).2.1.2
        simp only [Function.comp_apply]
        refine hb.trans ?_
        rw [div_le_iff₀ (hn0 (ψ k))]; linarith
      have ht't : t' < t := lt_of_le_of_lt ht'mem.2 hc
      -- reflected statements
      have hcone' : IsConeTime Z' (-t') := by
        have := hct'; unfold IsConeTimeB at this; rwa [hZZ] at this
      have hvZ' : vZ Z' (-t') = -vZB Z t' := by rw [hvZ, neg_neg]
      have hvZt : vZ Z' (-t) = -vZB Z t := by rw [hvZ, neg_neg]
      obtain ⟨h4a, h4b⟩ := hM4 (-t') hcone' (-α)
      obtain ⟨h4c, h4d⟩ := hM4 (-t') hcone' (-β)
      push_cast at h4a h4b h4c h4d
      have hα' : (α : ℝ) < t' := lt_of_le_of_ne ht'mem.1 (fun h => h4a (by rw [h]))
      have hβ' : vZB Z t' < β := lt_of_le_of_ne hvleβ (fun h => h4d (by rw [hvZ', h]))
      have hvlt : vZB Z t < vZB Z t' := by
        refine lt_of_le_of_ne hvge fun heq => ?_
        have := hM5 (-t') (-t) hcone' ht'.1 (by rw [hvZ', hvZt, heq])
        linarith
      apply ht'.2.2
      refine ⟨-t', hcone', fun s hs => ?_, fun s hs => ?_⟩
      · rw [hvZ'] at hs; push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [hvZt] at hs; rw [hvZ']
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · -- upper bound
      intro c hc
      obtain ⟨r, -, hev⟩ := LS (min ε0 ((c - t) / 3)) (lt_min hε0 (by linarith)) (min_le_left _ _)
      filter_upwards [hev] with n hn
      obtain ⟨ι, q, h1, h2, h3, h4, h5, -, -⟩ := hn
      rw [hchosen n ι q h1 h2 h3 h4]
      have := min_le_right ε0 ((c - t) / 3)
      linarith
  -- `v̄` and `ū` along `t̄ₙ`
  obtain ⟨r1, hr1, hev1⟩ := LS ε0 hε0 le_rfl
  have hr1' : (0 : ℝ) < r1 := by exact_mod_cast hr1
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hev1.and (eventually_ge_atTop (⌈4 / (r1 : ℝ)⌉₊ + 1)))
  set nk : ℕ → ℕ := fun k => k + K
  have hmono : StrictMono nk := fun x y h => by simp only [nk]; omega
  have hnkK : ∀ k, K ≤ nk k := fun k => by simp only [nk]; omega
  choose ik qk hinf hmax hk1 hk2 hk3 hk4 hk5 using fun k => (hK (nk k) (hnkK k)).1
  have hn1 : ∀ k, 1 ≤ nk k := fun k => by have := (hK (nk k) (hnkK k)).2; omega
  have hn0 : ∀ k, (0 : ℝ) < nk k := fun k => by exact_mod_cast hn1 k
  have htk : ∀ k, tMaxB (nk k) (X (nk k)) α β a = (ik k : ℝ) / nk k := fun k =>
    hchosen _ _ _ (hinf k) (hmax k) (hk1 k) (hk2 k)
  have hlimk : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) :=
    ((tendsto_add_atTop_iff_nat K).2 hlim).congr htk
  have hgapk : ∀ k, r1 / 2 ≤ vZB (Zfull (nk k) (X (nk k))) ((ik k : ℝ) / nk k) -
      (ik k : ℝ) / nk k := fun k => by
    have hb := (vZB_bounds (hn1 k) (hX _) (hmax k).1).1
    have hg := hk5 k
    have hceil : ⌈4 / (r1 : ℝ)⌉₊ ≤ nk k := by have := (hK (nk k) (hnkK k)).2; omega
    have h4r : 4 / (r1 : ℝ) ≤ (nk k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have : 4 ≤ (r1 : ℝ) * nk k := by rw [div_le_iff₀ hr1'] at h4r; linarith
    have e : (((qk k - 1 : ℤ) : ℝ)) / nk k - (ik k : ℝ) / nk k ≥ r1 / 2 := by
      rw [← sub_div, ge_iff_le, le_div_iff₀ (hn0 k)]
      push_cast at hg ⊢
      nlinarith
    linarith
  obtain ⟨-, hv, hu⟩ := h8ω nk ik t (r1 / 2) hmono (fun k => (hmax k).1.1) hlimk (by positivity)
    (Eventually.of_forall hgapk)
  refine ⟨hlim, ?_, ?_⟩
  · refine (tendsto_add_atTop_iff_nat K).1 (hv.congr fun k => ?_)
    simp only [nk] at htk ⊢; rw [htk]
  · refine (tendsto_add_atTop_iff_nat K).1 (hu.congr fun k => ?_)
    simp only [nk] at htk ⊢; rw [htk]

end AO
end GMS
