import GMSConeTimes.LoopComp

/-!
# **Theorem `thm-loop-limit`**, word form (Layer A of §2)

For any coupling of the words `Xⁿ` with `Z` satisfying the conclusion of `thm-cone-limit`
(items (1)–(4) with `𝒬 = ℚ`), almost surely the following holds. For every enumeration
`σ : ℤ → ℝ` of the run starts (the paper's `{σⱼ}_{j∈ℤ}`), there is an index shift `bⁿ` such that
for each `j ∈ ℤ`:
* (`eqn-component-conv`) for each `k` with `k < #Σⱼ`, the `k`-th bounded complementary component
  `U_{j+bⁿ,k}` of the loop `ℓ_{j+bⁿ}` (decreasing area, counted from `0`) satisfies
  `n⁻¹ Area → s_{j,k} − v(s_{j,k})` and `n^{−1/2} Len(∂U) → |Z(v(s_{j,k})) − Z(s_{j,k})|`;
* (`eqn-full-conv`) `n⁻¹ Area(M_{j+bⁿ}^∞) → Σ_{t ∈ Σⱼ} (t − v(t))`;
* (`eqn-in-conv`) `n⁻¹ Area(M_{j+bⁿ}^{in}) → Σ_{t ∈ Σⱼ^{in}} (t − v(t))`.

The discrete objects are those of `LoopDefs`, read off from the word by
Lemmas `prop-cone-loops-discrete`–`prop-discrete-components`. Layer B identifies them with the
FK-map objects.

Imports used:
* those of `thm_cone_limit` (only for `thm_loop_limit_word'`);
* `Imported.ConeRegular` and `Imported.MaximalRegular` (a.s. path properties of `Z`);
* `Imported.LoopRegular` (the path facts of §2.4 stated without proof in the paper).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

/-- The conclusion of Theorem `thm-cone-limit` (items (1)–(4), `𝒬 = ℚ`) for a coupling. -/
def ConeLimitConcl {p : unitInterval} (C : Coupling p) : Prop :=
  ∀ᵐ ω ∂C.P,
    TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (ZB C.B p ω) atTop ∧
    Item2 (ZB C.B p ω) (fun n => C.Xs n ω) ∧ Item3 (ZB C.B p ω) (fun n => C.Xs n ω) ∧
    Item4 (ZB C.B p ω) (fun n => C.Xs n ω)

lemma ae_allM_all {p : unitInterval} (C : Coupling p) : ∀ᵐ ω ∂C.P, ∀ n, AllM (C.Xs n ω) := by
  rw [ae_all_iff]
  intro n
  have h := ae_allM p
  rw [← C.hlaw n] at h
  exact ae_of_ae_map (C.hXm n).aemeasurable h

theorem ae_good (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular)
    (LR : Imported.LoopRegular) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (C : Coupling p) (hC : ConeLimitConcl C) :
    ∀ᵐ ω ∂C.P, Good (ZB C.B p ω) (fun n => C.Xs n ω) := by
  filter_upwards [hC, CR C.P C.B C.hB C.hind p hp0 hp, MR C.P C.B C.hB C.hind p hp0 hp,
    LR C.P C.B C.hB C.hind p hp0 hp, ae_continuous_ZB C.B C.hB p, ae_noflex_all C, ae_allM_all C]
    with ω h1 h2 h3 h4 h5 h6 h7
  exact ⟨h5, h2, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h6, h7, h1.1, h1.2.1,
    h1.2.2.1, h1.2.2.2⟩

/-- The conclusion of Theorem `thm-loop-limit` (word form) for one realization. -/
def LoopConcl (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ σ : ℤ → ℝ, StartEnum Z σ → ∃ b : ℕ → ℤ, ∀ j : ℤ,
    (∀ k : ℕ, (k : ℕ∞) < (SigmaC Z (σ j)).encard →
      Tendsto (fun n => (areaD (Xs n) (compD (Xs n) (j + b n) k) : ℝ) / n) atTop
        (𝓝 (kthC Z (SigmaC Z (σ j)) k - vZ Z (kthC Z (SigmaC Z (σ j)) k))) ∧
      Tendsto (fun n => (lenD (Xs n) (compD (Xs n) (j + b n) k) : ℝ) / √(n : ℝ)) atTop
        (𝓝 (edist2 (Z (vZ Z (kthC Z (SigmaC Z (σ j)) k))) (Z (kthC Z (SigmaC Z (σ j)) k))))) ∧
    Tendsto (fun n => (areaInf (Xs n) (j + b n) : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaC Z (σ j), ((t : ℝ) - vZ Z t))) ∧
    Tendsto (fun n => (areaIn (Xs n) (j + b n) : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaIn Z (σ j), ((t : ℝ) - vZ Z t)))

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

theorem Good.loop (G : Good Z Xs) : LoopConcl Z Xs := by
  classical
  intro σ E
  obtain ⟨b, hb⟩ := G.inner_outer E
  refine ⟨b, fun j => ?_⟩
  have hs := E.start j
  have S := (hb j).1
  have hIt : ∀ t, ∃ It : ℕ → ℤ, t ∈ MaxC Z (σ j) →
      MaxApprox Z Xs (fun n => thetaD (Xs n) (j + b n)) t It := by
    intro t
    by_cases ht : t ∈ MaxC Z (σ j)
    · obtain ⟨It, h⟩ := G.max_approx hs S ht
      exact ⟨It, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose It hIt using hIt
  refine ⟨fun k hk => ?_, G.areaInf_tendsto hs (fun n => j + b n) S It hIt,
    G.areaIn_tendsto hs (fun n => j + b n) S It hIt⟩
  have heq := G.comp_eq hs (fun n => j + b n) S It hIt hk
  have hSigM : SigmaC Z (σ j) ⊆ MaxC Z (σ j) := fun t ht => ht.1
  obtain ⟨s, hsSig, hsfin, hscard⟩ := G.rank_exists hs hSigM (G.lengths_inj hs hSigM) k hk
  rw [kthC_eq (G.lengths_inj hs hSigM) hsSig hsfin hscard] at heq ⊢
  have M := hIt s (hSigM hsSig)
  constructor
  · refine (area_tendsto M.lim M.limm).congr' ?_
    filter_upwards [heq] with n hn
    rw [hn.1]; rfl
  · refine M.liml.congr' ?_
    filter_upwards [heq] with n hn
    rw [hn.1]

/-- **Theorem `thm-loop-limit`** (word form), for any coupling as in `thm-cone-limit`. -/
theorem thm_loop_limit_word (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular)
    (LR : Imported.LoopRegular) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (C : Coupling p) (hC : ConeLimitConcl C) :
    ∀ᵐ ω ∂C.P, LoopConcl (ZB C.B p ω) (fun n => C.Xs n ω) := by
  filter_upwards [ae_good CR MR LR hp0 hp C hC] with ω hω
  exact hω.loop

/-- **Theorem `thm-loop-limit`** (word form), with the coupling of `thm_cone_limit`. -/
theorem thm_loop_limit_word' (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (CR : Imported.ConeRegular)
    (MR : Imported.MaximalRegular) (LR : Imported.LoopRegular) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ConeLimitConcl C ∧
      ∀ᵐ ω ∂C.P, LoopConcl (ZB C.B p ω) (fun n => C.Xs n ω) := by
  obtain ⟨C, hC⟩ := thm_cone_limit Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR p hp0 hp
  have hC' : ConeLimitConcl C := by
    filter_upwards [hC] with ω h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  exact ⟨C, hC', thm_loop_limit_word CR MR LR hp0 hp C hC'⟩

end LP
end GMS
