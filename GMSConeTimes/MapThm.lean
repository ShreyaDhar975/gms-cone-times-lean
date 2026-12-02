import GMSConeTimes.MapRank

/-!
# **Theorem `thm-loop-limit`** (map form)

Let `(Mⁿ, e₀ⁿ, Sⁿ)` be the infinite-volume FK planar map encoded by `Xⁿ` under Sheffield's
bijection (`MapDefs`). Its objects are:
* `loopSeq Xⁿ j = ℓⱼⁿ`, the loops surrounding the root edge, in nesting order;
* `compSeq Xⁿ ℓ k = U_{j,k}ⁿ`, the bounded complementary components of `ℓ` by decreasing area;
* `Minf`, `Mins`, `bdryLen` for `M_j^{n,∞}`, `M_j^{n,in}` and `Len(∂U)`.

For any coupling of the `Xⁿ` with `Z` satisfying the conclusion of `thm-cone-limit`, almost
surely, for every enumeration `σ` of the run starts there is an index shift `bⁿ` such that, for
each `j ∈ ℤ`:
* for each `k < #Σⱼ`, with `s = s_{j,k}`:
  - `n⁻¹ Area(U^n_{j+bⁿ,k}) → s − v(s)`;
  - `n^{−1/2} Len(∂U^n_{j+bⁿ,k}) → |Z(v(s)) − Z(s)|`;
* `n⁻¹ Area(M^{n,∞}_{j+bⁿ}) → Σ_{t ∈ Σⱼ} (t − v(t))`;
* `n⁻¹ Area(M^{n,in}_{j+bⁿ}) → Σ_{t ∈ Σⱼ^{in}} (t − v(t))`.

`thm_loop_limit'` combines it with the coupling of `thm_cone_limit`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

/-- The conclusion of Theorem `thm-loop-limit` for the FK maps encoded by `Xⁿ`. -/
def MapLoopConcl (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ σ : ℤ → ℝ, StartEnum Z σ → ∃ b : ℕ → ℤ, ∀ j : ℤ,
    (∀ k : ℕ, (k : ℕ∞) < (SigmaC Z (σ j)).encard →
      Tendsto (fun n => ((compSeq (Xs n) (loopSeq (Xs n) (j + b n)) k).ncard : ℝ) / n) atTop
        (𝓝 (kthC Z (SigmaC Z (σ j)) k - vZ Z (kthC Z (SigmaC Z (σ j)) k))) ∧
      Tendsto (fun n => (bdryLen (Xs n) (loopSeq (Xs n) (j + b n))
          (compSeq (Xs n) (loopSeq (Xs n) (j + b n)) k) : ℝ) / √(n : ℝ)) atTop
        (𝓝 (edist2 (Z (vZ Z (kthC Z (SigmaC Z (σ j)) k))) (Z (kthC Z (SigmaC Z (σ j)) k))))) ∧
    Tendsto (fun n => ((Minf (Xs n) (loopSeq (Xs n) (j + b n))).ncard : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaC Z (σ j), ((t : ℝ) - vZ Z t))) ∧
    Tendsto (fun n => ((Mins (Xs n) (loopSeq (Xs n) (j + b n))).ncard : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaIn Z (σ j), ((t : ℝ) - vZ Z t)))

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

set_option maxHeartbeats 2000000 in
theorem _root_.GMS.LP.Good.mapLoop (G : Good Z Xs) : MapLoopConcl Z Xs := by
  intro σ E
  obtain ⟨b, hb⟩ := G.inner_outer E
  refine ⟨fun n => b n + (excSet (Xs n)).ncard, fun j => ?_⟩
  have hs := E.start j
  obtain ⟨S, hcnt⟩ := hb j
  have hIt : ∀ t, ∃ It : ℕ → ℤ, t ∈ MaxC Z (σ j) →
      MaxApprox Z Xs (fun n => thetaD (Xs n) (j + b n)) t It := by
    intro t
    by_cases ht : t ∈ MaxC Z (σ j)
    · obtain ⟨It, h⟩ := G.max_approx hs S ht
      exact ⟨It, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose It hIt using hIt
  -- the loop of index `j + b'ⁿ` is `L(θ_{j+bⁿ})`
  have hL : ∀ᶠ n in atTop, loopSeq (Xs n) (j + (b n + (excSet (Xs n)).ncard)) =
      orbit (Xs n) (mOf (Xs n) (thetaD (Xs n) (j + b n))) ∧
      IsFT (Xs n) (thetaD (Xs n) (j + b n)) := by
    filter_upwards [S.ev, hcnt] with n h1 h2
    obtain ⟨hsw, hnx, -, -⟩ := h1
    have := loopSeq_eq (G.allm n) hsw hnx
    have e : j + (b n + ((excSet (Xs n)).ncard : ℤ)) =
        (cnt (Xs n) (iotaD (Xs n) (j + b n)) : ℤ) + (excSet (Xs n)).ncard := by
      rw [h2]; ring
    exact ⟨by rw [e, this], hnx.1.1⟩
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have heq := G.comp_eq hs (fun n => j + b n) S It hIt hk
    have hSigM : SigmaC Z (σ j) ⊆ MaxC Z (σ j) := fun t ht => ht.1
    obtain ⟨s, hsSig, hsfin, hscard⟩ := G.rank_exists hs hSigM (G.lengths_inj hs hSigM) k hk
    rw [kthC_eq (G.lengths_inj hs hSigM) hsSig hsfin hscard] at heq ⊢
    have M := hIt s (hSigM hsSig)
    -- eventually the component is the bubble of `Iₛⁿ`
    have hcomp : ∀ᶠ n in atTop,
        compSeq (Xs n) (loopSeq (Xs n) (j + (b n + (excSet (Xs n)).ncard))) k = bub (Xs n) (It s n)
        ∧ It s n ∈ thetaO (Xs n) (thetaD (Xs n) (j + b n)) ∧
        loopSeq (Xs n) (j + (b n + (excSet (Xs n)).ncard)) =
          orbit (Xs n) (mOf (Xs n) (thetaD (Xs n) (j + b n))) ∧
        IsFT (Xs n) (thetaD (Xs n) (j + b n)) := by
      filter_upwards [heq, hL] with n h1 h2
      obtain ⟨-, hmem, hrank⟩ := h1
      rw [thetaSet_eq] at hmem hrank
      refine ⟨?_, hmem, h2.1, h2.2⟩
      rw [h2.1]
      exact compSeq_eq (G.allm n) h2.2 hmem hrank
    constructor
    · refine (area_tendsto M.lim M.limm).congr' ?_
      filter_upwards [hcomp] with n hn
      rw [hn.1, ncard_bub (mem_thetaO.1 hn.2.1).1.1]
      have := (mem_thetaO.1 hn.2.1).1.1.lt
      have h0 : (0 : ℤ) ≤ It s n - mOf (Xs n) (It s n) := by omega
      have e : (((It s n - mOf (Xs n) (It s n)).toNat : ℕ) : ℝ) =
          ((It s n - mOf (Xs n) (It s n) : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [e]
    · refine M.liml.congr' ?_
      filter_upwards [hcomp] with n hn
      rw [hn.1, hn.2.2.1, bdryLen_eq (G.allm n) hn.2.2.2 hn.2.1]
  · refine (G.areaInf_tendsto hs (fun n => j + b n) S It hIt).congr' ?_
    filter_upwards [hL] with n hn
    rw [hn.1, areaInf_eq (G.allm n) hn.2]
    push_cast; rfl
  · refine (G.areaIn_tendsto hs (fun n => j + b n) S It hIt).congr' ?_
    filter_upwards [hL] with n hn
    rw [hn.1, areaIn_eq (G.allm n) hn.2]
    push_cast; rfl

/-- **Theorem `thm-loop-limit`**, for any coupling as in `thm-cone-limit`. -/
theorem thm_loop_limit (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular)
    (LR : Imported.LoopRegular) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (C : Coupling p) (hC : ConeLimitConcl C) :
    ∀ᵐ ω ∂C.P, MapLoopConcl (ZB C.B p ω) (fun n => C.Xs n ω) := by
  filter_upwards [ae_good CR MR LR hp0 hp C hC] with ω hω
  exact hω.mapLoop

/-- **Theorem `thm-loop-limit`**, with the coupling of `thm_cone_limit`. -/
theorem thm_loop_limit' (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (CR : Imported.ConeRegular)
    (MR : Imported.MaximalRegular) (LR : Imported.LoopRegular) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ConeLimitConcl C ∧
      ∀ᵐ ω ∂C.P, MapLoopConcl (ZB C.B p ω) (fun n => C.Xs n ω) := by
  obtain ⟨C, hC, -⟩ := thm_loop_limit_word' Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR p
    hp0 hp
  exact ⟨C, hC, thm_loop_limit CR MR LR hp0 hp C hC⟩

end FK
end GMS
