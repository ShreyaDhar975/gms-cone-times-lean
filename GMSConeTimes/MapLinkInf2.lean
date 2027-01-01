import GMSConeTimes.MapLinkInf1

/-!
# Infinite volume, part 2: the objects of `MapDefs` are the intrinsic objects of `wordMap X`

For an all-matched word `X` (a.s. under `μ_p`), with `M = wordMap X` and `T = wT X`:
orbits, FK loops, complement adjacency, complementary components, bounded components
(= finite components), boundary length, primal components, `SurrPrimal`, `M^∞`, `M^in`, the
loops surrounding the root and the ranked components all coincide with the intrinsic notions
of `MapLinkDefs` applied to the combinatorial map `(M, T)` (with `Bd = Set.Finite`).

**`thm_loop_limit_map`**: Theorem `thm-loop-limit` restated purely in terms of the combinatorial
maps `wordMap (Xⁿ)` and their FK edge sets (the only non-intrinsic ingredient left is the
labelling of darts by `ℤ`, i.e. the exploration path, used to order the loops by nesting and to
break area ties, exactly as in `MapDefs`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

/-! ### Map-language versions of the indexing in `MapDefs` -/

/-- The greatest darts of the loops of `(M, T)` surrounding the root dart `0`. -/
def mSurrMax (M : CombMap ℤ) (T : Set ℤ) : Set ℕ :=
  {K | (mOrbit M T K).Finite ∧ IsGreatest (mOrbit M T K) K ∧
    (0 : ℤ) ∈ mMins M T Set.Finite (mOrbit M T K)}

/-- The `j`-th loop surrounding the root, in nesting order. -/
def mLoopSeq (M : CombMap ℤ) (T : Set ℤ) (j : ℤ) : Set ℤ :=
  mOrbit M T (if 0 ≤ j then (Nat.nth (· ∈ mSurrMax M T) j.toNat : ℤ) else 0)

/-- The `k`-th bounded complementary component of `L`, by decreasing area. -/
def mCompSeq (M : CombMap ℤ) (T : Set ℤ) (L : Set ℤ) (k : ℕ) : Set ℤ :=
  if h : ∃ U, IsMBdd M T Set.Finite L U ∧
      {U' | IsMBdd M T Set.Finite L U' ∧ toLex (U.ncard, sSup U) < toLex (U'.ncard, sSup U')}.ncard = k
  then h.choose else ∅

/-- The conclusion of Theorem `thm-loop-limit` for a sequence of infinite FK maps `(Mⁿ, Tⁿ)`. -/
def MapLoopConclM (Z : ℝ → ℝ × ℝ) (Ms : ℕ → CombMap ℤ) (Ts : ℕ → Set ℤ) : Prop :=
  ∀ σ : ℤ → ℝ, StartEnum Z σ → ∃ b : ℕ → ℤ, ∀ j : ℤ,
    (∀ k : ℕ, (k : ℕ∞) < (SigmaC Z (σ j)).encard →
      Tendsto (fun n => ((mCompSeq (Ms n) (Ts n) (mLoopSeq (Ms n) (Ts n) (j + b n)) k).ncard : ℝ)
          / n) atTop
        (𝓝 (kthC Z (SigmaC Z (σ j)) k - vZ Z (kthC Z (SigmaC Z (σ j)) k))) ∧
      Tendsto (fun n => (mBdryLen (Ms n) (mLoopSeq (Ms n) (Ts n) (j + b n))
          (mCompSeq (Ms n) (Ts n) (mLoopSeq (Ms n) (Ts n) (j + b n)) k) : ℝ) / √(n : ℝ)) atTop
        (𝓝 (edist2 (Z (vZ Z (kthC Z (SigmaC Z (σ j)) k))) (Z (kthC Z (SigmaC Z (σ j)) k))))) ∧
    Tendsto (fun n => ((mMinf (Ms n) (Ts n) Set.Finite (mLoopSeq (Ms n) (Ts n) (j + b n))).ncard
        : ℝ) / n) atTop (𝓝 (∑' t : SigmaC Z (σ j), ((t : ℝ) - vZ Z t))) ∧
    Tendsto (fun n => ((mMins (Ms n) (Ts n) Set.Finite (mLoopSeq (Ms n) (Ts n) (j + b n))).ncard
        : ℝ) / n) atTop (𝓝 (∑' t : SigmaIn Z (σ j), ((t : ℝ) - vZ Z t)))

variable {X : Seq}

/-! ### The identifications -/

theorem gmsl_orbit_eq (hA : AllM X) (k : ℤ) : orbit X k = mOrbit (wordMap X) (wT X) k := by
  unfold orbit mOrbit Reach; rw [gmsl_word_tour_eq hA]

theorem gmsl_isLoop_iff (hA : AllM X) (ℓ : Set ℤ) : IsLoop X ℓ ↔ IsMLoop (wordMap X) (wT X) ℓ := by
  unfold IsLoop IsMLoop; simp only [gmsl_orbit_eq hA]

theorem gmsl_cAdj_eq (hA : AllM X) (ℓ : Set ℤ) : cAdj X ℓ = tAdj (wordMap X) (wT X) ℓ := by
  funext k k'
  unfold cAdj tAdj
  rw [gmsl_word_tour hA, gmsl_word_alpha hA]

theorem gmsl_comp_eq_m (hA : AllM X) (ℓ : Set ℤ) (k : ℤ) :
    comp X ℓ k = mComp (wordMap X) (wT X) ℓ k := by
  unfold comp mComp; rw [gmsl_cAdj_eq hA]

theorem gmsl_isBddComp_eq (hA : AllM X) (ℓ : Set ℤ) :
    IsBddComp X ℓ = IsMBdd (wordMap X) (wT X) Set.Finite ℓ := by
  funext U; unfold IsBddComp IsMBdd; simp only [gmsl_comp_eq_m hA]

theorem gmsl_bdryLen_eq (hA : AllM X) (ℓ U : Set ℤ) :
    bdryLen X ℓ U = mBdryLen (wordMap X) ℓ U := by
  unfold bdryLen mBdryLen; simp only [gmsl_word_alpha hA]

theorem gmsl_primal_eq (hA : AllM X) (ℓ U : Set ℤ) :
    IsPrimalComp X ℓ U ↔ mPrimal (wordMap X) (wT X) ℓ U := by
  unfold IsPrimalComp mPrimal; simp only [gmsl_word_alpha hA]; rfl

theorem gmsl_surrPrimal_eq (hA : AllM X) (ℓ : Set ℤ) :
    SurrPrimal X ℓ ↔ mSurrPrimal (wordMap X) (wT X) Set.Finite ℓ := by
  unfold SurrPrimal mSurrPrimal
  simp only [gmsl_comp_eq_m hA, gmsl_word_alpha hA, Set.not_finite]; rfl

theorem gmsl_Minf_eq (hA : AllM X) (ℓ : Set ℤ) :
    Minf X ℓ = mMinf (wordMap X) (wT X) Set.Finite ℓ := by
  unfold Minf mMinf; simp only [gmsl_comp_eq_m hA]

theorem gmsl_Mins_eq (hA : AllM X) (ℓ : Set ℤ) :
    Mins X ℓ = mMins (wordMap X) (wT X) Set.Finite ℓ := by
  unfold Mins mMins
  simp only [gmsl_Minf_eq hA, gmsl_comp_eq_m hA, gmsl_primal_eq hA, gmsl_surrPrimal_eq hA]

theorem gmsl_surrMax_eq (hA : AllM X) : surrMax X = mSurrMax (wordMap X) (wT X) := by
  unfold surrMax mSurrMax; simp only [gmsl_orbit_eq hA, gmsl_Mins_eq hA]

theorem gmsl_loopSeq_eq (hA : AllM X) : loopSeq X = mLoopSeq (wordMap X) (wT X) := by
  funext j; unfold loopSeq mLoopSeq; rw [gmsl_surrMax_eq hA, gmsl_orbit_eq hA]

theorem gmsl_compSeq_eq (hA : AllM X) : compSeq X = mCompSeq (wordMap X) (wT X) := by
  funext ℓ k; unfold compSeq mCompSeq; simp only [gmsl_isBddComp_eq hA]

/-- Transfer of the conclusion of `thm-loop-limit` to the combinatorial maps. -/
theorem gmsl_concl_map {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} (hA : ∀ n, AllM (Xs n))
    (h : MapLoopConcl Z Xs) :
    MapLoopConclM Z (fun n => wordMap (Xs n)) (fun n => wT (Xs n)) := by
  unfold MapLoopConclM
  simp only [← gmsl_loopSeq_eq (hA _), ← gmsl_compSeq_eq (hA _), ← gmsl_bdryLen_eq (hA _),
    ← gmsl_Minf_eq (hA _), ← gmsl_Mins_eq (hA _)]
  exact h

/-- **Theorem `thm-loop-limit`, map form, in the language of combinatorial maps.** For any
coupling as in `thm-cone-limit`, a.s. the FK maps `(wordMap Xⁿ, wT Xⁿ)` satisfy the conclusion:
areas and boundary lengths of the bounded complementary components of the loops surrounding
the root, and the areas of `M^∞`, `M^in`, converge to the Brownian cone-time quantities. -/
theorem thm_loop_limit_map (CR : Imported.ConeRegular) (MR : Imported.MaximalRegular)
    (LR : Imported.LoopRegular) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (C : Coupling p) (hC : ConeLimitConcl C) :
    ∀ᵐ ω ∂C.P, MapLoopConclM (ZB C.B p ω) (fun n => wordMap (C.Xs n ω))
      (fun n => wT (C.Xs n ω)) := by
  filter_upwards [ae_good CR MR LR hp0 hp C hC] with ω hω
  exact gmsl_concl_map hω.allm hω.mapLoop

end MapLink
end GMS
