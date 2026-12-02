import GMSConeTimes.MapComp2

/-!
# §2 Layer B: areas and boundary lengths for `L(o)`

For an `F`-time `o` with `ℓ = L(o)`:
* `card_Icc_decomp`: `o − φ(o) = |ℓ| + Σ_{maximal bubbles} (i − φ(i))`;
* `Minf_eq`: `M^∞(ℓ) = ℓ ∪ ⋃_{i ∈ Θ(o)} B(i)`, hence `|M^∞(ℓ)| = o − φ(o) − Σ_{I(o)} (i − φ(i))`
  (Lemma `prop-discrete-outer`, formula `eqn-outer-area-discrete`);
* `surrPrimal_iff`: `ℓ` surrounds a primal cluster iff the burger at `φ(o)` is a hamburger
  (`o ∈ 𝓘^R`);
* `isPrimalComp_iff`: the bubble of `i ∈ Θ(o)` is a primal component iff `i ∈ 𝓘^L`;
* `Mins_eq`: `M^in(ℓ)` is `M^∞(ℓ)` minus the bubbles of `Θ(o)` in the direction of `o`;
* `bdryLen_eq`: the boundary length of the bubble of `i ∈ Θ(o)` is `|X(φ(i), i)| + 1`
  (Lemma `prop-cone-loops-discrete`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

/-! ### Counting with `segIdx` -/

lemma segIdx_eq (a b : ℤ) :
    segIdx a b = (List.range (b - a + 1).toNat).map (fun i : ℕ => a + (i : ℤ)) := by
  unfold segIdx
  simp
  generalize List.range (b - a + 1).toNat = l
  induction l <;> simp_all

lemma segIdx_nodup (a b : ℤ) : (segIdx a b).Nodup := by
  rw [segIdx_eq]
  exact (List.nodup_range).map (fun x y h => by simpa using h)

lemma segIdx_toFinset (a b : ℤ) : (segIdx a b).toFinset = Finset.Icc a b := by
  ext k; rw [List.mem_toFinset, LP.mem_segIdx, Finset.mem_Icc]

lemma filter_len (a b : ℤ) (p : ℤ → Bool) :
    ((segIdx a b).filter p).length = ((Finset.Icc a b).filter (fun k => p k = true)).card := by
  rw [← List.toFinset_card_of_nodup ((segIdx_nodup a b).filter p), List.toFinset_filter,
    segIdx_toFinset]

/-! ### Finite sets -/

/-- The maximal bubbles of `(φ(o), o)`. -/
def maxSetO (X : Seq) (o : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X o) o).filter (IsMaxD X (mOf X o) o)

/-- A bubble, as a finite set. -/
def bubF (X : Seq) (i : ℤ) : Finset ℤ := Finset.Icc (mOf X i) (i - 1)

/-- The loop `L(o)`, as a finite set. -/
def Lfin (X : Seq) (o : ℤ) : Finset ℤ := (Finset.Icc (mOf X o) (o - 1)).filter (TopD X o)

/-- `Θ(o)`: maximal bubbles not in `I(o)`. -/
def thetaO (X : Seq) (o : ℤ) : Finset ℤ := (maxSetO X o).filter (fun i => ¬ InI X o i)

/-- `I(o)`. -/
def isetO (X : Seq) (o : ℤ) : Finset ℤ := (maxSetO X o).filter (fun i => InI X o i)

lemma mem_maxSetO {o i : ℤ} : i ∈ maxSetO X o ↔ IsMaxD X (mOf X o) o i := by
  simp only [maxSetO, Finset.mem_filter, Finset.mem_Ioo, and_iff_right_iff_imp]
  intro h; exact ⟨h.2.1.trans h.1.lt, h.2.2.1⟩

lemma bubF_coe (i : ℤ) : (bubF X i : Set ℤ) = bub X i := by
  ext; simp [bubF, bub]

lemma card_bubF {i : ℤ} (hi : IsFT X i) : ((bubF X i).card : ℤ) = i - mOf X i := by
  simp only [bubF, Int.card_Icc]; have := hi.lt; omega

lemma L_eq (hA : AllM X) {o : ℤ} (ho : IsFT X o) : orbit X (mOf X o) = ↑(Lfin X o) := by
  rw [orbit_eq_top hA ho]
  ext k
  simp only [mem_setOf_eq, Lfin, Finset.coe_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h⟩, fun h => h.2⟩

lemma bub_pairwise {o : ℤ} (s : Finset ℤ) (hs : s ⊆ maxSetO X o) :
    (s : Set ℤ).PairwiseDisjoint (bubF X) := by
  intro i hi i' hi' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk hk'
  simp only [bubF, Finset.mem_Icc] at hk hk'
  rcases maxD_disjoint (mem_maxSetO.1 (hs hi)) (mem_maxSetO.1 (hs hi')) hne with h | h <;> omega

lemma L_disj_bubs (hA : AllM X) {o : ℤ} (ho : IsFT X o) (s : Finset ℤ) (hs : s ⊆ maxSetO X o) :
    Disjoint (Lfin X o) (s.biUnion (bubF X)) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk'
  have := top_notin_bub (mem_maxSetO.1 (hs hi)) (Finset.mem_filter.1 hk).2
  rw [← bubF_coe] at this
  exact this hki

/-- **The decomposition of the bubble of `o`.** -/
theorem card_Icc_decomp (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    o - mOf X o = ((Lfin X o).card : ℤ) + ∑ i ∈ maxSetO X o, (i - mOf X i) := by
  have hdec : Finset.Icc (mOf X o) (o - 1) = Lfin X o ∪ (maxSetO X o).biUnion (bubF X) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hk
      rw [Finset.mem_Icc] at hk
      by_cases ht : TopD X o k
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hk, ht⟩)
      · right
        have hex : ∃ i', IsFT X i' ∧ mOf X o < mOf X i' ∧ mOf X i' ≤ k ∧ k < i' := by
          by_contra hno; exact ht ⟨hk.1, hk.2, hno⟩
        obtain ⟨i', hmax, h1, h2⟩ := exists_maxsub ho hk.2 hex
        exact ⟨i', mem_maxSetO.2 hmax, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩
    · rintro (h | ⟨i, hi, hk⟩)
      · exact (Finset.mem_filter.1 h).1
      · have hmax := mem_maxSetO.1 hi
        simp only [bubF, Finset.mem_Icc] at hk ⊢
        have := hmax.2.1; have := hmax.2.2.1
        exact ⟨by omega, by omega⟩
  have hc := congrArg Finset.card hdec
  rw [Finset.card_union_of_disjoint (L_disj_bubs hA ho _ le_rfl),
    Finset.card_biUnion (bub_pairwise _ le_rfl), Int.card_Icc] at hc
  have hmo := ho.lt
  have hsum : ((∑ i ∈ maxSetO X o, (bubF X i).card : ℕ) : ℤ) = ∑ i ∈ maxSetO X o, (i - mOf X i) := by
    push_cast
    exact Finset.sum_congr rfl fun i hi => card_bubF (mem_maxSetO.1 hi).1
  omega

/-! ### `M^∞` -/

lemma mem_thetaO {o i : ℤ} : i ∈ thetaO X o ↔ IsMaxD X (mOf X o) o i ∧ ¬ InI X o i := by
  simp only [thetaO, Finset.mem_filter, mem_maxSetO]

theorem Minf_eq (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    Minf X (orbit X (mOf X o)) = ↑(Lfin X o ∪ (thetaO X o).biUnion (bubF X)) := by
  ext k
  simp only [Minf, mem_union, mem_setOf_eq, Finset.coe_union, Finset.coe_biUnion,
    Finset.mem_coe, mem_iUnion, exists_prop]
  constructor
  · rintro (h | ⟨hk, hfin⟩)
    · left; rw [L_eq hA ho] at h; exact h
    · right
      obtain ⟨i', hmax, hNL, hkB⟩ := (comp_finite_iff hA ho hk).1 hfin
      refine ⟨i', mem_thetaO.2 ⟨hmax, fun h => hNL ((lowOuter_iff hA ho hmax).2 h)⟩, ?_⟩
      exact (show k ∈ (bubF X i' : Set ℤ) by rw [bubF_coe]; exact hkB)
  · rintro (h | ⟨i, hi, hk⟩)
    · left; rw [L_eq hA ho]; exact h
    · right
      obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
      replace hk : k ∈ bub X i := by rw [← bubF_coe]; exact hk
      have hnot : k ∉ orbit X (mOf X o) := Set.disjoint_left.1 (bub_disj_L hA ho hmax) hk
      exact ⟨hnot, (comp_finite_iff hA ho hnot).2
        ⟨i, hmax, fun h => hnI ((lowOuter_iff hA ho hmax).1 h), hk⟩⟩

theorem card_Minf (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    ((Minf X (orbit X (mOf X o))).ncard : ℤ) =
      o - mOf X o - ∑ i ∈ isetO X o, (i - mOf X i) := by
  have hsub : thetaO X o ⊆ maxSetO X o := Finset.filter_subset _ _
  rw [Minf_eq hA ho, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint (L_disj_bubs hA ho (thetaO X o) hsub),
    Finset.card_biUnion (bub_pairwise (thetaO X o) hsub), card_Icc_decomp hA ho]
  have hsplit := Finset.sum_filter_add_sum_filter_not (maxSetO X o) (fun i => InI X o i)
    (fun i => i - mOf X i)
  have hT : ((∑ i ∈ thetaO X o, (bubF X i).card : ℕ) : ℤ) = ∑ i ∈ thetaO X o, (i - mOf X i) := by
    push_cast
    exact Finset.sum_congr rfl fun i hi => card_bubF (mem_thetaO.1 hi).1.1
  simp only [isetO, thetaO] at hsplit hT ⊢
  push_cast at hT ⊢
  linarith

end FK
end GMS
