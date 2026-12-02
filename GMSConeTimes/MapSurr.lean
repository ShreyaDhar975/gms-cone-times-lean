import GMSConeTimes.MapLen

/-!
# §2 Layer B: the loops surrounding the root edge (Lemmas `prop-discrete-inner`,
`prop-discrete-outer`)

* `orbit_last`: `L(o)` is also the orbit of `o − 1`, its greatest element.
* `switch_surr`: for a switch time `ι` with successor `θ`, the loop `L(θ)` surrounds the root
  edge.
* `surr_classify`: a loop surrounding the root edge is `L(θ)` for such a pair, or it is
  exceptional. An exceptional loop is `L(o)` where `0` is top-level in `o`, and every root
  element below `o` is `0`. There are at most two of them, all below every `θ`.
* **`loopSeq_eq`**: with `c = #exceptions`, `ℓ_{cnt ι + c} = L(θ)`.
* **`compSeq_eq`**: the `k`-th bounded complementary component of `L(o)` is the bubble of the
  element of `Θ(o)` of rank `k` (same lexicographic order: area, then greatest index).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

lemma mem_bubF {i k : ℤ} : k ∈ bubF X i ↔ k ∈ bub X i := by simp [bubF, bub]

lemma orbit_last (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    orbit X (o - 1) = orbit X (mOf X o) := by
  have h1 : Reach X (o - 1) (mOf X o) := ⟨1, by simp [loopNext_o ho.match ho.1]⟩
  have h2 : Reach X (mOf X o) (o - 1) := by
    have : o - 1 ∈ orbit X (mOf X o) := by rw [orbit_eq_top hA ho]; exact topD_last ho
    exact this
  exact Set.Subset.antisymm (orbit_subset h2) (orbit_subset h1)

lemma greatest_L (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    IsGreatest (orbit X (mOf X o)) (o - 1) := by
  rw [orbit_eq_top hA ho]; exact ⟨topD_last ho, fun k hk => hk.2.1⟩

/-- The predecessor of `θ` in the root chain is a maximal bubble of `θ`. -/
lemma pred_maxD {ι θ : ℤ} (hι : ι ∈ RootD X) (hn : IsNextD X ι θ) :
    IsMaxD X (mOf X θ) θ ι := by
  have hθ := hn.1
  refine ⟨hι.1, chain_nested hι hθ hn.2.1, hn.2.1, ?_⟩
  rintro ⟨i', hi', h1, h2, h3, h4⟩
  have hR : i' ∈ RootD X := ⟨hi', by have := hι.2.1; omega, by have := hι.2.2; omega⟩
  have := hn.2.2 i' hR h4
  omega

lemma mem_Mins_of {o : ℤ} (hA : AllM X) (ho : IsFT X o) {k : ℤ}
    (h : TopD X o k ∨ ∃ i, i ∈ thetaO X o ∧ fdir X i ≠ fdir X o ∧ k ∈ bub X i) :
    k ∈ Mins X (orbit X (mOf X o)) := by
  rw [Mins_eq hA ho]
  simp only [Finset.coe_union, Finset.coe_biUnion, mem_union, Finset.mem_coe, mem_iUnion,
    exists_prop, Finset.mem_filter]
  rcases h with h | ⟨i, hi, hne, hk⟩
  · left; exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h.1, h.2.1⟩, h⟩
  · right; exact ⟨i, ⟨hi, hne⟩, mem_bubF.2 hk⟩

/-- **`L(θ)` surrounds the root edge** for a switch time `ι` with successor `θ`. -/
theorem switch_surr (hA : AllM X) {ι θ : ℤ} (hι : IsSwitchD X ι) (hn : IsNextD X ι θ) :
    1 ≤ θ ∧ (θ - 1).toNat ∈ surrMax X := by
  have hθ := hn.1
  have hθ1 : 1 ≤ θ := by have := hι.1.2.2; have := hn.2.1; omega
  refine ⟨hθ1, ?_⟩
  have hK : (((θ - 1).toNat : ℕ) : ℤ) = θ - 1 := by omega
  have hmax := pred_maxD hι.1 hn
  have hdir : fdir X θ ≠ fdir X ι := by
    obtain ⟨θ', hn', hd⟩ := hι.2
    rw [hn.unique hn']; exact hd
  simp only [surrMax, mem_setOf_eq, hK, orbit_last hA hθ.1]
  refine ⟨orbit_finite hA hθ.1, greatest_L hA hθ.1, mem_Mins_of hA hθ.1 ?_⟩
  rcases eq_or_lt_of_le hι.1.2.2 with e | e
  · left; rw [e]; exact topD_after hθ.1 hmax
  · right
    refine ⟨ι, mem_thetaO.2 ⟨hmax, fun h => hdir h.1.symm⟩, hdir.symm, ?_⟩
    exact ⟨hι.1.2.1, by omega⟩

/-- `ℓ` surrounds the root edge and is not of the form `L(θ)`: the exceptional loops. -/
def ExcK (X : Seq) (K : ℕ) : Prop :=
  K ∈ surrMax X ∧ ¬ ∃ ι, IsSwitchD X ι ∧ IsNextD X ι ((K : ℤ) + 1)

/-- **Classification** of the loops surrounding the root edge. -/
theorem surr_classify (hA : AllM X) {K : ℕ} (hK : K ∈ surrMax X) :
    IsFT X ((K : ℤ) + 1) ∧ orbit X K = orbit X (mOf X ((K : ℤ) + 1)) ∧
      ((∃ ι, IsSwitchD X ι ∧ IsNextD X ι ((K : ℤ) + 1)) ∨
        (TopD X ((K : ℤ) + 1) 0 ∧ ∀ k ∈ RootD X, k < (K : ℤ) + 1 → k = 0)) := by
  obtain ⟨hfin, hgr, h0⟩ := hK
  obtain ⟨o, ho, horb, hgo⟩ := orbit_finite_iff hA hfin
  have hKo : (K : ℤ) = o - 1 := hgr.unique hgo
  have hoK : o = (K : ℤ) + 1 := by omega
  subst hoK
  refine ⟨ho, horb, ?_⟩
  rw [horb, Mins_eq hA ho] at h0
  simp only [Finset.coe_union, Finset.coe_biUnion, mem_union, Finset.mem_coe, mem_iUnion,
    exists_prop, Finset.mem_filter] at h0
  set o := (K : ℤ) + 1
  rcases h0 with h | ⟨i, ⟨hi, hne⟩, hk⟩
  · right
    have ht := (Finset.mem_filter.1 h).2
    refine ⟨ht, fun k hk hko => ?_⟩
    have hkn := chain_nested hk ⟨ho, ht.1, by have := ht.2.1; omega⟩ hko
    by_contra hk0
    have hk1 : 1 ≤ k := by have := hk.2.2; omega
    exact ht.2.2 ⟨k, hk.1, hkn, hk.2.1, by omega⟩
  · left
    obtain ⟨hmax, -⟩ := mem_thetaO.1 hi
    rw [mem_bubF] at hk
    have hiR : i ∈ RootD X := ⟨hmax.1, hk.1, by have := hk.2; omega⟩
    have hoR : o ∈ RootD X := ⟨ho, by have := hmax.2.1; have := hk.1; omega,
      by have := hmax.2.2.1; have := hk.2; omega⟩
    refine ⟨i, ⟨hiR, o, ⟨hoR, hmax.2.2.1, fun k hk hik => ?_⟩, hne.symm⟩, ⟨hoR, hmax.2.2.1,
      fun k hk hik => ?_⟩⟩
    all_goals
      by_contra hko
      push Not at hko
      have h1 := chain_nested hiR hk hik
      have h2 := chain_nested hk hoR hko
      exact hmax.2.2.2 ⟨k, hk.1, h2, hko, h1, hik⟩

end FK
end GMS
