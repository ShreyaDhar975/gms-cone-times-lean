import GMSConeTimes.MapSurr2

/-!
# §2 Layer B: ranks of components, and the Layer A identifications

* `isBddComp_iff`: the bounded complementary components of `L(o)` are the bubbles of `Θ(o)`.
* **`compSeq_eq`**: the `k`-th component (decreasing area, then greatest Q-edge) is the bubble of
  the element of `Θ(o)` of rank `k` for `(i − φ(i), i)`.
* `thetaSet_eq`, `iset_eq'`: Layer A's `Θⱼ`, `Iⱼ` are `Θ(θⱼ)`, `I(θⱼ)`.
* **`areaInf_eq`**, **`areaIn_eq`**: Layer A's `Area(M^∞)`, `Area(M^in)` are the areas of the
  map's `M^∞(ℓ)`, `M^in(ℓ)` for `ℓ = L(θⱼ)`. This is the content of
  Lemmas `prop-discrete-outer` and `prop-discrete-components`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

lemma isBddComp_iff (hA : AllM X) {o : ℤ} (ho : IsFT X o) {U : Set ℤ} :
    IsBddComp X (orbit X (mOf X o)) U ↔ ∃ i ∈ thetaO X o, U = bub X i := by
  constructor
  · rintro ⟨k, hk, rfl, hfin⟩
    obtain ⟨i', hmax, hNL, hkB⟩ := (comp_finite_iff hA ho hk).1 hfin
    exact ⟨i', mem_thetaO.2 ⟨hmax, fun h => hNL ((lowOuter_iff hA ho hmax).2 h)⟩,
      comp_bubble hA ho hmax hNL hkB⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
    have hNL : ¬ LowOuter X o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
    have hk : mOf X i ∈ bub X i := ⟨le_rfl, by have := hmax.1.lt; omega⟩
    have hnot := Set.disjoint_left.1 (bub_disj_L hA ho hmax) hk
    refine ⟨mOf X i, hnot, (comp_bubble hA ho hmax hNL hk).symm, Set.finite_Icc _ _⟩

lemma ncard_bub {i : ℤ} (hi : IsFT X i) : (bub X i).ncard = (i - mOf X i).toNat := by
  rw [← bubF_coe, Set.ncard_coe_finset, bubF, Int.card_Icc]; congr 1; ring

lemma sSup_bub {i : ℤ} (hi : IsFT X i) : sSup (bub X i) = i - 1 := by
  have := hi.lt
  exact csSup_Icc (by omega)

/-- The lexicographic keys agree. -/
lemma key_iff {a b : ℤ} (ha : IsFT X a) (hb : IsFT X b) :
    toLex ((bub X a).ncard, sSup (bub X a)) < toLex ((bub X b).ncard, sSup (bub X b)) ↔
      toLex (a - mOf X a, a) < toLex (b - mOf X b, b) := by
  rw [ncard_bub ha, ncard_bub hb, sSup_bub ha, sSup_bub hb, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  have h1 := ha.lt
  have h2 := hb.lt
  simp only [ofLex_toLex]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, by omega⟩

lemma bub_inj {a b : ℤ} (ha : IsFT X a) (hb : IsFT X b) (h : bub X a = bub X b) : a = b := by
  have := congrArg sSup h
  rw [sSup_bub ha, sSup_bub hb] at this
  omega

/-- **The `k`-th bounded complementary component.** -/
theorem compSeq_eq (hA : AllM X) {o : ℤ} (ho : IsFT X o) {i : ℤ} (hi : i ∈ thetaO X o) {k : ℕ}
    (hk : ((thetaO X o).filter (fun i' =>
      toLex (i - mOf X i, i) < toLex (i' - mOf X i', i'))).card = k) :
    compSeq X (orbit X (mOf X o)) k = bub X i := by
  set ℓ := orbit X (mOf X o)
  have hFT : ∀ a ∈ thetaO X o, IsFT X a := fun a ha => (mem_thetaO.1 ha).1.1
  -- the rank set of a bubble
  have hR : ∀ a ∈ thetaO X o, {U' | IsBddComp X ℓ U' ∧
      toLex ((bub X a).ncard, sSup (bub X a)) < toLex (U'.ncard, sSup U')} =
      ↑(((thetaO X o).filter (fun i' => toLex (a - mOf X a, a) < toLex (i' - mOf X i', i'))).image
        (bub X)) := by
    intro a ha
    ext U
    simp only [mem_setOf_eq, Finset.coe_image, Finset.coe_filter, mem_image]
    constructor
    · rintro ⟨hU, hlt⟩
      obtain ⟨b, hb, rfl⟩ := (isBddComp_iff hA ho).1 hU
      exact ⟨b, ⟨hb, (key_iff (hFT a ha) (hFT b hb)).1 hlt⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩
      exact ⟨(isBddComp_iff hA ho).2 ⟨b, hb, rfl⟩, (key_iff (hFT a ha) (hFT b hb)).2 hlt⟩
  have hRc : ∀ a ∈ thetaO X o, {U' | IsBddComp X ℓ U' ∧
      toLex ((bub X a).ncard, sSup (bub X a)) < toLex (U'.ncard, sSup U')}.ncard =
      ((thetaO X o).filter (fun i' => toLex (a - mOf X a, a) <
        toLex (i' - mOf X i', i'))).card := by
    intro a ha
    rw [hR a ha, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro x hx y hy e
    exact bub_inj (hFT x (Finset.mem_filter.1 hx).1) (hFT y (Finset.mem_filter.1 hy).1) e
  have hex : ∃ U, IsBddComp X ℓ U ∧ {U' | IsBddComp X ℓ U' ∧
      toLex (U.ncard, sSup U) < toLex (U'.ncard, sSup U')}.ncard = k :=
    ⟨bub X i, (isBddComp_iff hA ho).2 ⟨i, hi, rfl⟩, by rw [hRc i hi, hk]⟩
  unfold compSeq
  rw [dif_pos hex]
  obtain ⟨hU, hUk⟩ := hex.choose_spec
  obtain ⟨a, ha, haU⟩ := (isBddComp_iff hA ho).1 hU
  rw [haU] at hUk ⊢
  rw [hRc a ha] at hUk
  have h1 := kthD_eq (f := fun i => i - mOf X i) ha hUk
  have h2 := kthD_eq (f := fun i => i - mOf X i) hi hk
  rw [h1] at h2
  rw [h2]

/-! ### Layer A identifications -/

lemma maxSet_eq' (X : Seq) (J : ℤ) : maxSet X J = maxSetO X (thetaD X J) := by
  ext i; unfold maxSet maxSetO thetaTD; rw [Finset.mem_filter]

lemma iset_eq' (X : Seq) (J : ℤ) : LP.Iset X J = isetO X (thetaD X J) := by
  ext i
  unfold LP.Iset isetO
  rw [Finset.mem_filter, Finset.mem_filter, maxSet_eq']
  simp only [InI, thetaTD]

lemma thetaSet_eq (X : Seq) (J : ℤ) : ThetaSet X J = thetaO X (thetaD X J) := by
  ext i
  unfold ThetaSet thetaO
  rw [Finset.mem_sdiff, Finset.mem_filter, iset_eq', maxSet_eq']
  unfold isetO
  rw [Finset.mem_filter]
  tauto

theorem areaInf_eq (hA : AllM X) {J : ℤ} (hθ : IsFT X (thetaD X J)) :
    areaInf X J = ((Minf X (orbit X (mOf X (thetaD X J)))).ncard : ℤ) := by
  rw [card_Minf hA hθ, areaInf, iset_eq']
  simp only [areaD, thetaTD]

theorem areaIn_eq (hA : AllM X) {J : ℤ} (hθ : IsFT X (thetaD X J)) :
    areaIn X J = ((Mins X (orbit X (mOf X (thetaD X J)))).ncard : ℤ) := by
  rw [card_Mins hA hθ, ← areaInf_eq hA hθ, areaIn, thetaSet_eq]
  simp only [areaD]

end FK
end GMS
