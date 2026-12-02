import GMSConeTimes.MapArea

/-!
# §2 Layer B: cluster types, `M^in`, and boundary lengths for `L(o)`

* `link_cases`: a boundary diagonal between a maximal bubble and `L(o)` is the `F`-diagonal of
  the bubble, or the diagonal of an outer order matched inside `(φ(o), φ(i'))`.
* `isPrimalComp_iff`, `surrPrimal_iff`, `Mins_eq`, `card_Mins`.
* `orders_len_eq_outer`: `|X(φ(i), i)|` is the number of outer orders (P3).
* `bdryLen_eq`: `Len(∂B(i)) = |X(φ(i), i)| + 1` for `i ∈ Θ(o)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

lemma partner_eq (k : ℤ) : partner X k = mate X (k + 1) - 1 := rfl

theorem link_cases (hA : AllM X) {o i' k : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i')
    (hk : k ∈ bub X i') (hl : partner X k ∈ orbit X (mOf X o)) :
    k = i' - 1 ∨ ∃ p, IsMatch X p (k + 1) ∧ mOf X o < p ∧ p < mOf X i' := by
  have hdisj := bub_disj_L hA ho hi
  have hk1 := hk.1
  have hk2 := hk.2
  have hlt := hi.1.lt
  rcases eq_or_lt_of_le hk2 with e | e
  · exact Or.inl e
  · right
    by_cases hb : ∃ b, X (k + 1) = .burger b
    · exfalso
      obtain ⟨b, hb⟩ := hb
      obtain ⟨l, hl', hl2⟩ := burger_inside hi.1.match hi.1.1 hb (by omega) (by omega)
      have := hl'.1
      rw [partner_eq, (mate_of_match hl').1] at hl
      exact Set.disjoint_left.1 hdisj ⟨by omega, by omega⟩ hl
    · push Not at hb
      obtain ⟨p, hp⟩ := order_matched hA hb
      have hpk := hp.1
      rw [partner_eq, (mate_of_match hp).2] at hl
      refine ⟨p, hp, ?_, ?_⟩
      · by_contra h
        push Not at h
        rcases eq_or_lt_of_le h with e' | e'
        · rw [e'] at hp
          have := Sheffield.isMatch_unique X hp ho.match
          have := hi.2.2.1
          omega
        · exact notin_L hA ho (Or.inl (by omega)) hl
      · by_contra h
        push Not at h
        rcases eq_or_lt_of_le h with e' | e'
        · rw [← e'] at hp
          have := Sheffield.isMatch_unique X hp hi.1.match
          omega
        · exact Set.disjoint_left.1 hdisj ⟨by omega, by omega⟩ hl

lemma quadB_last {i : ℤ} (hi : IsFT X i) : quadB X (i - 1) = mOf X i := by
  have : ¬ ∃ b, X i = .burger b := by
    rw [hi.1]; rintro ⟨b, hb⟩; simp at hb
  simp only [quadB, sub_add_cancel, if_neg this, isFT_mate hi]

lemma quadB_order {p q : ℤ} (hp : IsMatch X p q) : quadB X (q - 1) = p := by
  have : ¬ ∃ b, X q = .burger b := by
    rintro ⟨b, hb⟩; exact not_burger_of_isMatch hp b hb
  simp only [quadB, sub_add_cancel, if_neg this, (mate_of_match hp).2]

lemma inS_fict {i : ℤ} (hi : IsFT X i) : InS X (mOf X i) ↔ btype X (mOf X i) = .C := by
  have hf : X (mate X (mOf X i)) = .flex := by rw [(mate_of_match hi.match).1]; exact hi.1
  simp only [InS, hf, ne_eq, not_true_eq_false, and_false, and_true, false_or]

lemma inS_order {p q : ℤ} (hp : IsMatch X p q) (hq : X q ≠ .flex) :
    InS X p ↔ btype X p = .H := by
  have hf : X (mate X p) ≠ .flex := by rw [(mate_of_match hp).1]; exact hq
  simp only [InS, hf, ne_eq, not_false_eq_true, and_true, and_false, or_false]

lemma swap_eq_H {b : Burger} : b.swap = .H ↔ b = .C := by cases b <;> simp [Burger.swap]

/-- The type of a boundary diagonal of a maximal bubble. -/
lemma link_type (hA : AllM X) {o i' k : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i')
    (hk : k ∈ bub X i') (hl : partner X k ∈ orbit X (mOf X o)) :
    InS X (quadB X k) ↔ fdir X i' = .C := by
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.1.match
  have hfd : fdir X i' = b := btype_eq hb
  rcases link_cases hA ho hi hk hl with e | ⟨p, hp, hp1, hp2⟩
  · rw [e, quadB_last hi.1, inS_fict hi.1, hfd, btype_eq hb]
  · have hki : k + 1 ≠ i' := by
      intro e; rw [e] at hp
      have := Sheffield.Proved.AM.isMatch_inj X hp hi.1.match; omega
    have hq := outer_type hi.1 hb (by have := hk.1; omega) (by have := hk.2; omega) hp hp2
    have hXp := burger_of_order hp hq
    have e := quadB_order hp
    rw [add_sub_cancel_right] at e
    rw [e, inS_order hp (by rw [hq]; simp), btype_eq hXp, hfd, swap_eq_H]

theorem isPrimalComp_iff (hA : AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ thetaO X o) :
    IsPrimalComp X (orbit X (mOf X o)) (bub X i) ↔ fdir X i = .C := by
  obtain ⟨hmax, -⟩ := mem_thetaO.1 hi
  constructor
  · intro h
    have hk : i - 1 ∈ bub X i := ⟨by have := hmax.1.lt; omega, le_rfl⟩
    have hl : partner X (i - 1) ∈ orbit X (mOf X o) := by
      rw [partner_last hmax.1, orbit_eq_top hA ho]; exact topD_before ho hmax
    exact (link_type hA ho hmax hk hl).1 (h _ hk hl)
  · intro h k hk hl
    exact (link_type hA ho hmax hk hl).2 h

theorem surrPrimal_iff (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    SurrPrimal X (orbit X (mOf X o)) ↔ fdir X o = .H := by
  set m := mOf X o
  have hmo := ho.lt
  obtain ⟨B, hB⟩ := burger_of_isMatch ho.match
  have hfd : fdir X o = B := btype_eq hB
  constructor
  · rintro ⟨k, hk, hinf, hl, hnS⟩
    rcases compl_cases hA ho hk with hO | ⟨i', hmax, hkB⟩
    · rcases hO with hO | hO
      · rcases eq_or_lt_of_le (show k + 1 ≤ m by omega) with e | e
        · have hq : quadB X k = m := by simp only [quadB, e]; exact if_pos ⟨B, hB⟩
          rw [hq, inS_fict ho, btype_eq hB] at hnS
          rw [hfd]; cases B <;> simp_all
        · by_cases hb : ∃ b, X (k + 1) = .burger b
          · obtain ⟨b, hb⟩ := hb
            obtain ⟨l, hlm⟩ := hA (k + 1)
            have hm := matched_burger hb hlm
            have hlL : TopD X o (l - 1) := by
              have h' := hl
              rw [partner_eq, (mate_of_match hm).1, orbit_eq_top hA ho] at h'; exact h'
            have hl1 := hlL.1; have hl2 := hlL.2.1
            have hlne : l ≠ o := by
              intro e'; rw [e'] at hm
              have := Sheffield.Proved.AM.isMatch_inj X hm ho.match; omega
            have hq := outer_type ho hB (by omega) (by omega) hm (by omega)
            have hXk := burger_of_order hm hq
            have hqB : quadB X k = k + 1 := by simp only [quadB]; exact if_pos ⟨b, hb⟩
            rw [hqB, inS_order hm (by rw [hq]; simp), btype_eq hXk, swap_eq_H] at hnS
            rw [hfd]; cases B <;> simp_all
          · push Not at hb
            obtain ⟨p, hp⟩ := order_matched hA hb
            have hlL : TopD X o (p - 1) := by
              have h' := hl
              rw [partner_eq, (mate_of_match hp).2, orbit_eq_top hA ho] at h'; exact h'
            have := hlL.1; have := hp.1; omega
      · exfalso
        by_cases hb : ∃ b, X (k + 1) = .burger b
        · obtain ⟨b, hb⟩ := hb
          obtain ⟨l, hlm⟩ := hA (k + 1)
          have hm := matched_burger hb hlm
          have hlL : TopD X o (l - 1) := by
            have h' := hl
            rw [partner_eq, (mate_of_match hm).1, orbit_eq_top hA ho] at h'; exact h'
          have := hlL.2.1; have := hm.1; omega
        · push Not at hb
          obtain ⟨p, hp⟩ := order_matched hA hb
          have hlL : TopD X o (p - 1) := by
            have h' := hl
            rw [partner_eq, (mate_of_match hp).2, orbit_eq_top hA ho] at h'; exact h'
          have hp1 := hlL.1; have hp2 := hlL.2.1
          obtain ⟨bp, hbp⟩ := burger_of_isMatch hp
          have hpo : p ≠ o := by intro e; rw [e, ho.1] at hbp; simp at hbp
          obtain ⟨l, hl', hl2⟩ := burger_inside ho.match ho.1 hbp (by omega) (by omega)
          have := Sheffield.isMatch_unique X hl' hp; omega
    · by_cases hL : LowOuter X o i'
      · have hInI := (lowOuter_iff hA ho hmax).1 hL
        have := (link_type hA ho hmax hkB hl).not.1 hnS
        rw [← hInI.1]
        cases h : fdir X i' <;> simp_all
      · exact absurd (by rw [comp_bubble hA ho hmax hL hkB]; exact Set.finite_Icc _ _) hinf
  · intro h
    refine ⟨m - 1, notin_L hA ho (Or.inl (by omega)),
      comp_outside_infinite hA ho (Relation.EqvGen.refl _), ?_, ?_⟩
    · rw [partner_eq, sub_add_cancel, (mate_of_match ho.match).1, orbit_eq_top hA ho]
      exact topD_last ho
    · have hq : quadB X (m - 1) = m := by
        simp only [quadB, sub_add_cancel]; exact if_pos ⟨B, hB⟩
      rw [hq, inS_fict ho, btype_eq hB]
      rw [hfd] at h; rw [h]; simp

lemma burger_iff_C {a b : Burger} : (a = .C ↔ b = .C) ↔ a = b := by
  cases a <;> cases b <;> simp

theorem Mins_eq (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    Mins X (orbit X (mOf X o)) = ↑(Lfin X o ∪
      ((thetaO X o).filter (fun i => fdir X i ≠ fdir X o)).biUnion (bubF X)) := by
  have hS := surrPrimal_iff hA ho
  ext k
  simp only [Mins, Minf_eq hA ho, mem_diff, mem_setOf_eq, Finset.coe_union, Finset.coe_biUnion,
    Finset.mem_coe, mem_union, mem_iUnion, exists_prop, Finset.mem_filter]
  constructor
  · rintro ⟨h | ⟨i, hi, hk⟩, hno⟩
    · exact Or.inl h
    · right
      refine ⟨i, ⟨hi, fun e => hno ?_⟩, hk⟩
      obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
      have hkB : k ∈ bub X i := by rw [← bubF_coe]; exact hk
      have hNL : ¬ LowOuter X o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
      have hnot := Set.disjoint_left.1 (bub_disj_L hA ho hmax) hkB
      refine ⟨hnot, by rw [comp_bubble hA ho hmax hNL hkB]; exact Set.finite_Icc _ _, ?_⟩
      rw [comp_bubble hA ho hmax hNL hkB, isPrimalComp_iff hA ho hi, hS, e]
      cases h : fdir X o <;> simp
  · rintro (h | ⟨i, ⟨hi, hne⟩, hk⟩)
    · refine ⟨Or.inl h, fun hc => hc.1 ?_⟩
      rw [L_eq hA ho]; exact h
    · refine ⟨Or.inr ⟨i, hi, hk⟩, ?_⟩
      rintro ⟨-, -, hiff⟩
      obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
      have hkB : k ∈ bub X i := by rw [← bubF_coe]; exact hk
      have hNL : ¬ LowOuter X o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
      rw [comp_bubble hA ho hmax hNL hkB, isPrimalComp_iff hA ho hi, hS] at hiff
      apply hne
      cases h1 : fdir X i <;> cases h2 : fdir X o <;> simp_all

theorem card_Mins (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    ((Mins X (orbit X (mOf X o))).ncard : ℤ) =
      ((Minf X (orbit X (mOf X o))).ncard : ℤ) -
        ∑ i ∈ (thetaO X o).filter (fun i => fdir X i = fdir X o), (i - mOf X i) := by
  have hsub1 : (thetaO X o).filter (fun i => fdir X i ≠ fdir X o) ⊆ maxSetO X o :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsub2 : thetaO X o ⊆ maxSetO X o := Finset.filter_subset _ _
  rw [Mins_eq hA ho, Minf_eq hA ho, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint (L_disj_bubs hA ho _ hsub1),
    Finset.card_union_of_disjoint (L_disj_bubs hA ho _ hsub2),
    Finset.card_biUnion (bub_pairwise _ hsub1), Finset.card_biUnion (bub_pairwise _ hsub2)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (thetaO X o)
    (fun i => fdir X i = fdir X o) (fun i => ((bubF X i).card : ℤ))
  have hc : ∀ s ⊆ thetaO X o, ∑ i ∈ s, ((bubF X i).card : ℤ) = ∑ i ∈ s, (i - mOf X i) :=
    fun s hs => Finset.sum_congr rfl fun i hi => card_bubF (mem_thetaO.1 (hs hi)).1.1
  push_cast
  rw [← hc _ (Finset.filter_subset _ _)]
  linarith

end FK
end GMS
