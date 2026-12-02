import GMSConeTimes.MapArea2

/-!
# §2 Layer B: boundary lengths (Lemma `prop-cone-loops-discrete`, `Len(C) = |X(φ(i), i)| + 1`)

* `orders_len_eq_outer`: `|X(φ(i), i)|` is the number of outer orders of `i` (P3).
* **`bdryLen_eq`**: the boundary length of the bubble of `i ∈ Θ(o)`, as a complementary component
  of `L(o)`, is `|X(φ(i), i)| + 1`. The boundary diagonals are:
  - the `F`-diagonal of `(φ(i), i)`;
  - one diagonal per outer order, whose burger is a top-level triangle of `L(o)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

lemma isBurger_iff {s : Sym} : s.isBurger = true ↔ ∃ c, s = .burger c := by
  cases s <;> simp [Sym.isBurger]

lemma burgers_window_flex {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex) {b : Burger}
    (hb : X m = .burger b) : (window X m i).burgers = [] := by
  have hw := (window_match_struct h hF hb).1
  have hmi := h.1
  rw [show i = i - 1 + 1 by ring, window_succ_gen X (by omega), show i - 1 + 1 = i by ring, hF]
  simp only [Reduced.step, Reduced.fill]
  rw [hw]
  simp [extractLast, Demand.fills]

theorem orders_len_eq_outer (hA : AllM X) {i : ℤ} (hi : IsFT X i) :
    (window X (mOf X i) i).orders.length = (outerOrders X i).ncard := by
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
  have hB := burgers_window_flex hi.match hi.1 hb
  have htw := Sheffield.window_toWord_eq_unmatched X (mOf X i) i
  have hlen := congrArg List.length htw
  simp only [Reduced.toWord, List.length_append, List.length_map, hB, List.length_nil,
    add_zero] at hlen
  have hBf : ((segIdx (mOf X i) i).filter fun k => (X k).isBurger &&
      decide (¬ ∃ l, mOf X i ≤ l ∧ l ≤ i ∧ Matched X k l)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    rw [LP.mem_segIdx] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_not]
    intro hkb
    obtain ⟨c, hc⟩ := isBurger_iff.1 hkb
    rcases eq_or_lt_of_le hk.1 with e | e
    · exact ⟨i, by have := hi.lt; omega, le_rfl, Or.inl (by rw [← e]; exact hi.match)⟩
    · have hki : k ≠ i := by intro e'; rw [e', hi.1] at hc; simp at hc
      obtain ⟨l, hl, hl2⟩ := burger_inside hi.match hi.1 hc e (by omega)
      exact ⟨l, by have := hl.1; omega, by omega, Or.inl hl⟩
  rw [hBf, List.length_nil, add_zero, filter_len] at hlen
  rw [hlen, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.coe_filter, Finset.mem_Icc, mem_setOf_eq, outerOrders, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnb, hun⟩
    have hnb' : ∀ c, X k ≠ .burger c := fun c e => by rw [e] at hnb; simp [Sym.isBurger] at hnb
    obtain ⟨p, hp⟩ := order_matched hA hnb'
    have hpk := hp.1
    have hp_out : p < mOf X i := by
      by_contra h; push Not at h
      exact hun ⟨p, h, by omega, Or.inr hp⟩
    have hk1 : mOf X i < k := lt_of_le_of_ne h1 (fun e => by rw [← e] at hnb'; exact hnb' b hb)
    have hk2 : k < i := lt_of_le_of_ne h2 (fun e => by
      rw [e] at hun; exact hun ⟨mOf X i, le_rfl, hi.lt.le, Or.inr hi.match⟩)
    exact ⟨hk1, hk2, ⟨p, hp⟩, by rw [mOf_eq hp]; exact hp_out⟩
  · rintro ⟨hk1, hk2, ⟨p, hp⟩, hkp⟩
    refine ⟨⟨hk1.le, hk2.le⟩, ?_, ?_⟩
    · cases h : (X k).isBurger
      · rfl
      · obtain ⟨c, hc⟩ := isBurger_iff.1 h
        exact absurd hc (not_burger_of_isMatch hp c)
    · rintro ⟨l, hl1, hl2, hl⟩
      have := matched_order (not_burger_of_isMatch hp) hl
      have := Sheffield.Proved.AM.isMatch_inj X this hp
      rw [mOf_eq hp] at hkp; omega

/-- **The boundary length of a bounded complementary component.** -/
theorem bdryLen_eq (hA : AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ thetaO X o) :
    bdryLen X (orbit X (mOf X o)) (bub X i) = lenD X i := by
  obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
  have hNL : ¬ LowOuter X o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
  have hlt := hmax.1.lt
  have hset : {k ∈ bub X i | partner X k ∈ orbit X (mOf X o)} =
      insert (i - 1) ((fun q => q - 1) '' outerOrders X i) := by
    ext k
    simp only [mem_setOf_eq, mem_insert_iff, mem_image]
    constructor
    · rintro ⟨hk, hl⟩
      rcases link_cases hA ho hmax hk hl with e | ⟨p, hp, hp1, hp2⟩
      · exact Or.inl e
      · right
        have hki : k + 1 ≠ i := by
          intro e; rw [e] at hp
          have := Sheffield.Proved.AM.isMatch_inj X hp hmax.1.match; omega
        refine ⟨k + 1, ⟨by have := hk.1; omega, by have := hk.2; omega, ⟨p, hp⟩,
          by rw [mOf_eq hp]; exact hp2⟩, by ring⟩
    · rintro (rfl | ⟨q, ⟨hq1, hq2, ⟨p, hp⟩, hqp⟩, rfl⟩)
      · refine ⟨⟨by omega, le_rfl⟩, ?_⟩
        rw [partner_last hmax.1, orbit_eq_top hA ho]; exact topD_before ho hmax
      · have hkB : q - 1 ∈ bub X i := ⟨by omega, by omega⟩
        refine ⟨hkB, ?_⟩
        rcases partner_mem hA ho hmax hNL hkB with h | h
        · exfalso
          rw [partner_eq, sub_add_cancel, (mate_of_match hp).2] at h
          rw [mOf_eq hp] at hqp
          have := h.1; omega
        · rw [orbit_eq_top hA ho]; exact h
  have hfin : (outerOrders X i).Finite :=
    (Set.finite_Icc (mOf X i) i).subset fun q hq => ⟨hq.1.le, hq.2.1.le⟩
  have hnot : i - 1 ∉ (fun q => q - 1) '' outerOrders X i := by
    rintro ⟨q, hq, e⟩; have := hq.2.1; simp only at e; omega
  unfold bdryLen
  rw [hset, Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ sub_left_injective]
  simp only [lenD]; rw [orders_len_eq_outer hA hmax.1]

end FK
end GMS
