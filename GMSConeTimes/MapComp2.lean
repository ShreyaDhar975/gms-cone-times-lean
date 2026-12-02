import GMSConeTimes.MapComp1

/-!
# §2 Layer B: the complementary components of `L(o)`

For an `F`-time `o` and `ℓ = L(o)`:
* `comp_bubble`: the bubble of a maximal `i'` without low outer orders is a whole component.
* `comp_finite_iff`: the bounded complementary components of `ℓ` are exactly these bubbles.
  The outside, together with the bubbles that have low outer orders, forms one infinite
  component.
* `lowOuter_iff`: `i'` has a low outer order iff `InI` holds, i.e. `φ_*(i') < φ(o)`. Here
  `φ_*(i')` is the match of the rightmost outer order, and the matches of the outer orders
  decrease from left to right. This is Lemma `prop-extra-bubbles-discrete`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

/-- The bubble `[φ(i), i − 1]`. -/
def bub (X : Seq) (i : ℤ) : Set ℤ := Icc (mOf X i) (i - 1)

lemma top_notin_bub {o i' k : ℤ} (hi : IsMaxD X (mOf X o) o i') (hk : TopD X o k) :
    k ∉ bub X i' :=
  fun h => hk.2.2 ⟨i', hi.1, hi.2.1, h.1, by have := h.2; omega⟩

lemma bub_disj_L (hA : AllM X) {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i') :
    Disjoint (bub X i') (orbit X (mOf X o)) := by
  rw [orbit_eq_top hA ho]
  exact Set.disjoint_left.2 fun k hk ht => top_notin_bub hi ht hk

/-- **A bubble without low outer orders is a whole complementary component.** -/
theorem comp_bubble (hA : AllM X) {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i')
    (hNL : ¬ LowOuter X o i') {k : ℤ} (hk : k ∈ bub X i') :
    comp X (orbit X (mOf X o)) k = bub X i' := by
  set ℓ := orbit X (mOf X o)
  have hdisj := bub_disj_L hA ho hi
  have hcl : ∀ a b, cAdj X ℓ a b → (a ∈ bub X i' ↔ b ∈ bub X i') := by
    rintro a b ⟨ha, hb, hab⟩
    constructor
    · intro haB
      rcases hab with rfl | rfl
      · exact next_mem hA hi.1 haB
      · rcases partner_mem hA ho hi hNL haB with h | h
        · exact h
        · exact absurd (by have e : ℓ = {k | TopD X o k} := orbit_eq_top hA ho; rw [e]; exact h) hb
    · intro hbB
      rcases hab with rfl | rfl
      · have := prev_mem hA hi.1 hbB; rwa [loopPrev_loopNext hA] at this
      · rcases partner_mem hA ho hi hNL hbB with h | h
        · rwa [partner_partner hA] at h
        · rw [partner_partner hA] at h
          exact absurd (by have e : ℓ = {k | TopD X o k} := orbit_eq_top hA ho; rw [e]; exact h) ha
  have hinv : ∀ a b, Relation.EqvGen (cAdj X ℓ) a b → (a ∈ bub X i' ↔ b ∈ bub X i') := by
    intro a b h
    induction h with
    | rel a b h => exact hcl a b h
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  ext x
  constructor
  · intro hx; exact (hinv k x hx).1 hk
  · intro hx
    have h1 := bubble_connected hA _ i' hi.1 rfl ℓ hdisj k hk
    have h2 := bubble_connected hA _ i' hi.1 rfl ℓ hdisj x hx
    exact eT (eS h1) h2

/-- A bubble with a low outer order is attached to the outside. -/
theorem comp_bubble_low (hA : AllM X) {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i')
    (hL : LowOuter X o i') {k : ℤ} (hk : k ∈ bub X i') :
    Relation.EqvGen (cAdj X (orbit X (mOf X o))) (mOf X o - 1) k := by
  set ℓ := orbit X (mOf X o)
  obtain ⟨q, hq1, hq2, hqb, hqm⟩ := hL
  have hdisj := bub_disj_L hA ho hi
  have hq1B : q - 1 ∈ bub X i' := ⟨by omega, by omega⟩
  have hpart : partner X (q - 1) = mate X q - 1 := by simp only [partner, sub_add_cancel]
  have hout : mate X q - 1 ∉ ℓ := notin_L hA ho (Or.inl (by omega))
  have hlink : cAdj X ℓ (q - 1) (mate X q - 1) :=
    ⟨Set.disjoint_left.1 hdisj hq1B, hout, Or.inr hpart.symm⟩
  have h1 := outside_connected hA ho (k := mate X q - 1) (Or.inl (by omega))
  have h2 := bubble_connected hA _ i' hi.1 rfl ℓ hdisj (q - 1) hq1B
  have h3 := bubble_connected hA _ i' hi.1 rfl ℓ hdisj k hk
  exact eT h1 (eT (eS (eR hlink)) (eT (eS h2) h3))

/-- Off the loop, an index is outside or in a maximal bubble. -/
theorem compl_cases (hA : AllM X) {o k : ℤ} (ho : IsFT X o) (hk : k ∉ orbit X (mOf X o)) :
    (k < mOf X o ∨ o ≤ k) ∨ ∃ i', IsMaxD X (mOf X o) o i' ∧ k ∈ bub X i' := by
  by_cases h : k < mOf X o ∨ o ≤ k
  · exact Or.inl h
  · right
    push Not at h
    rw [orbit_eq_top hA ho] at hk
    have hex : ∃ i', IsFT X i' ∧ mOf X o < mOf X i' ∧ mOf X i' ≤ k ∧ k < i' := by
      by_contra hno
      exact hk ⟨h.1, by omega, hno⟩
    obtain ⟨i', hmax, h1, h2⟩ := exists_maxsub ho (by omega) hex
    exact ⟨i', hmax, h1, by omega⟩

/-- The component of the outside is infinite. -/
lemma comp_outside_infinite (hA : AllM X) {o : ℤ} (ho : IsFT X o) {k : ℤ}
    (hk : Relation.EqvGen (cAdj X (orbit X (mOf X o))) (mOf X o - 1) k) :
    (comp X (orbit X (mOf X o)) k).Infinite := by
  have hsub : Iio (mOf X o) ⊆ comp X (orbit X (mOf X o)) k := fun x hx =>
    eT (eS hk) (outside_connected hA ho (Or.inl hx))
  exact (Set.Iio_infinite _).mono hsub

/-- **The bounded complementary components of `L(o)`.** -/
theorem comp_finite_iff (hA : AllM X) {o k : ℤ} (ho : IsFT X o) (hk : k ∉ orbit X (mOf X o)) :
    (comp X (orbit X (mOf X o)) k).Finite ↔
      ∃ i', IsMaxD X (mOf X o) o i' ∧ ¬ LowOuter X o i' ∧ k ∈ bub X i' := by
  constructor
  · intro hfin
    rcases compl_cases hA ho hk with hO | ⟨i', hmax, hkB⟩
    · exact absurd hfin (comp_outside_infinite hA ho (outside_connected hA ho hO))
    · by_cases hL : LowOuter X o i'
      · exact absurd hfin (comp_outside_infinite hA ho (comp_bubble_low hA ho hmax hL hkB))
      · exact ⟨i', hmax, hL, hkB⟩
  · rintro ⟨i', hmax, hL, hkB⟩
    rw [comp_bubble hA ho hmax hL hkB]
    exact Set.finite_Icc _ _

/-! ### Low outer orders and `φ_*` -/

/-- An outer order of a bubble is an order of the type opposite to the bubble's burger. -/
lemma outer_type {i q : ℤ} (hi : IsFT X i) {b : Burger} (hb : X (mOf X i) = .burger b)
    (hq1 : mOf X i < q) (hq2 : q < i) {p : ℤ} (hp : IsMatch X p q) (hpm : p < mOf X i) :
    X q = .order b.swap := by
  obtain ⟨hw1, -, hw3⟩ := window_match_struct hi.match hi.1 hb
  have hmem : X q ∈ (window X (mOf X i) (i - 1)).toWord := by
    refine mem_window.2 ⟨q, hq1.le, by omega, rfl, ?_⟩
    rintro ⟨l, hl1, hl2, hl⟩
    have := matched_order (not_burger_of_isMatch hp) hl
    have := Sheffield.Proved.AM.isMatch_inj X this hp
    omega
  simp only [Reduced.toWord, List.mem_append, List.mem_map, hw1] at hmem
  rcases hmem with ⟨d, hd, e⟩ | ⟨y, hy, e⟩
  · rw [← e, Sheffield.Proved.ord_ok d b (hw3 d hd)]
  · simp at hy; subst hy; exact absurd e.symm (not_burger_of_isMatch hp _)

/-- The burger of a `c`-order is a `c`-burger. -/
lemma burger_of_order {p q : ℤ} {c : Burger} (h : IsMatch X p q) (hq : X q = .order c) :
    X p = .burger c := by
  rcases (Sheffield.isMatch_iff_cases X p q).1 h with ⟨-, h | h | h | h⟩
  · rw [h.2.1] at hq; cases hq; exact h.1
  · rw [h.2.1] at hq; cases hq; exact h.1
  · rw [h.2.1] at hq; simp at hq
  · rw [h.2.1] at hq; simp at hq

/-- **Matches of outer orders decrease**: if `q < q'` are `c`-orders matched to `p, p'` before
`q`, then `p' < p`. -/
lemma outer_decreasing {p q p' q' : ℤ} {c : Burger} (h : IsMatch X p q) (h' : IsMatch X p' q')
    (hq : X q = .order c) (hq' : X q' = .order c) (hqq : q < q') (hp'q : p' < q) :
    p' < p := by
  rcases lt_trichotomy p' p with h1 | h1 | h1
  · exact h1
  · subst h1; have := Sheffield.isMatch_unique X h h'; omega
  · exfalso
    have hcases := (Sheffield.isMatch_iff_cases X p q).1 h
    have hXp' := burger_of_order h' hq'
    -- `p'` is unmatched in `X(p+1, q−1)`
    have hmem : X p' ∈ (window X (p + 1) (q - 1)).toWord := by
      refine mem_window.2 ⟨p', by omega, by omega, rfl, ?_⟩
      rintro ⟨l, hl1, hl2, hl⟩
      have := matched_burger hXp' hl
      have := Sheffield.isMatch_unique X this h'
      omega
    rw [hXp'] at hmem
    rcases hcases with ⟨-, h2 | h2 | h2 | h2⟩
    · rw [h2.2.1] at hq; cases hq
      rcases h2.2.2 _ hmem with e | e <;> simp at e
    · rw [h2.2.1] at hq; cases hq
      rcases h2.2.2 _ hmem with e | e <;> simp at e
    · rw [h2.2.1] at hq; simp at hq
    · rw [h2.2.1] at hq; simp at hq

/-- **Low outer orders are detected by `φ_*`** (Lemma `prop-extra-bubbles-discrete`). -/
theorem lowOuter_iff (hA : AllM X) {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i') :
    LowOuter X o i' ↔ InI X o i' := by
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.1.match
  have hmi := hi.2.1
  constructor
  · rintro ⟨q, hq1, hq2, hqb, hqm⟩
    obtain ⟨p, hp⟩ := order_matched hA hqb
    have hpq : mate X q = p := (mate_of_match hp).2
    rw [hpq] at hqm
    have hqout : q ∈ outerOrders X i' := ⟨hq1, hq2, ⟨p, hp⟩, by rw [mOf_eq hp]; omega⟩
    have hne : (outerOrders X i').Nonempty := ⟨q, hqout⟩
    obtain ⟨hk, hXk, hps⟩ := phiStar_spec hi.1 hb hne
    set k := sSup (outerOrders X i')
    have hlt : phiStar X i' < mOf X o := by
      rw [hps]
      have hqk : q ≤ k := le_csSup (outerOrders_bdd X i') hqout
      rcases eq_or_lt_of_le hqk with e | e
      · rw [← e, mOf_eq hp]; exact hqm
      · obtain ⟨hk1, hk2, ⟨p', hp'⟩, hk3⟩ := hk
        rw [mOf_eq hp'] at hk3 ⊢
        have hXq := outer_type hi.1 hb hq1 hq2 hp (by omega)
        have := outer_decreasing hp hp' hXq hXk e (by omega)
        omega
    exact ⟨iset_dir ho hi hlt, hlt⟩
  · rintro ⟨-, hlt⟩
    have hne : (outerOrders X i').Nonempty := by
      by_contra h
      simp only [phiStar, dif_neg h] at hlt
      omega
    obtain ⟨hk, -, hps⟩ := phiStar_spec hi.1 hb hne
    obtain ⟨hk1, hk2, ⟨p', hp'⟩, hk3⟩ := hk
    refine ⟨sSup (outerOrders X i'), hk1, hk2, not_burger_of_isMatch hp', ?_⟩
    rw [(mate_of_match hp').2]
    rw [hps, mOf_eq hp'] at hlt
    exact hlt

end FK
end GMS
