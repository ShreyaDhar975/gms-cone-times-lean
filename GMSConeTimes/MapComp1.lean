import GMSConeTimes.MapLoop

/-!
# §2 Layer B: the complement of a loop `L(o)` (structure)

Fix an `F`-time `o`, `m = φ(o)`, and the loop `ℓ = L(o)`. For a maximal `F`-time `i'` in `(m, o)`,
its bubble is `B(i') = [φ(i'), i' − 1]`.
* `exists_maxsub`: a non-top index of `[m, o − 1]` lies in a maximal bubble.
* `bubble_connected`: a bubble is connected in the complement of any set disjoint from it, by
  strong induction on its size.
* `outside_connected`: the outside `O = {k < m} ∪ {k ≥ o}` is connected in the complement of `ℓ`.
* `bubble_closed`: if no outer order of `i'` is matched below `m`, the bubble `B(i')` is closed in
  the complement of `ℓ`.
* `bubble_attached`: otherwise, it is attached to the outside.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

/-! ### Basic facts -/

lemma isFT_of_flex (hA : AllM X) {o : ℤ} (hF : X o = .flex) : IsFT X o :=
  ⟨hF, order_matched hA (fun b e => by rw [hF] at e; simp at e)⟩

/-- A burger strictly inside an `F`-excursion is matched inside it. -/
lemma burger_inside {m i q : ℤ} (h : IsMatch X m i) (hF : X i = .flex) {b : Burger}
    (hq : X q = .burger b) (hq1 : m < q) (hq2 : q < i) :
    ∃ l, IsMatch X q l ∧ l ≤ i - 1 := by
  have hw := noBurger_of_match h hF
  by_contra hno
  push Not at hno
  have hmem : Sym.burger b ∈ (window X (m + 1) (i - 1)).toWord := by
    refine mem_window.2 ⟨q, by omega, by omega, hq, ?_⟩
    rintro ⟨l, hl1, hl2, hl⟩
    have := matched_burger hq hl
    have := hno l this
    omega
  simp [Reduced.toWord, hw] at hmem
  obtain ⟨d, -, e⟩ := hmem
  cases d <;> simp [Demand.toSym] at e

/-- Laminarity, packaged for `IsFT`. -/
lemma ft_laminar {i i' : ℤ} (h : IsFT X i) (h' : IsFT X i') :
    (i < mOf X i' ∨ i' < mOf X i) ∨ (mOf X i ≤ mOf X i' ∧ i' ≤ i) ∨
      (mOf X i' ≤ mOf X i ∧ i ≤ i') :=
  excursion_laminar h.match h.1 h'.match h'.1

lemma ft_eq_of_mOf {i i' : ℤ} (h : IsFT X i) (h' : IsFT X i') (e : mOf X i = mOf X i') :
    i = i' := by
  have h1 := h.match
  rw [e] at h1
  exact Sheffield.isMatch_unique X h1 h'.match

lemma mOf_eq_of_ft {i i' : ℤ} (h : IsFT X i) (h' : IsFT X i') (e : i = i') :
    mOf X i = mOf X i' := by rw [e]

/-! ### Maximal bubbles -/

/-- A non-top index lies in a maximal bubble of `(m, o)`. -/
theorem exists_maxsub {o k : ℤ} (ho : IsFT X o) (hko : k ≤ o - 1)
    (hk : ∃ i', IsFT X i' ∧ mOf X o < mOf X i' ∧ mOf X i' ≤ k ∧ k < i') :
    ∃ i', IsMaxD X (mOf X o) o i' ∧ mOf X i' ≤ k ∧ k < i' := by
  classical
  set Pm : ℤ → Prop := fun a => ∃ i', IsFT X i' ∧ mOf X o < mOf X i' ∧ mOf X i' ≤ k ∧ k < i' ∧
    mOf X i' = a
  obtain ⟨a, ⟨i', hi', h1, h2, h3, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := Pm)
    ⟨mOf X o, fun z ⟨i', _, h1, _, _, hz⟩ => by rw [← hz]; exact h1.le⟩
    (by obtain ⟨i', h⟩ := hk; exact ⟨_, i', h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩)
  have hio : i' < o := inner_lt ho hi' h1 (by omega)
  refine ⟨i', ⟨hi', h1, hio, ?_⟩, h2, h3⟩
  rintro ⟨i3, hi3, h31, h32, h33, h34⟩
  have := hmin _ ⟨i3, hi3, h31, by omega, by omega, rfl⟩
  omega

/-- The index just before a maximal bubble is top-level. -/
lemma topD_before {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i') :
    TopD X o (mOf X i' - 1) := by
  refine ⟨by have := hi.2.1; omega, by have := hi.2.2.1; have := hi.1.lt; omega, ?_⟩
  rintro ⟨i3, hi3, h31, h32, h33⟩
  have hb : ∃ b, X (mOf X i') = .burger b := burger_of_isMatch hi.1.match
  rcases ft_laminar hi.1 hi3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := hi.1.lt; omega
  · omega
  · omega
  · rcases eq_or_lt_of_le h' with e | e
    · subst e; omega
    · have hi3o : i3 < o := inner_lt ho hi3 h31 (by have := hi.2.2.1; have := hi.1.lt; omega)
      rcases eq_or_lt_of_le h with e' | e'
      · have := ft_eq_of_mOf hi3 hi.1 e'; omega
      · exact hi.2.2.2 ⟨i3, hi3, h31, hi3o, e', e⟩

/-- The `F`-index of a maximal bubble is top-level. -/
lemma topD_after {o i' : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i') : TopD X o i' := by
  refine ⟨by have := hi.2.1; have := hi.1.lt; omega, by have := hi.2.2.1; omega, ?_⟩
  rintro ⟨i3, hi3, h31, h32, h33⟩
  rcases ft_laminar hi.1 hi3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
  · omega
  · have := hi.1.lt; omega
  · omega
  · rcases eq_or_lt_of_le h with e' | e'
    · have := ft_eq_of_mOf hi3 hi.1 e'; omega
    · have hi3o : i3 < o := inner_lt ho hi3 h31 (by have := hi.2.2.1; omega)
      exact hi.2.2.2 ⟨i3, hi3, h31, hi3o, e', by omega⟩

/-! ### Connectivity -/

lemma eT {r : ℤ → ℤ → Prop} {a b c : ℤ} (h1 : Relation.EqvGen r a b)
    (h2 : Relation.EqvGen r b c) : Relation.EqvGen r a c := Relation.EqvGen.trans _ _ _ h1 h2

lemma eS {r : ℤ → ℤ → Prop} {a b : ℤ} (h : Relation.EqvGen r a b) : Relation.EqvGen r b a :=
  Relation.EqvGen.symm _ _ h

lemma eR {r : ℤ → ℤ → Prop} {a b : ℤ} (h : r a b) : Relation.EqvGen r a b :=
  Relation.EqvGen.rel _ _ h

lemma partner_last {i : ℤ} (hi : IsFT X i) : partner X (i - 1) = mOf X i - 1 := by
  simp only [partner, sub_add_cancel, isFT_mate hi]

lemma eqv_iterate {ℓ : Set ℤ} {a : ℤ} (n : ℕ)
    (h : ∀ j ≤ n, (loopNext X)^[j] a ∉ ℓ) : Relation.EqvGen (cAdj X ℓ) a ((loopNext X)^[n] a) := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    refine Relation.EqvGen.trans _ _ _ (ih fun j hj => h j (by omega)) (Relation.EqvGen.rel _ _ ?_)
    refine ⟨h n (by omega), h (n + 1) le_rfl, Or.inl ?_⟩
    rw [Function.iterate_succ_apply']

/-- The orbit of `φ(i)` stays in `[φ(i), i − 1]`. -/
lemma iterate_mem (hA : AllM X) {i : ℤ} (hi : IsFT X i) (j : ℕ) :
    (loopNext X)^[j] (mOf X i) ∈ Icc (mOf X i) (i - 1) := by
  have := topD_iterate hA hi j
  exact ⟨this.1, this.2.1⟩

/-- **A bubble is connected** in the complement of any set disjoint from it. -/
theorem bubble_connected (hA : AllM X) : ∀ (d : ℕ) (i : ℤ), IsFT X i → (i - mOf X i).toNat = d →
    ∀ ℓ : Set ℤ, Disjoint (Icc (mOf X i) (i - 1)) ℓ →
      ∀ k ∈ Icc (mOf X i) (i - 1), Relation.EqvGen (cAdj X ℓ) (mOf X i) k := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi hd ℓ hdisj k hk
    have hnot : ∀ x ∈ Icc (mOf X i) (i - 1), x ∉ ℓ := fun x hx hxl =>
      Set.disjoint_left.1 hdisj hx hxl
    -- reaching the top-level part
    have htop : ∀ x, TopD X i x → Relation.EqvGen (cAdj X ℓ) (mOf X i) x := by
      intro x hx
      have hx' : x ∈ orbit X (mOf X i) := by rw [orbit_eq_top hA hi]; exact hx
      obtain ⟨n, rfl⟩ := hx'
      exact eqv_iterate n fun j _ => hnot _ (iterate_mem hA hi j)
    by_cases hkt : TopD X i k
    · exact htop k hkt
    · have hex : ∃ i', IsFT X i' ∧ mOf X i < mOf X i' ∧ mOf X i' ≤ k ∧ k < i' := by
        by_contra hno
        exact hkt ⟨hk.1, hk.2, hno⟩
      obtain ⟨i'', hmax, h1, h2⟩ := exists_maxsub hi hk.2 hex
      have hsub : Icc (mOf X i'') (i'' - 1) ⊆ Icc (mOf X i) (i - 1) := fun x hx => by
        have := hx.1; have := hx.2; have := hmax.2.1; have := hmax.2.2.1
        exact ⟨by omega, by omega⟩
      have hd'' : (i'' - mOf X i'').toNat < d := by
        have := hmax.2.1; have := hmax.2.2.1; omega
      have hdisj'' : Disjoint (Icc (mOf X i'') (i'' - 1)) ℓ := Set.disjoint_of_subset_left hsub hdisj
      have hlt'' := hmax.1.lt
      have h1' := ih _ hd'' i'' hmax.1 rfl ℓ hdisj'' k ⟨h1, by omega⟩
      have h2' := ih _ hd'' i'' hmax.1 rfl ℓ hdisj'' (i'' - 1) ⟨by omega, le_rfl⟩
      have htb := topD_before hi hmax
      have hlink : cAdj X ℓ (i'' - 1) (mOf X i'' - 1) :=
        ⟨hnot _ (hsub ⟨by omega, le_rfl⟩), hnot _ ⟨htb.1, htb.2.1⟩, Or.inr (partner_last hmax.1).symm⟩
      exact eT (htop _ htb) (eT (eS (eR hlink)) (eT (eS h2') h1'))

/-! ### The outside -/

lemma mate_mate (hA : AllM X) (k : ℤ) : mate X (mate X k) = k := by
  obtain ⟨l, hl⟩ := hA k
  rcases hl with h | h
  · rw [(mate_of_match h).1, (mate_of_match h).2]
  · rw [(mate_of_match h).2, (mate_of_match h).1]

lemma partner_partner (hA : AllM X) (k : ℤ) : partner X (partner X k) = k := by
  simp only [partner, sub_add_cancel, mate_mate hA, add_sub_cancel_right]

lemma notin_L (hA : AllM X) {o : ℤ} (ho : IsFT X o) {k : ℤ} (hk : k < mOf X o ∨ o ≤ k) :
    k ∉ orbit X (mOf X o) := by
  rw [orbit_eq_top hA ho]
  intro h
  rcases hk with hk | hk
  · have := h.1; omega
  · have := h.2.1; omega

/-- Consecutive outside indices are connected. -/
theorem out_step (hA : AllM X) {o : ℤ} (ho : IsFT X o) {k : ℤ}
    (hk : k + 1 < mOf X o ∨ o ≤ k) :
    Relation.EqvGen (cAdj X (orbit X (mOf X o))) k (k + 1) := by
  set ℓ := orbit X (mOf X o)
  have hmo := ho.lt
  have hkO : k ∉ ℓ := notin_L hA ho (by omega)
  have hk1O : k + 1 ∉ ℓ := notin_L hA ho (by omega)
  by_cases h1 : X (k + 1) = .flex
  · have h3 := isFT_of_flex hA h1
    set m3 := mOf X (k + 1)
    have hm3 := h3.match
    have hlt3 := hm3.1
    have hpart : partner X k = m3 - 1 := by simp only [partner, isFT_mate h3]; rfl
    have hnext : loopNext X (m3 - 1) = k + 1 := loopNext_m hm3 h1
    have hm3O : m3 - 1 ∉ ℓ := by
      refine notin_L hA ho ?_
      rcases hk with hk | hk
      · left; omega
      · rcases ft_laminar ho h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
        · right; omega
        · omega
        · omega
        · rcases eq_or_lt_of_le h with e | e
          · have := ft_eq_of_mOf h3 ho e; omega
          · left; omega
    exact eT (eR ⟨hkO, hm3O, Or.inr hpart.symm⟩) (eR ⟨hm3O, hk1O, Or.inl hnext.symm⟩)
  · by_cases h2 : FictB X (k + 1)
    · obtain ⟨o3, hm3, hF3⟩ := (fictB_iff hA).1 h2
      have h3 : IsFT X o3 := ⟨hF3, k + 1, hm3⟩
      have hm3e : mOf X o3 = k + 1 := mOf_eq hm3
      have hlt3 := hm3.1
      have hpart : partner X k = o3 - 1 := by simp only [partner, (mate_of_match hm3).1]
      have hnext : loopNext X (o3 - 1) = k + 1 := loopNext_o hm3 hF3
      have ho3O : o3 - 1 ∉ ℓ := by
        refine notin_L hA ho ?_
        rcases hk with hk | hk
        · rcases ft_laminar ho h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [hm3e] at h; omega
          · left; omega
          · rw [hm3e] at h; omega
          · rcases eq_or_lt_of_le h' with e | e
            · have := mOf_eq_of_ft ho h3 e; rw [hm3e] at this; omega
            · right; omega
        · right; omega
      exact eT (eR ⟨hkO, ho3O, Or.inr hpart.symm⟩) (eR ⟨ho3O, hk1O, Or.inl hnext.symm⟩)
    · exact eR ⟨hkO, hk1O, Or.inl (loopNext_succ h1 h2).symm⟩

/-- **The outside is connected.** -/
theorem outside_connected (hA : AllM X) {o : ℤ} (ho : IsFT X o) {k : ℤ}
    (hk : k < mOf X o ∨ o ≤ k) :
    Relation.EqvGen (cAdj X (orbit X (mOf X o))) (mOf X o - 1) k := by
  set m := mOf X o
  have hmo := ho.lt
  rcases hk with hk | hk
  · have key : ∀ d : ℕ, ∀ k, m - 1 - k = d → Relation.EqvGen (cAdj X (orbit X m)) (m - 1) k := by
      intro d
      induction d with
      | zero => intro k hk; rw [show k = m - 1 by omega]; exact Relation.EqvGen.refl _
      | succ d ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        exact eT h1 (eS (out_step hA ho (by omega)))
    exact key (m - 1 - k).toNat k (by omega)
  · have hbridge : Relation.EqvGen (cAdj X (orbit X m)) (m - 1) o :=
      eR ⟨notin_L hA ho (by omega), notin_L hA ho (by omega), Or.inl (loopNext_m ho.match ho.1).symm⟩
    have key : ∀ d : ℕ, ∀ k, k - o = d → Relation.EqvGen (cAdj X (orbit X m)) (m - 1) k := by
      intro d
      induction d with
      | zero => intro k hk; rw [show k = o by omega]; exact hbridge
      | succ d ih =>
        intro k hk
        have h1 := ih (k - 1) (by omega)
        have := out_step hA ho (k := k - 1) (by omega)
        rw [sub_add_cancel] at this
        exact eT h1 this
    exact key (k - o).toNat k (by omega)

/-! ### Closed and attached bubbles -/

/-- `i'` has an outer order matched below `φ(o)`. -/
def LowOuter (X : Seq) (o i' : ℤ) : Prop :=
  ∃ q, mOf X i' < q ∧ q < i' ∧ (∀ b, X q ≠ .burger b) ∧ mate X q < mOf X o

/-- `π` maps a bubble into itself. -/
lemma next_mem (hA : AllM X) {i' k : ℤ} (hi : IsFT X i') (hk : k ∈ Icc (mOf X i') (i' - 1)) :
    loopNext X k ∈ Icc (mOf X i') (i' - 1) := by
  have hlt := hi.lt
  have hk1 := hk.1
  rcases eq_or_lt_of_le hk.2 with e | e
  · rw [e, loopNext_o hi.match hi.1]; exact ⟨le_rfl, by omega⟩
  · by_cases h1 : X (k + 1) = .flex
    · have h3 := isFT_of_flex hA h1
      have hm3 := h3.match
      have h3lt := hm3.1
      have hn : loopNext X k = mOf X (k + 1) := by
        have := loopNext_o hm3 h1; rwa [add_sub_cancel_right] at this
      rw [hn]
      rcases ft_laminar hi h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · omega
      · exact ⟨h, by omega⟩
      · omega
    · by_cases h2 : FictB X (k + 1)
      · obtain ⟨o3, hm3, hF3⟩ := (fictB_iff hA).1 h2
        have h3 : IsFT X o3 := ⟨hF3, k + 1, hm3⟩
        have hm3e : mOf X o3 = k + 1 := mOf_eq hm3
        have h3lt := hm3.1
        have hn : loopNext X k = o3 := by
          have := loopNext_m hm3 hF3; rwa [add_sub_cancel_right] at this
        rw [hn]
        rcases ft_laminar hi h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hm3e] at h; omega
        · omega
        · rw [hm3e] at h
          rcases eq_or_lt_of_le h' with e' | e'
          · have := mOf_eq_of_ft h3 hi e'; rw [hm3e] at this; omega
          · exact ⟨by omega, by omega⟩
        · rw [hm3e] at h; omega
      · rw [loopNext_succ h1 h2]; exact ⟨by omega, by omega⟩

/-- `π⁻¹` maps a bubble into itself. -/
lemma prev_mem (hA : AllM X) {i' k : ℤ} (hi : IsFT X i') (hk : k ∈ Icc (mOf X i') (i' - 1)) :
    loopPrev X k ∈ Icc (mOf X i') (i' - 1) := by
  have hlt := hi.lt
  have hk2 := hk.2
  rcases eq_or_lt_of_le hk.1 with e | e
  · rw [← e]
    have hf : FictB X (mOf X i') := fictB_of hi.match hi.1
    simp only [loopPrev, if_pos (Or.inr hf), (mate_of_match hi.match).1]
    exact ⟨by omega, le_rfl⟩
  · by_cases h1 : X k = .flex
    · have h3 := isFT_of_flex hA h1
      have hm3 := h3.match
      have h3lt := hm3.1
      simp only [loopPrev, if_pos (Or.inl h1), isFT_mate h3]
      rcases ft_laminar hi h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · omega
      · rcases eq_or_lt_of_le h with e' | e'
        · have := ft_eq_of_mOf hi h3 e'; omega
        · exact ⟨by omega, by omega⟩
      · omega
    · by_cases h2 : FictB X k
      · obtain ⟨o3, hm3, hF3⟩ := (fictB_iff hA).1 h2
        have h3 : IsFT X o3 := ⟨hF3, k, hm3⟩
        have hm3e : mOf X o3 = k := mOf_eq hm3
        have h3lt := hm3.1
        simp only [loopPrev, if_pos (Or.inr h2), (mate_of_match hm3).1]
        rcases ft_laminar hi h3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hm3e] at h; omega
        · omega
        · rw [hm3e] at h
          rcases eq_or_lt_of_le h' with e' | e'
          · have := mOf_eq_of_ft h3 hi e'; rw [hm3e] at this; omega
          · exact ⟨by omega, by omega⟩
        · rw [hm3e] at h; omega
      · simp only [loopPrev, if_neg (not_or.2 ⟨h1, h2⟩)]; exact ⟨by omega, by omega⟩

/-- The partner of an index of a maximal bubble is in the bubble, or is a top-level index of `o`,
when no outer order of the bubble is matched below `φ(o)`. -/
lemma partner_mem (hA : AllM X) {o i' k : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i')
    (hNL : ¬ LowOuter X o i') (hk : k ∈ Icc (mOf X i') (i' - 1)) :
    partner X k ∈ Icc (mOf X i') (i' - 1) ∨ TopD X o (partner X k) := by
  have hlt := hi.1.lt
  have hk1 := hk.1
  have hk2 := hk.2
  set m' := mOf X i'
  rcases eq_or_lt_of_le hk2 with e | e
  · right; rw [e, partner_last hi.1]; exact topD_before ho hi
  · by_cases hb : ∃ b, X (k + 1) = .burger b
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨l, hl, hl2⟩ := burger_inside hi.1.match hi.1.1 hb (by omega) (by omega)
      left
      simp only [partner, (mate_of_match hl).1]
      have := hl.1
      exact ⟨by omega, by omega⟩
    · push Not at hb
      obtain ⟨p, hp⟩ := order_matched hA hb
      have hpm : mate X (k + 1) = p := (mate_of_match hp).2
      have hplt := hp.1
      simp only [partner, hpm]
      by_cases hp1 : m' < p
      · left; exact ⟨by omega, by omega⟩
      · right
        have hpne : p ≠ m' := by
          intro e'
          rw [e'] at hp
          have := Sheffield.isMatch_unique X hp hi.1.match
          omega
        have hpm' : p < m' := lt_of_le_of_ne (not_lt.1 hp1) hpne
        have hpo : mOf X o ≤ p := by
          by_contra h
          push Not at h
          exact hNL ⟨k + 1, by omega, by omega, hb, by rw [hpm]; exact h⟩
        have hpo' : mOf X o < p := by
          rcases eq_or_lt_of_le hpo with e' | e'
          · exfalso
            rw [← e'] at hp
            have := Sheffield.isMatch_unique X hp ho.match
            have := hi.2.2.1
            omega
          · exact e'
        refine ⟨by omega, by have := hi.2.2.1; omega, ?_⟩
        rintro ⟨i3, hi3, h31, h32, h33⟩
        obtain ⟨bp, hbp⟩ := burger_of_isMatch hp
        have hi3p : p < i3 := by
          rcases eq_or_lt_of_le (show p ≤ i3 by omega) with e' | e'
          · rw [← e'] at hi3; rw [hi3.1] at hbp; simp at hbp
          · exact e'
        obtain ⟨l, hl, hl2⟩ := burger_inside hi3.match hi3.1 hbp (by omega) hi3p
        have hlq := Sheffield.isMatch_unique X hl hp
        have hi3o : i3 < o := inner_lt ho hi3 h31 (by have := hi.2.2.1; omega)
        rcases ft_laminar hi.1 hi3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
        · omega
        · omega
        · omega
        · rcases eq_or_lt_of_le h' with e' | e'
          · have := mOf_eq_of_ft hi.1 hi3 e'; omega
          · exact hi.2.2.2 ⟨i3, hi3, h31, hi3o, by omega, e'⟩

end FK
end GMS
