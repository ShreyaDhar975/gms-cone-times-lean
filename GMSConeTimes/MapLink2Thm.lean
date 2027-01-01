import GMSConeTimes.MapLink2Cycle

/-!
# `prop-cone-loops-discrete`, `prop-max-cycle`, `prop-L-nest` in map language

For the infinite FK map `(wordMap X, wT X)` of an all-matched word, with the simple cycles of
`MapLink2Cycle` (bond formulation, `Bd = Set.Finite` = "disconnected from `∞`"):

* **`gmsl_cone_loops_discrete`** (Lemma `prop-cone-loops-discrete`): for every `F`-time `i`,
  `∂P(i)` is a simple cycle, contained in `S` if `X_{φ(i)} = C` (`i ∈ 𝓘^L`) and in `S*` if
  `X_{φ(i)} = H` (`i ∈ 𝓘^R`); `P(i)` is exactly the set of Q-edges it disconnects from `∞`;
  `Area(P(i)) = i − φ(i)`; `Len(∂P(i)) = |X(φ(i), i)| + 1` (number of boundary edges = boundary
  darts inside `P(i)`); and `φ_*(i)` is the first time `λ` crosses a quadrilateral of `∂P(i)`
  (least burger position of a boundary quadrilateral).
* **`gmsl_max_cycle`** (Lemma `prop-max-cycle`): for every maximal simple cycle `C` of type
  `S` or `S*`, the set it disconnects from `∞` is `P(i)` for an `F`-time `i` (of the same type).
* **`gmsl_L_nest`** (Lemma `prop-L-nest`): if `P(i) ⊆ P(i')` then
  `∂P(i) ∩ ∂P(i') ≠ ∅ ↔ φ_*(i) ≤ φ(i')`. The paper's hypothesis that `i, i'` have the same type
  is not needed.

In `prop-max-cycle` the literal Definition `def-max-cycle` ("no simple cycle `C'` sharing an
edge with `C` disconnects `U` from `∞`") is contradictory (take `C' = C`); we read it as
`C' ≠ C` (`IsMaxSimpleCycle`).
-/

open Sheffield Sheffield.Proved Set

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

lemma gmsl_cutComp_eq {D : Type*} {M : CombMap D} {T C : Set D} {a b : D}
    (h : Relation.EqvGen (cutAdj M T C) a b) : cutComp M T C a = cutComp M T C b := by
  ext x; exact ⟨fun hx => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hx,
    fun hx => Relation.EqvGen.trans _ _ _ h hx⟩

lemma gmsl_inside_step {D : Type*} {M : CombMap D} {T C : Set D} {Bd : Set D → Prop} {a b : D}
    (h : Relation.EqvGen (cutAdj M T C) a b) : a ∈ cInside M T Bd C ↔ b ∈ cInside M T Bd C := by
  unfold cInside; simp only [mem_setOf_eq]; rw [gmsl_cutComp_eq h]

/-- **Lemma `prop-cone-loops-discrete`**, map form, for an arbitrary `F`-time `i`. -/
theorem gmsl_cone_loops_discrete (hA : AllM X) {i : ℤ} (hi : IsFT X i) :
    IsSimpleCycle WM WT Set.Finite (bdrySet WM (Icc (mOf X i) (i - 1))) ∧
    CycType WT (btype X (mOf X i)) (bdrySet WM (Icc (mOf X i) (i - 1))) ∧
    cInside WM WT Set.Finite (bdrySet WM (Icc (mOf X i) (i - 1))) = Icc (mOf X i) (i - 1) ∧
    ((Icc (mOf X i) (i - 1)).ncard : ℤ) = i - mOf X i ∧
    {d ∈ Icc (mOf X i) (i - 1) | (wordMap X).α d ∉ Icc (mOf X i) (i - 1)}.ncard =
      (window X (mOf X i) i).orders.length + 1 ∧
    IsLeast (quadB X '' (bdrySet WM (Icc (mOf X i) (i - 1)))) (phiStar X i) := by
  set m := mOf X i with hmdef
  set U := Icc m (i - 1) with hU
  have hmi := hi.lt
  have hIn : cInside WM WT Set.Finite (bdrySet WM U) = U := by
    ext d
    show (cutComp WM WT (bdrySet WM U) d).Finite ↔ d ∈ U
    constructor
    · intro hfin
      by_contra hd
      have hsub : ∀ n : ℕ, i + (n : ℤ) ∈ cutComp WM WT (bdrySet WM U) d := fun n =>
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (gmsl_bub_conn_out hA hi hd))
          (gmsl_bub_conn_out hA hi (by simp only [hU, mem_Icc]; omega))
      exact Set.infinite_of_injective_forall_mem (fun x y h => by simpa using h) hsub hfin
    · intro hd
      refine (Set.finite_Icc m (i - 1)).subset fun x hx => ?_
      exact (eqvGen_invariant (· ∈ U) (fun a b h => gmsl_bub_inv hA hi h) hx).1 hd
  have hpl : FK.partner X (i - 1) = m - 1 := partner_last hi
  have hαC : ∀ d ∈ bdrySet WM U, (wordMap X).α d ∈ bdrySet WM U := by
    intro d hd
    rw [gmsl_word_alpha hA, gmsl_mem_bdry hA, partner_partner hA]
    rw [gmsl_mem_bdry hA] at hd; tauto
  -- the boundary darts inside `U`
  have hchar : {d ∈ U | (wordMap X).α d ∉ U} = insert (i - 1) ((fun q => q - 1) '' outerOrders X i) := by
    ext d
    simp only [mem_setOf_eq, gmsl_word_alpha hA, mem_insert_iff, mem_image]
    constructor
    · rintro ⟨hd, hp⟩
      rcases (gmsl_bdry_char hA hi hd).1 hp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨d + 1, h, by ring⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · have hd : i - 1 ∈ U := by simp only [hU, mem_Icc]; omega
        exact ⟨hd, (gmsl_bdry_char hA hi hd).2 (Or.inl rfl)⟩
      · have hd : q - 1 ∈ U := by
          have := hq.1; have := hq.2.1; simp only [hU, mem_Icc]; omega
        exact ⟨hd, (gmsl_bdry_char hA hi hd).2 (Or.inr (by simpa using hq))⟩
  refine ⟨⟨⟨i - 1, ?_⟩, hαC, ?_, ?_, ?_, ?_, ?_⟩, gmsl_bdry_type hA hi, hIn, ?_, ?_, ?_⟩
  · rw [gmsl_mem_bdry hA, hpl]; simp only [hU, mem_Icc]; omega
  · rw [hIn]; exact ⟨m, by simp only [hU, mem_Icc]; omega⟩
  · rw [hIn]; exact ⟨i, by simp only [hU, mem_compl_iff, mem_Icc]; omega⟩
  · rw [hIn]; intro d hd d' hd'
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (gmsl_bub_conn_in hA hi hd))
      (gmsl_bub_conn_in hA hi hd')
  · rw [hIn]; intro d hd d' hd'
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (gmsl_bub_conn_out hA hi hd))
      (gmsl_bub_conn_out hA hi hd')
  · rw [hIn]; intro d hd
    rw [gmsl_mem_bdry hA] at hd; rw [gmsl_word_alpha hA]; tauto
  · have := ncard_bub hi; unfold bub at this; rw [this]; omega
  · have hfin : (outerOrders X i).Finite :=
      (Set.finite_Ioo m i).subset fun q hq => ⟨hq.1, hq.2.1⟩
    have hnot : i - 1 ∉ (fun q => q - 1) '' outerOrders X i := by
      rintro ⟨q, hq, he⟩; have := hq.2.1; simp only at he; omega
    rw [hchar, Set.ncard_insert_of_notMem hnot (hfin.image _),
      Set.InjOn.ncard_image (fun x _ y _ h => by simpa using h), orders_len_eq_outer hA hi]
  · -- `φ_*(i)` is the least burger position of a boundary quadrilateral
    obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
    have hqb : ∀ d ∈ bdrySet WM U, quadB X d = m ∨
        ∃ q ∈ outerOrders X i, quadB X d = mOf X q := by
      intro d hd
      wlog hdU : d ∈ U generalizing d
      · have h' := hαC d hd
        rw [gmsl_word_alpha hA] at h'
        have hdU' : FK.partner X d ∈ U := by rw [gmsl_mem_bdry hA] at hd; tauto
        have := this _ h' hdU'
        unfold FK.partner at this
        rwa [gmsl_quadB_mate hA, add_sub_cancel_right] at this
      rw [gmsl_mem_bdry hA] at hd
      rcases (gmsl_bdry_char hA hi hdU).1 (by tauto) with rfl | hq
      · exact Or.inl (quadB_last hi)
      · right; refine ⟨d + 1, hq, ?_⟩
        obtain ⟨p, hp⟩ := hq.2.2.1
        rw [mOf_eq hp, show d = d + 1 - 1 by ring, quadB_order hp]
    have hmem_i : i - 1 ∈ bdrySet WM U := by
      rw [gmsl_mem_bdry hA, hpl]; simp only [hU, mem_Icc]; omega
    have houter : ∀ q ∈ outerOrders X i, q - 1 ∈ bdrySet WM U ∧ quadB X (q - 1) = mOf X q := by
      intro q hq
      have hd : q - 1 ∈ U := by have := hq.1; have := hq.2.1; simp only [hU, mem_Icc]; omega
      obtain ⟨p, hp⟩ := hq.2.2.1
      refine ⟨?_, by rw [quadB_order hp, mOf_eq hp]⟩
      rw [gmsl_mem_bdry hA]
      have := (gmsl_bdry_char hA hi hd).2 (Or.inr (by simpa using hq))
      tauto
    have hdec : ∀ q ∈ outerOrders X i, ∀ s ∈ outerOrders X i, q ≤ s → mOf X s ≤ mOf X q := by
      intro q hq s hs hqs
      rcases eq_or_lt_of_le hqs with rfl | hlt
      · exact le_rfl
      obtain ⟨p, hp⟩ := hq.2.2.1
      obtain ⟨p', hp'⟩ := hs.2.2.1
      have e1 := mOf_eq hp; have e2 := mOf_eq hp'
      have t1 := outer_type hi hb hq.1 hq.2.1 hp (by rw [← e1]; exact hq.2.2.2)
      have t2 := outer_type hi hb hs.1 hs.2.1 hp' (by rw [← e2]; exact hs.2.2.2)
      rw [e1, e2]
      have h3 := hs.2.2.2
      rw [e2] at h3
      have h4 := hq.1
      exact (outer_decreasing hp hp' t1 t2 hlt (by omega)).le
    unfold phiStar
    split_ifs with hne
    · have hs := sSup_outer_mem hne
      refine ⟨⟨_, (houter _ hs).1, (houter _ hs).2⟩, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      rcases hqb d hd with h | ⟨q, hq, h⟩
      · rw [h]; exact (hs.2.2.2).le
      · rw [h]; exact hdec q hq _ hs (le_csSup (outerOrders_bdd X i) hq)
    · refine ⟨⟨i - 1, hmem_i, quadB_last hi⟩, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      rcases hqb d hd with h | ⟨q, hq, h⟩
      · rw [h]
      · exact absurd ⟨q, hq⟩ hne

/-- **Lemma `prop-max-cycle`**, map form. -/
theorem gmsl_max_cycle (hA : AllM X) {c : Burger} {C : Set ℤ}
    (hC : IsMaxSimpleCycle WM WT Set.Finite c C) :
    ∃ i, IsFT X i ∧ X (mOf X i) = .burger c ∧
      cInside WM WT Set.Finite C = Icc (mOf X i) (i - 1) := by
  obtain ⟨⟨hne, hαC, hin, hout, hcin, hcout, hside⟩, htype, hmax⟩ := hC
  set In := cInside WM WT Set.Finite C with hIn
  have step : ∀ a b, Relation.EqvGen (cutAdj WM WT C) a b → (a ∈ In ↔ b ∈ In) :=
    fun a b h => gmsl_inside_step h
  obtain ⟨d0, hd0⟩ := hin
  have hfin : In.Finite := (show (cutComp WM WT C d0).Finite from hd0).subset
    fun x hx => hcin d0 hd0 x hx
  obtain ⟨u, hu, hmin⟩ := hfin.toFinset.exists_min_image id ⟨d0, hfin.mem_toFinset.2 hd0⟩
  simp only [Finite.mem_toFinset, id] at hu hmin
  have hu1 : u - 1 ∉ In := fun h => by have := hmin _ h; omega
  by_cases hF : X u = .flex
  · exfalso
    obtain ⟨n, hn⟩ := order_matched hA (k := u) (fun c h => by rw [hF] at h; simp at h)
    have := (step _ _ (gmsl_cut_tour hA C (n - 1))).2
    rw [loopNext_m hn hF] at this
    have := hmin _ (this hu); have := hn.1; omega
  by_cases hf : FictB X u
  · obtain ⟨⟨cb, hcb⟩, hF2⟩ := hf
    obtain ⟨o, ho⟩ := hA u
    have hmo := matched_burger hcb ho
    rw [(mate_of_match hmo).1] at hF2
    have hoFT : IsFT X o := ⟨hF2, u, hmo⟩
    have hmO : mOf X o = u := mOf_eq hmo
    have hun : loopNext X (u - 1) = o := loopNext_m hmo hF2
    have hon : loopNext X (o - 1) = u := loopNext_o hmo hF2
    have hoIn : o ∉ In := fun h => hu1 ((step _ _ (gmsl_cut_tour hA C (u - 1))).2 (by rwa [hun]))
    have ho1In : o - 1 ∈ In := (step _ _ (gmsl_cut_tour hA C (o - 1))).2 (by rwa [hon])
    have hpu : FK.partner X (u - 1) = o - 1 := by
      unfold FK.partner; rw [sub_add_cancel, (mate_of_match hmo).1]
    have hu1C : u - 1 ∈ C := by
      by_contra h
      have := (step _ _ (gmsl_cut_alpha hA h)).2
      rw [hpu] at this; exact hu1 (this ho1In)
    -- the type of `C` is the type of the burger `u`
    have hty : cb = c := by
      have h1 := htype _ hu1C
      have h2 : u - 1 ∈ WT ↔ btype X u = .C := by
        show InS X (quadB X (u - 1)) ↔ _
        have : quadB X (u - 1) = u := by unfold quadB; rw [sub_add_cancel, if_pos ⟨cb, hcb⟩]
        rw [this, ← hmO]; exact inS_fict hoFT
      rw [btype_eq hcb] at h2
      exact burger_iff_C.1 (h2.symm.trans h1)
    subst hty
    obtain ⟨hsc', hty', hIn', -⟩ := gmsl_cone_loops_discrete hA hoFT
    rw [hmO] at hsc' hty' hIn'
    rw [btype_eq hcb] at hty'
    set U' := Icc u (o - 1)
    have hmo' := hmo.1
    -- `In ⊆ U'`
    have key : ∀ y ∈ U', u ≤ FK.partner X y → FK.partner X y ∈ U' := by
      intro y hy hpy
      simp only [U', mem_Icc] at hy ⊢
      refine ⟨hpy, ?_⟩
      unfold FK.partner at hpy ⊢
      rcases eq_or_lt_of_le (show y + 1 ≤ o by omega) with he | hlt
      · rw [he, (mate_of_match hmo).2] at hpy; omega
      · by_cases hb : ∃ c', X (y + 1) = .burger c'
        · obtain ⟨c', hc'⟩ := hb
          obtain ⟨l, hl, hli⟩ := burger_inside hmo hF2 hc' (by omega) hlt
          rw [(mate_of_match hl).1]; omega
        · obtain ⟨n, hn⟩ := order_matched hA (k := y + 1) (fun c h => hb ⟨c, h⟩)
          rw [(mate_of_match hn).2]; have := hn.1; omega
    have hsub : In ⊆ U' := by
      intro x hx
      set K := cutComp WM WT C u
      have hxK : x ∈ K := hcin u hu x hx
      have hKIn : ∀ y ∈ K, y ∈ In := fun y hy => (step _ _ hy).1 hu
      have inv := eqvGen_invariant (fun y => y ∈ U' ∧ y ∈ K) (fun a b hab => by
        have hab' := Relation.EqvGen.rel _ _ hab
        have hK : a ∈ K ↔ b ∈ K := ⟨fun h => Relation.EqvGen.trans _ _ _ h hab',
          fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hab')⟩
        by_cases haK : a ∈ K
        · have hbK := hK.1 haK
          simp only [haK, hbK, and_true]
          rcases (gmsl_cutAdj_iff hA C a b).1 hab with rfl | ⟨rfl, -⟩
          · have := gmsl_bub_next hA hoFT (k := a); rw [hmO] at this; exact this.symm
          · have hua := hmin _ (hKIn _ haK)
            have hub := hmin _ (hKIn _ hbK)
            constructor
            · intro ha; exact key _ ha hub
            · intro hb; have := key _ hb (by rw [partner_partner hA]; exact hua)
              rwa [partner_partner hA] at this
        · simp [haK, mt hK.2 haK]) hxK
      have hu' : u ∈ U' := by simp only [U', mem_Icc]; omega
      exact (inv.1 ⟨hu', Relation.EqvGen.refl u⟩).1
    have hshare : (C ∩ bdrySet WM U').Nonempty := by
      refine ⟨u - 1, hu1C, ?_⟩
      rw [gmsl_mem_bdry hA, hpu]; simp only [U', mem_Icc]; omega
    have heq := hmax _ hsc' hty' hshare (by rw [hIn']; exact hsub)
    refine ⟨o, hoFT, by rw [hmO]; exact hcb, ?_⟩
    rw [hmO]
    show cInside WM WT Set.Finite C = U'
    rw [← heq]; exact hIn'
  · exfalso
    have := (step _ _ (gmsl_cut_tour hA C (u - 1))).2
    rw [loopNext_succ (by rw [sub_add_cancel]; exact hF) (by rw [sub_add_cancel]; exact hf),
      sub_add_cancel] at this
    exact hu1 (this hu)

/-- **Lemma `prop-L-nest`**, map form. -/
theorem gmsl_L_nest (hA : AllM X) {i i' : ℤ} (hi : IsFT X i) (hi' : IsFT X i')
    (hsub : Icc (mOf X i) (i - 1) ⊆ Icc (mOf X i') (i' - 1)) :
    (bdrySet WM (Icc (mOf X i) (i - 1)) ∩ bdrySet WM (Icc (mOf X i') (i' - 1))).Nonempty ↔
      phiStar X i ≤ mOf X i' := by
  set m := mOf X i
  set m' := mOf X i'
  have hmi := hi.lt
  have hle := (Set.Icc_subset_Icc_iff (show m ≤ i - 1 by omega)).1 hsub
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
  -- step 1
  have s1 : (bdrySet WM (Icc m (i - 1)) ∩ bdrySet WM (Icc m' (i' - 1))).Nonempty ↔
      ∃ k ∈ Icc m (i - 1), FK.partner X k ∉ Icc m' (i' - 1) := by
    simp only [Set.Nonempty, mem_inter_iff, gmsl_mem_bdry hA]
    constructor
    · rintro ⟨d, h1, h2⟩
      by_cases hd : d ∈ Icc m (i - 1)
      · exact ⟨d, hd, fun h => h2 ⟨fun _ => h, fun _ => hsub hd⟩⟩
      · have hp : FK.partner X d ∈ Icc m (i - 1) := by tauto
        refine ⟨_, hp, ?_⟩
        rw [partner_partner hA]
        intro h; exact h2 ⟨fun _ => hsub hp, fun _ => h⟩
    · rintro ⟨k, hk, hp⟩
      exact ⟨k, fun h => hp (hsub (h.1 hk)), fun h => hp (h.1 (hsub hk))⟩
  rw [s1]
  -- step 2
  have s2 : (∃ k ∈ Icc m (i - 1), FK.partner X k ∉ Icc m' (i' - 1)) ↔
      (m ≤ m' ∨ ∃ q ∈ outerOrders X i, mOf X q ≤ m') := by
    constructor
    · rintro ⟨k, hk, hp⟩
      have hp' : FK.partner X k ∉ Icc m (i - 1) := fun h => hp (hsub h)
      rcases (gmsl_bdry_char hA hi hk).1 hp' with rfl | hq
      · left; rw [partner_last hi] at hp; simp only [mem_Icc] at hp; omega
      · right; refine ⟨k + 1, hq, ?_⟩
        obtain ⟨p, hpq⟩ := hq.2.2.1
        unfold FK.partner at hp; rw [(mate_of_match hpq).2] at hp
        rw [mOf_eq hpq]; have := hq.2.2.2; rw [mOf_eq hpq] at this
        simp only [mem_Icc] at hp; omega
    · rintro (h | ⟨q, hq, h⟩)
      · refine ⟨i - 1, by simp only [mem_Icc]; omega, ?_⟩
        rw [partner_last hi]; simp only [mem_Icc]; omega
      · obtain ⟨p, hpq⟩ := hq.2.2.1
        refine ⟨q - 1, by have := hq.1; have := hq.2.1; simp only [mem_Icc]; omega, ?_⟩
        unfold FK.partner; rw [sub_add_cancel, (mate_of_match hpq).2]
        rw [mOf_eq hpq] at h; simp only [mem_Icc]; omega
  rw [s2]
  -- step 3
  unfold phiStar
  split_ifs with hne
  · have hs := sSup_outer_mem hne
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · have := hs.2.2.2; omega
      · refine le_trans ?_ h
        rcases eq_or_lt_of_le (le_csSup (outerOrders_bdd X i) hq) with he | hlt
        · rw [he]
        obtain ⟨p, hp⟩ := hq.2.2.1
        obtain ⟨p', hp'⟩ := hs.2.2.1
        have e1 := mOf_eq hp; have e2 := mOf_eq hp'
        have t1 := outer_type hi hb hq.1 hq.2.1 hp (by rw [← e1]; exact hq.2.2.2)
        have t2 := outer_type hi hb hs.1 hs.2.1 hp' (by rw [← e2]; exact hs.2.2.2)
        rw [e1, e2]
        have h3 := hs.2.2.2
        rw [e2] at h3
        have h4 := hq.1
        exact (outer_decreasing hp hp' t1 t2 hlt (by omega)).le
    · intro h; exact Or.inr ⟨_, hs, h⟩
  · constructor
    · rintro (h | ⟨q, hq, -⟩); exact h; exact absurd ⟨q, hq⟩ hne
    · exact Or.inl

end MapLink
end GMS
