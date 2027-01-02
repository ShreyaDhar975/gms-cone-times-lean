import GMSConeTimes.MapLink4Inf3

/-!
# Infinite volume and genuine cycles, part 4: bond-form simple cycles of the infinite word map

For the infinite word map `wordMap X` of an all-matched word `X`, and an edge set `C` of primal
type (`CycType (wT X) .C C`, i.e. `C ⊆ S`) or dual type (`C ⊆ S*`):

* `gmse_inf_primal_fwd`, `gmse_inf_dual_fwd` (no extra hypothesis): a bond-form simple cycle
  (`IsSimpleCycle … Set.Finite C`, `MapLink2Cycle`) is a genuine simple cycle of the primal graph
  (`IsGenCycle (wordMap X) C`), resp. of the dual graph (`IsGenCycle (wordMap X).dual C`);
* `gmse_inf_primal`, `gmse_inf_dual`: the converse holds as well, under `gmse_Cross X` (every
  finite interval `[L, R]` is crossed by a match `m < L < R < o`): this is exactly what is used to
  know that the *outside* of a genuine cycle is cut-connected (in infinite volume the outside must
  be one infinite piece, which is a global property of the infinite map). `gmse_Cross X` holds for
  `μ`-a.e. `X` (GMS/Sheffield: a.s. infinitely many matches cross every gap), but that a.s.
  statement is not formalized in the library, so it is kept as an explicit hypothesis.
  A genuine cycle is automatically finite, so no finiteness hypothesis is needed.

Proof: a finite `C` lies (with a margin containing all the mates involved) in a window `[a₀, b₀]`;
`gmse_closure` closes it into a closed window of a word `Y = X` on `[a₀, b₀]`, encoding a finite
planar map `M` (Sheffield's bijection). Then
* genuine cycles transfer (`gmse_gen_transfer`), since vertices/faces are local
  (`gmse_word_sameV`, `gmse_win_sameV_gen`, `gmse_SV_congr`);
* bond-form simple cycles transfer (`gmse_transfer`), given that the two ends are cut-connected;
* in `M`, bond form ↔ genuine (`gmse_cycle_iff_primal`, `gmse_cycle_iff_dual`, planar duality).
-/

open Sheffield Sheffield.Proved Set Relation

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

/-- Genuine cycles transfer along a map that is injective on `C` and preserves `α` and SameV. -/
lemma gmse_gen_transfer {A B : Type*} (N : CombMap A) (N' : CombMap B) (f : A → B) (C : Set A)
    (hinj : InjOn f C) (hαC : ∀ x ∈ C, N.α x ∈ C) (hα : ∀ x ∈ C, N'.α (f x) = f (N.α x))
    (hsv : ∀ x ∈ C, ∀ y ∈ C, gmse_SameV N' (f x) (f y) ↔ gmse_SameV N x y) :
    IsGenCycle N C ↔ IsGenCycle N' (f '' C) := by
  constructor
  · rintro ⟨n, hn, c, hC, h1, h2, h3⟩
    have mc : ∀ i < n, c i ∈ C := fun i hi => by rw [hC]; exact ⟨i, hi, Or.inl rfl⟩
    have mc' : ∀ i < n, N.α (c i) ∈ C := fun i hi => hαC _ (mc i hi)
    have hmod : ∀ i, (i + 1) % n < n := fun i => Nat.mod_lt _ (by omega)
    refine ⟨n, hn, f ∘ c, ?_, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hC] at hx
        obtain ⟨i, hi, rfl | rfl⟩ := hx
        · exact ⟨i, hi, Or.inl rfl⟩
        · exact ⟨i, hi, Or.inr (hα _ (mc i hi)).symm⟩
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact ⟨c i, mc i hi, rfl⟩
        · exact ⟨N.α (c i), mc' i hi, (hα _ (mc i hi)).symm⟩
    · simp only [Function.comp]
      rw [hα _ (mc i hi), hsv _ (mc' i hi) _ (mc _ (hmod i))]
      exact h1 i hi
    · exact h2 i hi j hj ((hsv _ (mc i hi) _ (mc j hj)).1 h)
    · simp only [Function.comp] at h
      rw [hα _ (mc j hj)] at h
      exact h3 i hi j hj (hinj (mc i hi) (mc' j hj) h)
  · rintro ⟨n, hn, c', hC', h1, h2, h3⟩
    have mc : ∀ i, i < n → ∃ x ∈ C, f x = c' i := fun i hi => by
      have : c' i ∈ f '' C := by rw [hC']; exact ⟨i, hi, Or.inl rfl⟩
      exact this
    obtain ⟨x0, -, -⟩ := mc 0 (by omega)
    have : Nonempty A := ⟨x0⟩
    choose! c hcC hcf using mc
    have hαf : ∀ i < n, N'.α (c' i) = f (N.α (c i)) := fun i hi => by
      rw [← hcf i hi, hα _ (hcC i hi)]
    have hmod : ∀ i, (i + 1) % n < n := fun i => Nat.mod_lt _ (by omega)
    refine ⟨n, hn, c, ?_, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
    · ext x
      constructor
      · intro hx
        have : f x ∈ f '' C := ⟨x, hx, rfl⟩
        rw [hC'] at this
        obtain ⟨i, hi, h | h⟩ := this
        · rw [← hcf i hi] at h
          exact ⟨i, hi, Or.inl (hinj hx (hcC i hi) h)⟩
        · rw [hαf i hi] at h
          exact ⟨i, hi, Or.inr (hinj hx (hαC _ (hcC i hi)) h)⟩
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact hcC i hi
        · exact hαC _ (hcC i hi)
    · rw [← hsv _ (hαC _ (hcC i hi)) _ (hcC _ (hmod i)), ← hαf i hi, hcf _ (hmod i)]
      exact h1 i hi
    · apply h2 i hi j hj
      rw [← hcf i hi, ← hcf j hj, hsv _ (hcC i hi) _ (hcC j hj)]; exact h
    · apply h3 i hi j hj
      rw [← hcf i hi, hαf j hj, h]

section Setup
variable {X : Seq} (hA : AllM X) {D : Type*} [Fintype D] [DecidableEq D] {Y : Seq} {a b : ℤ}
  {M : CombMap D} {r : D} {T Tt : Finset D} (E : WinEnc Y a b M r T Tt) (hT : M.EdgeClosed T)
  {a0 b0 L R : ℤ} (hXY : ∀ m, a0 ≤ m → m ≤ b0 → Y m = X m) (ha : a ≤ a0) (hb : b0 ≤ b)
  (hmar : ∀ j, L ≤ j → j ≤ R + 1 →
    (a0 + 1 ≤ j ∧ j ≤ b0 - 1) ∧ (a0 + 1 ≤ mate X j ∧ mate X j ≤ b0 - 1))
  {C : Set ℤ} (hC : C ⊆ Icc (L + 1) (R - 1))
include hA E hT hXY ha hb hmar hC

local notation "WM" => wordMap X
local notation "WT" => wT X
local notation "lb" => lab M Tt r a

lemma gmse_sv_transfer (NM : CombMap D) (NX : CombMap ℤ) (c : Burger)
    (hNM : ∀ k, a - 1 ≤ k → k ≤ b - 1 → NM.σ (lb k) = lb (gmse_sig Y c k))
    (hNX : ∀ x y, gmse_SameV NX x y ↔ gmse_SV X c x y) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C) :
    gmse_SameV NM (lb x) (lb y) ↔ gmse_SameV NX x y := by
  have hxW := gmse_C_W hA E hT hXY ha hb hmar hC hx
  have hyW := gmse_C_W hA E hT hXY ha hb hmar hC hy
  have hx' := hC hx; have hy' := hC hy
  simp only [mem_Icc] at hx' hy'
  rw [gmse_win_sameV_gen E NM c hNM hxW.1 hxW.2 hyW.1 hyW.2, hNX]
  apply gmse_SV_congr
  intro j h1 h2
  have hj := hmar j (by omega) (by omega)
  obtain ⟨e1, -, e3, -⟩ := gmse_loc (c := c) hA hXY (j := j) (by omega) (by omega) (by omega)
    (by omega)
  exact ⟨e3.symm, e1⟩

lemma gmse_alpha_transfer {x : ℤ} (hx : x ∈ C) : M.α (lb x) = lb ((wordMap X).α x) := by
  have := hC hx; simp only [mem_Icc] at this
  have hg := gmse_good_of (X := X) (a0 := a0) (b0 := b0) hmar (k := x) (by omega) (by omega)
  obtain ⟨hW, -, -⟩ := gmse_good_W E ha hb hg
  rw [gmsl_lab_alpha E hW.1 hW.2, gmse_good_partner hA hXY hg, gmsl_word_alpha hA]

lemma gmse_inj_transfer : InjOn lb C := fun x hx y hy h => by
  have hxW := gmse_C_W hA E hT hXY ha hb hmar hC hx
  have hyW := gmse_C_W hA E hT hXY ha hb hmar hC hy
  exact gmsl_lab_inj E hxW.1 hxW.2 hyW.1 hyW.2 h

lemma gmse_gen_primal (hαC : ∀ x ∈ C, (wordMap X).α x ∈ C) :
    IsGenCycle WM C ↔ IsGenCycle M (lb '' C) :=
  gmse_gen_transfer WM M lb C (gmse_inj_transfer hA E hT hXY ha hb hmar hC) hαC
    (fun x hx => gmse_alpha_transfer hA E hT hXY ha hb hmar hC hx)
    (fun x hx y hy => gmse_sv_transfer hA E hT hXY ha hb hmar hC M WM .H
      (fun k h1 h2 => E.prim_sigma h1 h2) (gmse_word_sameV hA) hx hy)

lemma gmse_gen_dual (hαC : ∀ x ∈ C, (wordMap X).α x ∈ C) :
    IsGenCycle (wordMap X).dual C ↔ IsGenCycle M.dual (lb '' C) :=
  gmse_gen_transfer (wordMap X).dual M.dual lb C (gmse_inj_transfer hA E hT hXY ha hb hmar hC) hαC
    (fun x hx => gmse_alpha_transfer hA E hT hXY ha hb hmar hC hx)
    (fun x hx y hy => gmse_sv_transfer hA E hT hXY ha hb hmar hC M.dual (wordMap X).dual .C
      (fun k h1 h2 => E.dual_sigma h1 h2) (gmse_word_sameV_dual hA) hx hy)

lemma gmse_type_transfer (c : Burger) : CycType WT c C ↔ CycType (↑T : Set D) c (lb '' C) := by
  have key : ∀ x ∈ C, (lb x ∈ (↑T : Set D) ↔ x ∈ WT) := by
    intro x hx
    have := hC hx; simp only [mem_Icc] at this
    have hg := gmse_good_of (X := X) (a0 := a0) (b0 := b0) hmar (k := x) (by omega) (by omega)
    obtain ⟨hW, -, -⟩ := gmse_good_W E ha hb hg
    rw [Finset.mem_coe, gmsl_window_T E hW.1 hW.2, gmse_good_wT hA hXY hg]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩; rw [key x hx]; exact h x hx
  · intro h x hx; rw [← key x hx]; exact h _ ⟨x, hx, rfl⟩

lemma gmse_ends_of_simple (hLR : L ≤ R) (h : IsSimpleCycle WM WT Set.Finite C) :
    EqvGen (cutAdj WM WT C) L R := by
  obtain ⟨-, -, -, -, -, hout, -⟩ := h
  have tau := gmse_X_tau hA hXY hC hLR
  apply hout
  · intro hL
    apply Set.Iic_infinite L
    refine (show Set.Finite (cutComp WM WT C L) from hL).subset fun k hk => ?_
    have := tau k
    simp only [mem_Iic] at hk
    unfold gmse_tau at this
    rw [show max L (min R k) = L by omega] at this
    exact EqvGen.symm _ _ this
  · intro hR
    apply Set.Ici_infinite R
    refine (show Set.Finite (cutComp WM WT C R) from hR).subset fun k hk => ?_
    have := tau k
    simp only [mem_Ici] at hk
    unfold gmse_tau at this
    rw [show max L (min R k) = R by omega] at this
    exact EqvGen.symm _ _ this

lemma gmse_ends_of_cross (hLR : L ≤ R) (hX : gmse_Cross X) : EqvGen (cutAdj WM WT C) L R := by
  obtain ⟨m, o, hmo, hm, ho⟩ := hX L R
  have tau := gmse_X_tau hA hXY hC hLR
  have hp : FK.partner X (m - 1) = o - 1 := by
    unfold FK.partner; rw [sub_add_cancel, (mate_of_match hmo).1]
  have h1 := gmsl_cut_alpha hA (C := C) (a := m - 1) (fun h => by
    have := hC h; simp only [mem_Icc] at this; omega)
  rw [hp] at h1
  have h0 := tau (m - 1)
  have h2 := tau (o - 1)
  have := hmo.1
  unfold gmse_tau at h0 h2
  rw [show max L (min R (m - 1)) = L by omega] at h0
  rw [show max L (min R (o - 1)) = R by omega] at h2
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ h0) (EqvGen.trans _ _ _ h1 h2)

end Setup

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

/-- **Setup**: a finite `α`-closed edge set of the infinite word map is transported to Sheffield's
finite planar map of a closed window. -/
theorem gmse_inf_setup (hA : AllM X) (C : Set ℤ) (hfin : C.Finite)
    (hαC : ∀ x ∈ C, (wordMap X).α x ∈ C) :
    ∃ (n : ℕ) (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n)))
      (C' : Set (Fin (2 * n))),
      M.IsPlanar ∧ (∀ d ∈ (↑T : Set (Fin (2 * n))), M.α d ∈ (↑T : Set (Fin (2 * n)))) ∧
      (IsSimpleCycle WM WT Set.Finite C → IsSimpleCycle M (↑T : Set _) (rootBd r) C') ∧
      (gmse_Cross X →
        (IsSimpleCycle WM WT Set.Finite C ↔ IsSimpleCycle M (↑T : Set _) (rootBd r) C')) ∧
      (IsGenCycle WM C ↔ IsGenCycle M C') ∧ (IsGenCycle (wordMap X).dual C ↔ IsGenCycle M.dual C') ∧
      ∀ c, (CycType WT c C ↔ CycType (↑T : Set (Fin (2 * n))) c C') := by
  obtain ⟨u, hu⟩ := hfin.bddAbove
  obtain ⟨l, hl⟩ := hfin.bddBelow
  set L := l - 1 with hL
  set R := max u l + 1 with hR
  have hC : C ⊆ Icc (L + 1) (R - 1) := fun x hx => by
    have h1 := hu hx; have h2 := hl hx
    simp only [mem_Icc]; omega
  have hLR : L ≤ R := by omega
  set S := Finset.Icc L (R + 1)
  set hi := S.sup fun j => (mate X j - L).toNat
  set lo := S.sup fun j => (L - mate X j).toNat
  set a0 := L - lo - 1
  set b0 := R + 1 + hi + 1
  have hmar : ∀ j, L ≤ j → j ≤ R + 1 →
      (a0 + 1 ≤ j ∧ j ≤ b0 - 1) ∧ (a0 + 1 ≤ mate X j ∧ mate X j ≤ b0 - 1) := by
    intro j h1 h2
    have hj : j ∈ S := Finset.mem_Icc.2 ⟨h1, h2⟩
    have e1 : (mate X j - L).toNat ≤ hi := Finset.le_sup (f := fun j => (mate X j - L).toNat) hj
    have e2 : (L - mate X j).toNat ≤ lo := Finset.le_sup (f := fun j => (L - mate X j).toNat) hj
    omega
  have hab : a0 ≤ b0 := by omega
  obtain ⟨n, M, r, T, Tt, E, hT, ha, hb, hXY⟩ := gmse_closure X hab
  refine ⟨n, M, r, T, lab M Tt r (gmse_clA X a0 b0) '' C, E.planar, fun d hd => hT d hd,
    fun h => ?_, fun hX => ?_, gmse_gen_primal hA E hT hXY ha hb hmar hC hαC,
    gmse_gen_dual hA E hT hXY ha hb hmar hC hαC, gmse_type_transfer hA E hT hXY ha hb hmar hC⟩
  · exact (gmse_transfer hA E hT hXY ha hb hmar hC hLR
      (gmse_ends_of_simple hA E hT hXY ha hb hmar hC hLR h)).1 h
  · exact gmse_transfer hA E hT hXY ha hb hmar hC hLR
      (gmse_ends_of_cross hA E hT hXY ha hb hmar hC hLR hX)

/-- A bond-form simple cycle (with `Bd = Set.Finite`) of the word map is finite. -/
lemma gmse_simple_finite (hA : AllM X) {C : Set ℤ} (h : IsSimpleCycle WM WT Set.Finite C) :
    C.Finite := by
  obtain ⟨-, -, ⟨d0, hd0⟩, -, hin, -, hC⟩ := h
  have hfin : (cInside WM WT Set.Finite C).Finite :=
    (show Set.Finite (cutComp WM WT C d0) from hd0).subset fun d hd => hin d0 hd0 d hd
  refine (hfin.union (hfin.image (wordMap X).α)).subset fun d hd => ?_
  by_cases h : d ∈ cInside WM WT Set.Finite C
  · exact Or.inl h
  · have : (wordMap X).α d ∈ cInside WM WT Set.Finite C := by
      by_contra h'; exact h ((hC d hd).2 h')
    exact Or.inr ⟨_, this, gmsl_word_alpha_inv hA d⟩

/-- A genuine simple cycle is finite and `α`-closed. -/
lemma gmse_gen_finite {A : Type*} (N : CombMap A) (hinv : ∀ d, N.α (N.α d) = d) {C : Set A}
    (h : IsGenCycle N C) : C.Finite ∧ ∀ x ∈ C, N.α x ∈ C := by
  obtain ⟨n, hn, c, rfl, -⟩ := h
  refine ⟨Set.Finite.subset (((Set.finite_lt_nat n).image c).union
    ((Set.finite_lt_nat n).image (N.α ∘ c))) ?_, ?_⟩
  · rintro x ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro x ⟨i, hi, rfl | rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
    · exact ⟨i, hi, Or.inl (hinv _)⟩

/-- **Primal type, forward direction** (no extra hypothesis): for `C ⊆ S`, a bond-form simple
cycle of the infinite word map is a genuine simple cycle of its primal graph. -/
theorem gmse_inf_primal_fwd (hA : AllM X) {C : Set ℤ} (hC : CycType WT .C C)
    (h : IsSimpleCycle WM WT Set.Finite C) : IsGenCycle WM C := by
  obtain ⟨n, M, r, T, C', hM, hT, h1, -, h3, -, h5⟩ :=
    gmse_inf_setup hA C (gmse_simple_finite hA h) h.2.1
  exact h3.2 ((gmse_cycle_iff_primal M hM _ hT r C' ((h5 _).1 hC)).1 (h1 h))

/-- **Dual type, forward direction** (no extra hypothesis): for `C ⊆ S*`, a bond-form simple
cycle of the infinite word map is a genuine simple cycle of its dual graph. -/
theorem gmse_inf_dual_fwd (hA : AllM X) {C : Set ℤ} (hC : CycType WT .H C)
    (h : IsSimpleCycle WM WT Set.Finite C) : IsGenCycle (wordMap X).dual C := by
  obtain ⟨n, M, r, T, C', hM, hT, h1, -, -, h4, h5⟩ :=
    gmse_inf_setup hA C (gmse_simple_finite hA h) h.2.1
  exact h4.2 ((gmse_cycle_iff_dual M hM _ hT r C' ((h5 _).1 hC)).1 (h1 h))

/-- **Primal type**: under `gmse_Cross X` (a.s.), for `C ⊆ S` the bond-form simple cycles of the
infinite word map are exactly the genuine simple cycles of its primal graph. -/
theorem gmse_inf_primal (hA : AllM X) (hX : gmse_Cross X) {C : Set ℤ} (hC : CycType WT .C C) :
    IsSimpleCycle WM WT Set.Finite C ↔ IsGenCycle WM C := by
  refine ⟨gmse_inf_primal_fwd hA hC, fun h => ?_⟩
  obtain ⟨hfin, hαC⟩ := gmse_gen_finite WM (gmsl_word_alpha_inv hA) h
  obtain ⟨n, M, r, T, C', hM, hT, -, h2, h3, -, h5⟩ := gmse_inf_setup hA C hfin hαC
  exact (h2 hX).2 ((gmse_cycle_iff_primal M hM _ hT r C' ((h5 _).1 hC)).2 (h3.1 h))

/-- **Dual type**: under `gmse_Cross X` (a.s.), for `C ⊆ S*` the bond-form simple cycles of the
infinite word map are exactly the genuine simple cycles of its dual graph. -/
theorem gmse_inf_dual (hA : AllM X) (hX : gmse_Cross X) {C : Set ℤ} (hC : CycType WT .H C) :
    IsSimpleCycle WM WT Set.Finite C ↔ IsGenCycle (wordMap X).dual C := by
  refine ⟨gmse_inf_dual_fwd hA hC, fun h => ?_⟩
  obtain ⟨hfin, hαC⟩ := gmse_gen_finite (wordMap X).dual (gmsl_word_alpha_inv hA) h
  obtain ⟨n, M, r, T, C', hM, hT, -, h2, -, h4, h5⟩ := gmse_inf_setup hA C hfin hαC
  exact (h2 hX).2 ((gmse_cycle_iff_dual M hM _ hT r C' ((h5 _).1 hC)).2 (h4.1 h))

end MapLink
end GMS
