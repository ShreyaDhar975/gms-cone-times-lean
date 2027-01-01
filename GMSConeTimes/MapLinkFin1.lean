import GMSConeTimes.MapLinkDefs

/-!
# Finite volume, part 1: the labelling of a closed window by Sheffield's encoded map

Setting (`WinEnc`): `X : Seq`, a window `[a, b]` whose word `w = X(a) ⋯ X(b)` is closed
(`reduce w = ∅`), and a planar rooted map `(M, r)` with edge set `T` encoded by `w` in Sheffield's
sense (`CombMap.EncodesVia r T Tt w`, `Tt` the Mullin spanning tree; by
`Sheffield.encodes_existsUnique` such a map exists and is unique up to isomorphism).

**Labelling.** `lab k = tour_Tt^[k + 1 − a] r`: GMS's Q-edge `k ∈ [a − 1, b − 1]` is Sheffield's
dart (corner) visited by the Mullin tour at step `k + 1 − a`.

CONVENTION (index shift). GMS's triangle `t(k)` lies in the quadrilateral of the symbol `k + 1`,
while Sheffield's tour step `d_p → d_{p+1}` is governed by the symbol `p`. So Q-edge `k`
corresponds to the dart `d_{k+1−a}`, forced by the two conventions. In particular Sheffield's root
dart `r = d_0` is GMS's Q-edge `a − 1`, and `lab b = lab (a − 1) = r` (the tour is cyclic). The
possible reflection relative to the paper's figures (Sheffield, `DefsBlocksMaps.lean`,
`mullinWord` note) does not matter here: every statement below is combinatorial.

Main results:
* `gmsl_lab_tour`: `M.tour T (lab k) = lab (loopNext X k)` — GMS's `π` is the FK loop permutation.
* `gmsl_lab_alpha`: `M.α (lab k) = lab (partner X k)` — GMS's partner is the other triangle of the
  same quadrilateral (the edge involution).
* `gmsl_lab_mem_T`: `lab k ∈ T ↔ InS X (quadB X k)` — GMS's `InS` is membership in `S = T`.
* `gmsl_lab_flipped`: `FictB` quadrilaterals are exactly Sheffield's flipped (fictional) edges.
* `gmsl_lab_mem_Tt`: the Mullin tree is `btype = H`.
* `lab` is a bijection from `[a − 1, b − 1]` onto the darts.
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

/-- A closed window `[a, b]` of `X` encoding the rooted map `(M, r, T)` via the tree `Tt`. -/
structure WinEnc {D : Type*} [Fintype D] [DecidableEq D] (X : Seq) (a b : ℤ) (M : CombMap D)
    (r : D) (T Tt : Finset D) : Prop where
  planar : M.IsPlanar
  enc : M.EncodesVia r T Tt (segment X a b)

/-- The labelling of GMS Q-edges by darts: Q-edge `k` is the dart `d_{k+1−a}` of the tour. -/
def lab {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (Tt : Finset D) (r : D)
    (a k : ℤ) : D := (M.tour Tt)^[(k + 1 - a).toNat] r

lemma gmsl_mate_of_matched {X : Seq} {j l : ℤ} (h : Matched X j l) : mate X j = l := by
  unfold mate
  rw [PS.phi_eq_some_iff.2 h]
  rfl

section
variable {D : Type*} [Fintype D] [DecidableEq D] {X : Seq} {a b : ℤ} {M : CombMap D} {r : D}
  {T Tt : Finset D} (E : WinEnc X a b M r T Tt)
include E

lemma WinEnc.red : reduce (segment X a b) = Reduced.empty := E.enc.1
lemma WinEnc.tree : M.IsSpanningTree Tt := E.enc.2.1
lemma WinEnc.mw : M.mullinWord r Tt = resolveWord (segment X a b) := E.enc.2.2.1
lemma WinEnc.TT : ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt (segment X a b) d) := E.enc.2.2.2
lemma WinEnc.sf : SeqFacts M.α (fun n => (M.tour Tt)^[n] r) (Fintype.card D) :=
  tour_seqFacts M E.planar Tt E.tree r

lemma WinEnc.card : (Fintype.card D : ℤ) = b - a + 1 := by
  have h1 := stat_len M E.planar r Tt E.tree _ E.red E.mw
  rw [segment_length] at h1
  have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  omega

lemma WinEnc.get {x : ℕ} (hx : x < Fintype.card D) : (segment X a b)[x]? = some (X (a + x)) := by
  have hc := E.card
  have hlt : x < (b - a + 1).toNat := by omega
  rw [Sheffield.Proved.segment_eq_range, List.getElem?_map, List.getElem?_range hlt]
  rfl

lemma WinEnc.ptlt (x : ℕ) : pt M Tt r x < Fintype.card D := Sheffield.Proved.pt_lt M E.planar Tt E.tree r x

lemma WinEnc.ptpt {x : ℕ} (hx : x < Fintype.card D) : pt M Tt r (pt M Tt r x) = x :=
  Sheffield.Proved.pt_pt M E.planar Tt E.tree r hx

lemma WinEnc.pt_ne (x : ℕ) : pt M Tt r x ≠ x := partner_ne E.sf

lemma WinEnc.pt_spec (x : ℕ) :
    (M.tour Tt)^[pt M Tt r x] r = M.α ((M.tour Tt)^[x] r) := (partner_spec E.sf x).2

/-- Matches inside the window are Sheffield's matches of the Mullin word. -/
lemma WinEnc.isMatch {x : ℕ} (hx : x < Fintype.card D) (hlt : x < pt M Tt r x) :
    IsMatch X (a + x) (a + pt M Tt r x) := by
  have hc := E.card
  have hp := E.ptlt x
  have hpair : (x, pt M Tt r x) ∈ (matchRun (segment X a b)).pairs :=
    (stat_pairs M E.planar r Tt E.tree _ E.red E.mw x _).2 ⟨hp, hlt, rfl⟩
  refine (isMatch_iff_finMatch X (m' := a) (n' := b) (by omega) (by omega) (by omega)).2 ?_
  rw [show (a + (x : ℤ) - a).toNat = x by omega,
    show (a + ((pt M Tt r x : ℕ) : ℤ) - a).toNat = pt M Tt r x by omega]
  exact hpair

lemma WinEnc.matched {x : ℕ} (hx : x < Fintype.card D) :
    Matched X (a + x) (a + pt M Tt r x) := by
  rcases Nat.lt_or_gt_of_ne (E.pt_ne x) with h | h
  · right
    have := E.isMatch (E.ptlt x) (by rw [E.ptpt hx]; exact h)
    rwa [E.ptpt hx] at this
  · exact Or.inl (E.isMatch hx h)

lemma WinEnc.mate_eq {x : ℕ} (hx : x < Fintype.card D) :
    mate X (a + x) = a + pt M Tt r x := gmsl_mate_of_matched (E.matched hx)

lemma WinEnc.ofIcc {j : ℤ} (h1 : a ≤ j) (h2 : j ≤ b) :
    ∃ x : ℕ, x < Fintype.card D ∧ j = a + x := by
  have hc := E.card
  exact ⟨(j - a).toNat, by omega, by omega⟩

lemma WinEnc.mate_mem {j : ℤ} (h1 : a ≤ j) (h2 : j ≤ b) : a ≤ mate X j ∧ mate X j ≤ b := by
  have hc := E.card
  obtain ⟨x, hx, rfl⟩ := E.ofIcc h1 h2
  rw [E.mate_eq hx]
  have := E.ptlt x
  omega

lemma WinEnc.matched_of_mem {j l : ℤ} (h1 : a ≤ j) (h2 : j ≤ b) (h : Matched X j l) :
    a ≤ l ∧ l ≤ b := by
  rw [← gmsl_mate_of_matched h]; exact E.mate_mem h1 h2

/-- Matches do not cross the boundary of a closed window. -/
lemma WinEnc.mate_out {j : ℤ} (hj : ¬ (a ≤ j ∧ j ≤ b)) : ¬ (a ≤ mate X j ∧ mate X j ≤ b) := by
  intro hm
  by_cases hp : ∃ n, Matched X j n
  · obtain ⟨n, hn⟩ := hp
    rw [gmsl_mate_of_matched hn] at hm
    have hn' : Matched X n j := hn.symm
    exact hj (E.matched_of_mem hm.1 hm.2 hn')
  · have : mate X j = j := by
      unfold mate phi
      rw [dif_neg hp]; rfl
    rw [this] at hm; exact hj hm

lemma WinEnc.flex_iff {x : ℕ} (hx : x < Fintype.card D) :
    X (a + x) = .flex ↔ (segment X a b)[x]? = some .flex := by
  rw [E.get hx]; simp

lemma WinEnc.burger_iff {x : ℕ} (hx : x < Fintype.card D) (c : Burger) :
    X (a + x) = .burger c ↔ x < pt M Tt r x ∧ tyAt M Tt r x = c := by
  rw [← stat_wb M E.planar r Tt E.tree _ E.red E.mw x hx c, E.get hx]; simp

lemma WinEnc.fictB_iff {x : ℕ} (hx : x < Fintype.card D) :
    FictB X (a + x) ↔ (segment X a b)[pt M Tt r x]? = some .flex := by
  rw [← E.flex_iff (E.ptlt x), ← E.mate_eq hx]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨tyAt M Tt r x, (E.burger_iff hx _).2 ⟨?_, rfl⟩⟩, h⟩
    have h2 := stat_wF M E.planar r Tt E.tree _ E.red E.mw _ (E.ptlt x)
      ((E.flex_iff (E.ptlt x)).1 (by rw [E.mate_eq hx] at h; exact h))
    rwa [E.ptpt hx] at h2

lemma WinEnc.lab_nat (n : ℕ) : lab M Tt r a (a - 1 + n) = (M.tour Tt)^[n] r := by
  unfold lab
  rw [show (a - 1 + (n : ℤ) + 1 - a).toNat = n by omega]

lemma WinEnc.lab_root : lab M Tt r a (a - 1) = r := by
  have := E.lab_nat 0; simpa using this

lemma WinEnc.lab_b : lab M Tt r a b = r := by
  have hc := E.card
  have h := E.lab_nat (Fintype.card D)
  rw [show a - 1 + ((Fintype.card D : ℕ) : ℤ) = b by omega] at h
  rw [h]
  have := E.sf.per 0
  simpa using this

/-- Writing `k ∈ [a − 1, b − 1]` as `a − 1 + x`. -/
lemma WinEnc.ofW {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    ∃ x : ℕ, x < Fintype.card D ∧ k = a - 1 + x := by
  have hc := E.card
  exact ⟨(k + 1 - a).toNat, by omega, by omega⟩

/-- **The FK loop permutation.** GMS's `π = loopNext` is Sheffield's tour of `(M, T)`. -/
theorem gmsl_lab_tour {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.tour T (lab M Tt r a k) = lab M Tt r a (loopNext X k) := by
  obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
  rw [E.lab_nat, enc_tour M E.planar r Tt E.tree _ E.red E.mw T E.TT x hx]
  have hk : a - 1 + (x : ℤ) + 1 = a + x := by ring
  have hcond : (X (a - 1 + x + 1) = .flex ∨ FictB X (a - 1 + x + 1)) ↔
      ((segment X a b)[x]? = some .flex ∨ (segment X a b)[pt M Tt r x]? = some .flex) := by
    rw [hk, E.flex_iff hx, E.fictB_iff hx]
  unfold fstep loopNext
  rw [if_pos hx]
  by_cases hc : (segment X a b)[x]? = some .flex ∨ (segment X a b)[pt M Tt r x]? = some .flex
  · rw [if_pos hc, if_pos (hcond.2 hc), hk, E.mate_eq hx]
    rw [show a + ((pt M Tt r x : ℕ) : ℤ) = a - 1 + ((pt M Tt r x + 1 : ℕ) : ℤ) by push_cast; ring,
      E.lab_nat]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.1 h)),
      show a - 1 + (x : ℤ) + 1 = a - 1 + ((x + 1 : ℕ) : ℤ) by push_cast; ring, E.lab_nat]

/-- **The quadrilaterals.** GMS's partner triangle is across the diagonal: `α`. -/
theorem gmsl_lab_alpha {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.α (lab M Tt r a k) = lab M Tt r a (partner X k) := by
  obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
  unfold FK.partner
  rw [show a - 1 + (x : ℤ) + 1 = a + x by ring, E.mate_eq hx,
    show a + ((pt M Tt r x : ℕ) : ℤ) - 1 = a - 1 + ((pt M Tt r x : ℕ) : ℤ) by ring, E.lab_nat,
    E.lab_nat, E.pt_spec]

lemma WinEnc.quad_cases {x : ℕ} (hx : x < Fintype.card D) :
    (x < pt M Tt r x ∧ quadB X (a + x - 1) = a + x ∧ X (a + x) = .burger (tyAt M Tt r x) ∧
        mate X (a + x) = a + pt M Tt r x) ∨
      (pt M Tt r x < x ∧ quadB X (a + x - 1) = a + pt M Tt r x ∧
        X (a + pt M Tt r x) = .burger (tyAt M Tt r x) ∧ mate X (a + pt M Tt r x) = a + x) := by
  have hp := E.ptlt x
  rcases Nat.lt_or_gt_of_ne (E.pt_ne x) with h | h
  · right
    have hb : X (a + pt M Tt r x) = .burger (tyAt M Tt r x) := by
      rw [E.burger_iff hp, E.ptpt hx, tyAt_pt M E.planar Tt E.tree r x]; exact ⟨h, rfl⟩
    have hnb : ¬ ∃ c, X (a + x) = .burger c := by
      rintro ⟨c, hc⟩; have := ((E.burger_iff hx c).1 hc).1; omega
    refine ⟨h, ?_, hb, by rw [E.mate_eq hp, E.ptpt hx]⟩
    unfold quadB
    rw [show a + (x : ℤ) - 1 + 1 = a + x by ring, if_neg hnb, E.mate_eq hx]
  · left
    have hb : X (a + x) = .burger (tyAt M Tt r x) := (E.burger_iff hx _).2 ⟨h, rfl⟩
    refine ⟨h, ?_, hb, E.mate_eq hx⟩
    unfold quadB
    rw [show a + (x : ℤ) - 1 + 1 = a + x by ring, if_pos ⟨_, hb⟩]

lemma WinEnc.flipped_iff {x : ℕ} (hx : x < Fintype.card D) :
    M.flippedAt r Tt (segment X a b) ((M.tour Tt)^[x] r) ↔
      X (a + x) = .flex ∨ X (a + pt M Tt r x) = .flex := by
  rw [stat_flipped M E.planar r Tt E.tree _ E.red E.mw x hx, E.flex_iff hx,
    E.flex_iff (E.ptlt x)]

/-- **Fictional quadrilaterals** are Sheffield's flipped edges. -/
theorem gmsl_lab_flipped {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    M.flippedAt r Tt (segment X a b) (lab M Tt r a k) ↔ FictB X (quadB X k) := by
  obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
  rw [E.lab_nat, E.flipped_iff hx]
  have e : a - 1 + (x : ℤ) = a + x - 1 := by ring
  rw [e]
  rcases E.quad_cases hx with ⟨-, hq, hb, hm⟩ | ⟨-, hq, hb, hm⟩
  · rw [hq]
    constructor
    · rintro (h | h)
      · rw [hb] at h; simp at h
      · exact ⟨⟨_, hb⟩, by rw [hm]; exact h⟩
    · exact fun h => Or.inr (by rw [← hm]; exact h.2)
  · rw [hq]
    constructor
    · rintro (h | h)
      · exact ⟨⟨_, hb⟩, by rw [hm]; exact h⟩
      · rw [hb] at h; simp at h
    · exact fun h => Or.inl (by rw [← hm]; exact h.2)

/-- The Mullin spanning tree consists of the `H`-quadrilaterals. -/
theorem gmsl_lab_mem_Tt {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    lab M Tt r a k ∈ Tt ↔ btype X (quadB X k) = .H := by
  obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
  rw [E.lab_nat, ← tyAt_eq_H, show a - 1 + (x : ℤ) = a + x - 1 by ring]
  rcases E.quad_cases hx with ⟨-, hq, hb, -⟩ | ⟨-, hq, hb, -⟩ <;> rw [hq, btype_eq hb]

/-- **The FK configuration.** GMS's `InS` is membership in `T` (= the paper's `S`). -/
theorem gmsl_lab_mem_T {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    lab M Tt r a k ∈ T ↔ InS X (quadB X k) := by
  rw [E.TT, gmsl_lab_mem_Tt E h1 h2, gmsl_lab_flipped E h1 h2]
  unfold InS FictB
  have hb : ∃ c, X (quadB X k) = .burger c := by
    obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
    rw [show a - 1 + (x : ℤ) = a + x - 1 by ring]
    rcases E.quad_cases hx with ⟨-, hq, hb, -⟩ | ⟨-, hq, hb, -⟩ <;> exact ⟨_, by rw [hq]; exact hb⟩
  obtain ⟨c, hc⟩ := hb
  rw [btype_eq hc]
  cases c <;> simp [hc]

lemma gmsl_lab_inj {k k' : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) (h1' : a - 1 ≤ k')
    (h2' : k' ≤ b - 1) (h : lab M Tt r a k = lab M Tt r a k') : k = k' := by
  obtain ⟨x, hx, rfl⟩ := E.ofW h1 h2
  obtain ⟨y, hy, rfl⟩ := E.ofW h1' h2'
  rw [E.lab_nat, E.lab_nat] at h
  have := E.sf.inj x y hx hy h
  rw [this]

lemma gmsl_lab_surj (d : D) : ∃ k, (a - 1 ≤ k ∧ k ≤ b - 1) ∧ lab M Tt r a k = d := by
  have hc := E.card
  obtain ⟨x, hx, hd⟩ := E.sf.surj d
  exact ⟨a - 1 + x, ⟨by omega, by omega⟩, by rw [E.lab_nat]; exact hd⟩

/-- `lab` is a bijection from the Q-edges `[a − 1, b − 1]` of the window onto the darts. -/
theorem gmsl_lab_bijOn : BijOn (lab M Tt r a) (Icc (a - 1) (b - 1)) univ :=
  ⟨fun _ _ => trivial, fun k hk k' hk' h => gmsl_lab_inj E hk.1 hk.2 hk'.1 hk'.2 h,
    fun d _ => by obtain ⟨k, hk, h⟩ := gmsl_lab_surj E d; exact ⟨k, hk, h⟩⟩

end

end MapLink
end GMS
