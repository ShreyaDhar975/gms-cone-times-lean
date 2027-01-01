import GMSConeTimes.MapLinkFin1

/-!
# Finite volume, part 2: loops, complementary components and surrounding

Setting `WinEnc X a b M r T Tt` as in `MapLinkFin1`, and a set of Q-edges `ℓ ⊆ [a, b − 1]`
(a GMS loop strictly inside the window; the root Q-edge `a − 1 ≡ b` is excluded). Write
`L = lab '' ℓ` (a set of darts of the finite map) and use the rooted notion of boundedness
`rootBd r U = (r ∉ U)`.

Main results (GMS objects on `ℤ` = intrinsic objects of Sheffield's finite map):
* `gmsl_loop_image`, `gmsl_loop_of_orbit`: GMS loops inside the window correspond exactly to the
  tour cycles (FK loops) of `(M, T)` not through the root dart.
* `gmsl_comp_finite_iff`, `gmsl_comp_inner`: a complementary component of `ℓ` is finite iff the
  corresponding component of the triangle graph of `M` off `L` does not contain the root, and
  then it is mapped onto it by `lab`.
* `gmsl_bddComp`, `gmsl_bddComp'`, `gmsl_bdryLen`, `gmsl_primal_iff`, `gmsl_surrPrimal_iff`,
  `gmsl_Minf_image`, `gmsl_Mins_image`, `gmsl_ncard_Minf`, `gmsl_ncard_Mins`: the bounded
  components, boundary lengths, cluster types, surrounding relation, `M^∞` and `M^in`.

The unbounded side: the GMS components of `a − 1` and of `b` are infinite (`gmsl_comp_b_infinite`,
`gmsl_comp_am1_infinite`) whatever `X` is outside the window, since no match crosses a closed
window. No assumption on `X` outside `[a, b]` is needed.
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

section
variable {D : Type*} [Fintype D] [DecidableEq D] {X : Seq} {a b : ℤ} {M : CombMap D} {r : D}
  {T Tt : Finset D} (E : WinEnc X a b M r T Tt)
include E

lemma WinEnc.loopNext_mem {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    a ≤ loopNext X k ∧ loopNext X k ≤ b := by
  have := E.mate_mem (j := k + 1) (by omega) (by omega)
  unfold loopNext; split_ifs <;> omega

lemma WinEnc.partner_mem {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    a - 1 ≤ FK.partner X k ∧ FK.partner X k ≤ b - 1 := by
  have := E.mate_mem (j := k + 1) (by omega) (by omega)
  unfold FK.partner; omega

lemma WinEnc.partner_out {k : ℤ} (hk : ¬ (a - 1 ≤ k ∧ k ≤ b - 1)) :
    ¬ (a - 1 ≤ FK.partner X k ∧ FK.partner X k ≤ b - 1) := by
  have := E.mate_out (j := k + 1) (by omega)
  unfold FK.partner; omega

lemma WinEnc.loopNext_out {k : ℤ} (hk : ¬ (a - 1 ≤ k ∧ k ≤ b - 1))
    (hv : a - 1 ≤ loopNext X k ∧ loopNext X k ≤ b - 1) : loopNext X k = a - 1 := by
  have := E.mate_out (j := k + 1) (by omega)
  unfold loopNext at *; split_ifs at * <;> omega

/-- Outside a closed window, consecutive Q-edges are connected off any `ℓ ⊆ [a, b − 1]`. -/
lemma WinEnc.out_step {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (hk : b ≤ k ∨ k + 1 ≤ a - 1) :
    Relation.EqvGen (cAdj X ℓ) k (k + 1) := by
  have hnot : ∀ j, (j < a ∨ b ≤ j) → j ∉ ℓ := fun j hj hm => by
    have := hℓ hm; simp only [mem_Icc] at this; omega
  have hk0 : k ∉ ℓ := hnot k (by omega)
  have hk1 : k + 1 ∉ ℓ := hnot (k + 1) (by omega)
  have hout : ¬ (a ≤ k + 1 ∧ k + 1 ≤ b) := by omega
  by_cases hc : X (k + 1) = .flex ∨ FictB X (k + 1)
  · by_cases hp : ∃ n, Matched X (k + 1) n
    · obtain ⟨n, hn⟩ := hp
      have hmo := E.mate_out hout
      rw [gmsl_mate_of_matched hn] at hmo
      have hn1 : n - 1 ∉ ℓ := hnot _ (by omega)
      have hpart : FK.partner X k = n - 1 := by unfold FK.partner; rw [gmsl_mate_of_matched hn]
      have hnext : loopNext X (n - 1) = k + 1 := by
        rcases hc with hF | hF
        · have hm : IsMatch X n (k + 1) :=
            matched_order (fun c h => by rw [hF] at h; simp at h) hn
          exact loopNext_m hm hF
        · obtain ⟨⟨c, hc⟩, hF2⟩ := hF
          have hm : IsMatch X (k + 1) n := matched_burger hc hn
          rw [(mate_of_match hm).1] at hF2
          exact loopNext_o hm hF2
      exact eT (eR ⟨hk0, hn1, Or.inr hpart.symm⟩) (eR ⟨hn1, hk1, Or.inl hnext.symm⟩)
    · have hm : mate X (k + 1) = k + 1 := by unfold mate phi; rw [dif_neg hp]; rfl
      exact eR ⟨hk0, hk1, Or.inl (by unfold loopNext; rw [if_pos hc, hm])⟩
  · exact eR ⟨hk0, hk1, Or.inl (by unfold loopNext; rw [if_neg hc])⟩

omit E in
lemma gmsl_comp_eq {ℓ : Set ℤ} {u v : ℤ} (h : Relation.EqvGen (cAdj X ℓ) u v) :
    comp X ℓ u = comp X ℓ v := by
  ext w; exact ⟨fun hw => eT (eS h) hw, fun hw => eT h hw⟩

lemma WinEnc.mem_comp_b {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) (n : ℕ) : b + n ∈ comp X ℓ b := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.EqvGen.refl b
  | succ n ih =>
    have := E.out_step hℓ (k := b + n) (Or.inl (by omega))
    rw [show b + ((n + 1 : ℕ) : ℤ) = b + n + 1 by push_cast; ring]
    exact eT ih this

lemma WinEnc.mem_comp_am1 {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) (n : ℕ) :
    a - 1 - n ∈ comp X ℓ (a - 1) := by
  induction n with
  | zero => simp only [Nat.cast_zero, sub_zero]; exact Relation.EqvGen.refl (a - 1)
  | succ n ih =>
    have := E.out_step hℓ (k := a - 1 - (n + 1 : ℕ)) (Or.inr (by omega))
    rw [show a - 1 - ((n + 1 : ℕ) : ℤ) + 1 = a - 1 - n by push_cast; ring] at this
    exact eT ih (eS this)

theorem gmsl_comp_b_infinite {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) : (comp X ℓ b).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => b + n)
    (fun x y h => by simpa using h) (E.mem_comp_b hℓ)

theorem gmsl_comp_am1_infinite {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    (comp X ℓ (a - 1)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a - 1 - n)
    (fun x y h => by simpa using h) (E.mem_comp_am1 hℓ)

/-- Q-edges outside the window lie in an infinite component. -/
theorem gmsl_comp_out {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ}
    (hk : ¬ (a - 1 ≤ k ∧ k ≤ b - 1)) : (comp X ℓ k).Infinite := by
  rcases not_and_or.1 hk with h | h
  · have := E.mem_comp_am1 hℓ (a - 1 - k).toNat
    rw [show a - 1 - ((a - 1 - k).toNat : ℤ) = k by omega] at this
    rw [← gmsl_comp_eq this]; exact gmsl_comp_am1_infinite E hℓ
  · have := E.mem_comp_b hℓ (k - b).toNat
    rw [show b + ((k - b).toNat : ℤ) = k by omega] at this
    rw [← gmsl_comp_eq this]; exact gmsl_comp_b_infinite E hℓ

/-! ### The two maps between Q-edges and darts -/

/-- Q-edges to darts, sending everything outside the window to the root dart. -/
def fOut (M : CombMap D) (Tt : Finset D) (r : D) (a b k : ℤ) : D :=
  if a - 1 ≤ k ∧ k ≤ b - 1 then lab M Tt r a k else r

/-- Darts to Q-edges of the window (inverse of `lab`). -/
def WinEnc.g (d : D) : ℤ := (gmsl_lab_surj E d).choose

lemma WinEnc.g_mem (d : D) : a - 1 ≤ E.g d ∧ E.g d ≤ b - 1 := (gmsl_lab_surj E d).choose_spec.1
lemma WinEnc.lab_g (d : D) : lab M Tt r a (E.g d) = d := (gmsl_lab_surj E d).choose_spec.2
lemma WinEnc.g_lab {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) : E.g (lab M Tt r a k) = k :=
  gmsl_lab_inj E (E.g_mem _).1 (E.g_mem _).2 h1 h2 (E.lab_g _)
lemma WinEnc.g_root : E.g r = a - 1 := by
  have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have hc := E.card
  have := E.g_lab (k := a - 1) le_rfl (by omega)
  rwa [E.lab_root] at this

lemma WinEnc.mem_L_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {j : ℤ} (h1 : a - 1 ≤ j)
    (h2 : j ≤ b - 1) : lab M Tt r a j ∈ lab M Tt r a '' ℓ ↔ j ∈ ℓ := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hℓ hi; simp only [mem_Icc] at this
    rwa [gmsl_lab_inj E (by omega) this.2 h1 h2 he] at hi
  · exact fun h => ⟨j, h, rfl⟩

lemma WinEnc.root_notin {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) : r ∉ lab M Tt r a '' ℓ := by
  have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have := E.card
  have h := E.mem_L_iff hℓ (j := a - 1) le_rfl (by omega)
  rw [E.lab_root] at h
  rw [h]
  intro h; have := hℓ h; simp at this

lemma WinEnc.fOut_notin {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {u : ℤ} (hu : u ∉ ℓ) :
    fOut M Tt r a b u ∉ lab M Tt r a '' ℓ := by
  unfold fOut
  split_ifs with h
  · rwa [E.mem_L_iff hℓ h.1 h.2]
  · exact E.root_notin hℓ

lemma WinEnc.tour_eq {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) :
    mTour M (↑T : Set D) (lab M Tt r a k) = lab M Tt r a (loopNext X k) := by
  rw [gmsl_mTour_coe, gmsl_lab_tour E h1 h2]

lemma WinEnc.fwd {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {u v : ℤ} (h : cAdj X ℓ u v) :
    Relation.EqvGen (tAdj M (↑T : Set D) (lab M Tt r a '' ℓ)) (fOut M Tt r a b u)
      (fOut M Tt r a b v) := by
  obtain ⟨hu, hv, hr⟩ := h
  have nu := E.fOut_notin hℓ hu
  have nv := E.fOut_notin hℓ hv
  by_cases hU : a - 1 ≤ u ∧ u ≤ b - 1
  · rcases hr with rfl | rfl
    · refine Relation.EqvGen.rel _ _ ⟨nu, nv, Or.inl ?_⟩
      have hm := E.loopNext_mem hU.1 hU.2
      unfold fOut at *
      rw [if_pos hU, E.tour_eq hU.1 hU.2]
      split_ifs with hV
      · rfl
      · rw [show loopNext X u = b by omega, E.lab_b]
    · refine Relation.EqvGen.rel _ _ ⟨nu, nv, Or.inr ?_⟩
      have hm := E.partner_mem hU.1 hU.2
      unfold fOut at *
      rw [if_pos hU, if_pos hm, gmsl_lab_alpha E hU.1 hU.2]
  · have hfu : fOut M Tt r a b u = r := by unfold fOut; rw [if_neg hU]
    by_cases hV : a - 1 ≤ v ∧ v ≤ b - 1
    · rcases hr with rfl | rfl
      · have := E.loopNext_out hU hV
        have hfv : fOut M Tt r a b (loopNext X u) = r := by
          unfold fOut; rw [if_pos hV, this, E.lab_root]
        rw [hfu, hfv]; exact Relation.EqvGen.refl _
      · exact absurd hV (E.partner_out hU)
    · have hfv : fOut M Tt r a b v = r := by unfold fOut; rw [if_neg hV]
      rw [hfu, hfv]; exact Relation.EqvGen.refl _

lemma WinEnc.fwd_eqv {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {u v : ℤ}
    (h : Relation.EqvGen (cAdj X ℓ) u v) :
    Relation.EqvGen (tAdj M (↑T : Set D) (lab M Tt r a '' ℓ)) (fOut M Tt r a b u)
      (fOut M Tt r a b v) :=
  eqvGen_map' (fOut M Tt r a b) (fun _ _ h => E.fwd hℓ h) h

lemma WinEnc.bwd {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {d d' : D}
    (h : tAdj M (↑T : Set D) (lab M Tt r a '' ℓ) d d')
    (hd : ¬ Relation.EqvGen (tAdj M (↑T : Set D) (lab M Tt r a '' ℓ)) d r) :
    Relation.EqvGen (cAdj X ℓ) (E.g d) (E.g d') := by
  obtain ⟨hdL, hd'L, hr⟩ := h
  have hg := E.g_mem d
  have ngd : E.g d ∉ ℓ := fun hm => hdL ⟨_, hm, E.lab_g d⟩
  have ngd' : E.g d' ∉ ℓ := fun hm => hd'L ⟨_, hm, E.lab_g d'⟩
  rcases hr with rfl | rfl
  · have hm := E.loopNext_mem hg.1 hg.2
    have hT := E.tour_eq hg.1 hg.2
    rw [E.lab_g] at hT
    by_cases hb : loopNext X (E.g d) = b
    · exfalso; apply hd
      refine Relation.EqvGen.rel _ _ ⟨hdL, E.root_notin hℓ, Or.inl ?_⟩
      rw [hT, hb, E.lab_b]
    · have hW : a - 1 ≤ loopNext X (E.g d) ∧ loopNext X (E.g d) ≤ b - 1 := by omega
      have : E.g (mTour M (↑T : Set D) d) = loopNext X (E.g d) := by
        rw [hT, E.g_lab hW.1 hW.2]
      exact eR ⟨ngd, ngd', Or.inl this⟩
  · have hm := E.partner_mem hg.1 hg.2
    have : E.g (M.α d) = FK.partner X (E.g d) := by
      conv_lhs => rw [← E.lab_g d]
      rw [gmsl_lab_alpha E hg.1 hg.2, E.g_lab hm.1 hm.2]
    exact eR ⟨ngd, ngd', Or.inr this⟩

lemma WinEnc.bwd_eqv {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {d d' : D}
    (h : Relation.EqvGen (tAdj M (↑T : Set D) (lab M Tt r a '' ℓ)) d d') :
    ¬ Relation.EqvGen (tAdj M (↑T : Set D) (lab M Tt r a '' ℓ)) d r →
      Relation.EqvGen (cAdj X ℓ) (E.g d) (E.g d') := by
  induction h with
  | rel x y hxy => exact fun hx => E.bwd hℓ hxy hx
  | refl x => exact fun _ => Relation.EqvGen.refl _
  | symm x y hxy ih =>
    intro hy
    have hx : ¬ Relation.EqvGen _ x r := fun hx =>
      hy (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx)
    exact Relation.EqvGen.symm _ _ (ih hx)
  | trans x y z hxy hyz ih1 ih2 =>
    intro hx
    have hy : ¬ Relation.EqvGen _ y r := fun hy => hx (Relation.EqvGen.trans _ _ _ hxy hy)
    exact eT (ih1 hx) (ih2 hy)

lemma WinEnc.inv_step {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {d d' : D}
    (h : tAdj M (↑T : Set D) (lab M Tt r a '' ℓ) d d') :
    (comp X ℓ (E.g d)).Infinite ↔ (comp X ℓ (E.g d')).Infinite := by
  obtain ⟨hdL, hd'L, hr⟩ := h
  have hg := E.g_mem d
  have ngd : E.g d ∉ ℓ := fun hm => hdL ⟨_, hm, E.lab_g d⟩
  have ngd' : E.g d' ∉ ℓ := fun hm => hd'L ⟨_, hm, E.lab_g d'⟩
  rcases hr with rfl | rfl
  · have hm := E.loopNext_mem hg.1 hg.2
    have hT := E.tour_eq hg.1 hg.2
    rw [E.lab_g] at hT
    by_cases hb : loopNext X (E.g d) = b
    · have hr : mTour M (↑T : Set D) d = r := by rw [hT, hb, E.lab_b]
      rw [hr, E.g_root]
      have hnb : b ∉ ℓ := fun h => by have := hℓ h; simp at this
      have hc : comp X ℓ (E.g d) = comp X ℓ b := gmsl_comp_eq (eR ⟨ngd, hnb, Or.inl hb.symm⟩)
      rw [hc]
      exact ⟨fun _ => gmsl_comp_am1_infinite E hℓ, fun _ => gmsl_comp_b_infinite E hℓ⟩
    · have hW : a - 1 ≤ loopNext X (E.g d) ∧ loopNext X (E.g d) ≤ b - 1 := by omega
      have : E.g (mTour M (↑T : Set D) d) = loopNext X (E.g d) := by
        rw [hT, E.g_lab hW.1 hW.2]
      rw [gmsl_comp_eq (eR ⟨ngd, ngd', Or.inl this⟩)]
  · have hm := E.partner_mem hg.1 hg.2
    have : E.g (M.α d) = FK.partner X (E.g d) := by
      conv_lhs => rw [← E.lab_g d]
      rw [gmsl_lab_alpha E hg.1 hg.2, E.g_lab hm.1 hm.2]
    rw [gmsl_comp_eq (eR ⟨ngd, ngd', Or.inr this⟩)]

/-- Notation-free abbreviation of the rooted component. -/
abbrev mC (E : WinEnc X a b M r T Tt) (ℓ : Set ℤ) (k : ℤ) : Set D :=
  mComp M (↑T : Set D) (lab M Tt r a '' ℓ) (lab M Tt r a k)

/-- A component containing the root is the unbounded one. -/
theorem gmsl_comp_root {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) (hr : r ∈ mC E ℓ k) : (comp X ℓ k).Infinite := by
  have := eqvGen_invariant (fun d => (comp X ℓ (E.g d)).Infinite)
    (fun _ _ h => E.inv_step hℓ h) hr
  rw [E.g_lab h1 h2, E.g_root] at this
  exact this.2 (gmsl_comp_am1_infinite E hℓ)

/-- **Inner components.** A component not containing the root lies in the window and is
mapped by `lab` onto the map component. -/
theorem gmsl_comp_inner {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) (hr : r ∉ mC E ℓ k) :
    comp X ℓ k ⊆ Icc a (b - 1) ∧ lab M Tt r a '' comp X ℓ k = mC E ℓ k := by
  have hfk : fOut M Tt r a b k = lab M Tt r a k := by unfold fOut; rw [if_pos ⟨h1, h2⟩]
  have hsub : ∀ k' ∈ comp X ℓ k, (a ≤ k' ∧ k' ≤ b - 1) ∧
      fOut M Tt r a b k' = lab M Tt r a k' := by
    intro k' hk'
    have := E.fwd_eqv hℓ hk'
    rw [hfk] at this
    by_cases hW : a - 1 ≤ k' ∧ k' ≤ b - 1
    · have hf : fOut M Tt r a b k' = lab M Tt r a k' := by unfold fOut; rw [if_pos hW]
      refine ⟨⟨?_, hW.2⟩, hf⟩
      by_contra hlt
      have he : k' = a - 1 := by omega
      rw [hf, he, E.lab_root] at this
      exact hr this
    · have hf : fOut M Tt r a b k' = r := by unfold fOut; rw [if_neg hW]
      rw [hf] at this; exact absurd this hr
  refine ⟨fun k' hk' => ⟨(hsub k' hk').1.1, (hsub k' hk').1.2⟩, ?_⟩
  ext d
  constructor
  · rintro ⟨k', hk', rfl⟩
    have := E.fwd_eqv hℓ hk'
    rwa [hfk, (hsub k' hk').2] at this
  · intro hd
    have := E.bwd_eqv hℓ hd hr
    rw [E.g_lab h1 h2] at this
    exact ⟨_, this, E.lab_g d⟩

/-- **Bounded components**: a complementary component of a loop inside the window is finite iff
the corresponding map component is disconnected from the root. -/
theorem gmsl_comp_finite_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) : (comp X ℓ k).Finite ↔ rootBd r (mC E ℓ k) := by
  constructor
  · intro hf hr; exact gmsl_comp_root E hℓ h1 h2 hr hf
  · intro hr; exact (Set.finite_Icc a (b - 1)).subset (gmsl_comp_inner E hℓ h1 h2 hr).1

/-! ### Transport of the objects of `MapDefs` -/

lemma WinEnc.image_eq {S : Set ℤ} {S' : Set D} (hS : S ⊆ Icc (a - 1) (b - 1))
    (h : ∀ k, a - 1 ≤ k → k ≤ b - 1 → (k ∈ S ↔ lab M Tt r a k ∈ S')) :
    lab M Tt r a '' S = S' := by
  ext d
  constructor
  · rintro ⟨k, hk, rfl⟩; have := hS hk; exact (h k this.1 this.2).1 hk
  · intro hd
    have hg := E.g_mem d
    exact ⟨E.g d, (h _ hg.1 hg.2).2 (by rw [E.lab_g]; exact hd), E.lab_g d⟩

lemma WinEnc.notL_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) : lab M Tt r a k ∉ lab M Tt r a '' ℓ ↔ k ∉ ℓ :=
  not_congr (E.mem_L_iff hℓ h1 h2)

/-- Bounded complementary components of `ℓ` are bounded map components of `lab '' ℓ`. -/
theorem gmsl_bddComp {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {U : Set ℤ} (hU : IsBddComp X ℓ U) :
    U ⊆ Icc a (b - 1) ∧ IsMBdd M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) (lab M Tt r a '' U) := by
  obtain ⟨k, hk, rfl, hfin⟩ := hU
  have hW : a - 1 ≤ k ∧ k ≤ b - 1 := by
    by_contra h; exact gmsl_comp_out E hℓ h hfin
  have hr := (gmsl_comp_finite_iff E hℓ hW.1 hW.2).1 hfin
  obtain ⟨hs, he⟩ := gmsl_comp_inner E hℓ hW.1 hW.2 hr
  refine ⟨hs, lab M Tt r a k, (E.notL_iff hℓ hW.1 hW.2).2 hk, he, ?_⟩
  rw [he]; exact hr

/-- Conversely, every bounded map component is the image of a bounded GMS component. -/
theorem gmsl_bddComp' {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {V : Set D}
    (hV : IsMBdd M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) V) :
    ∃ U, IsBddComp X ℓ U ∧ lab M Tt r a '' U = V := by
  obtain ⟨d, hd, rfl, hr⟩ := hV
  have hg := E.g_mem d
  have hr' : r ∉ mC E ℓ (E.g d) := by unfold mC; rw [E.lab_g]; exact hr
  have hk : E.g d ∉ ℓ := (E.notL_iff hℓ hg.1 hg.2).1 (by rw [E.lab_g]; exact hd)
  obtain ⟨hs, he⟩ := gmsl_comp_inner E hℓ hg.1 hg.2 hr'
  refine ⟨comp X ℓ (E.g d), ⟨E.g d, hk, rfl, (Set.finite_Icc a (b - 1)).subset hs⟩, ?_⟩
  rw [he]; unfold mC; rw [E.lab_g]

/-- `Len(∂U)` is the intrinsic boundary length. -/
theorem gmsl_bdryLen {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {U : Set ℤ}
    (hU : U ⊆ Icc (a - 1) (b - 1)) :
    bdryLen X ℓ U = mBdryLen M (lab M Tt r a '' ℓ) (lab M Tt r a '' U) := by
  unfold bdryLen mBdryLen
  have himg : lab M Tt r a '' {k ∈ U | FK.partner X k ∈ ℓ} =
      {d ∈ lab M Tt r a '' U | M.α d ∈ lab M Tt r a '' ℓ} := by
    ext d
    constructor
    · rintro ⟨k, ⟨hk, hp⟩, rfl⟩
      have := hU hk
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      rw [gmsl_lab_alpha E this.1 this.2]; exact ⟨_, hp, rfl⟩
    · rintro ⟨⟨k, hk, rfl⟩, hp⟩
      have := hU hk
      rw [gmsl_lab_alpha E this.1 this.2] at hp
      have hm := E.partner_mem this.1 this.2
      exact ⟨k, ⟨hk, (E.mem_L_iff hℓ hm.1 hm.2).1 hp⟩, rfl⟩
  rw [← himg]
  refine (Set.InjOn.ncard_image ?_).symm
  intro x hx y hy h
  obtain ⟨hx1, hx2⟩ := hU hx.1
  obtain ⟨hy1, hy2⟩ := hU hy.1
  exact gmsl_lab_inj E (by omega) (by omega) (by omega) (by omega) h

/-- Cluster types: GMS's primal components are the intrinsic primal components. -/
theorem gmsl_primal_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {U : Set ℤ}
    (hU : U ⊆ Icc (a - 1) (b - 1)) :
    IsPrimalComp X ℓ U ↔ mPrimal M (↑T : Set D) (lab M Tt r a '' ℓ) (lab M Tt r a '' U) := by
  unfold IsPrimalComp mPrimal
  constructor
  · rintro h _ ⟨k, hk, rfl⟩ hp
    have := hU hk
    rw [gmsl_lab_alpha E this.1 this.2] at hp
    have hm := E.partner_mem this.1 this.2
    rw [Finset.mem_coe, gmsl_lab_mem_T E this.1 this.2]
    exact h k hk ((E.mem_L_iff hℓ hm.1 hm.2).1 hp)
  · intro h k hk hp
    have := hU hk
    have hm := E.partner_mem this.1 this.2
    have := h _ ⟨k, hk, rfl⟩ (by rw [gmsl_lab_alpha E this.1 this.2]; exact ⟨_, hp, rfl⟩)
    rwa [Finset.mem_coe, gmsl_lab_mem_T E (hU hk).1 (hU hk).2] at this

/-- **Surrounding.** `SurrPrimal` is the intrinsic "the root side of `L` touches `L` through a
dual diagonal". -/
theorem gmsl_surrPrimal_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    SurrPrimal X ℓ ↔ mSurrPrimal M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) := by
  unfold SurrPrimal mSurrPrimal
  constructor
  · rintro ⟨k, hk, hinf, hp, hS⟩
    have hW : a - 1 ≤ k ∧ k ≤ b - 1 := by
      by_contra h
      have := E.partner_out h
      have := hℓ hp; simp only [mem_Icc] at this; omega
    refine ⟨lab M Tt r a k, (E.notL_iff hℓ hW.1 hW.2).2 hk,
      fun h => hinf ((gmsl_comp_finite_iff E hℓ hW.1 hW.2).2 h), ?_, ?_⟩
    · rw [gmsl_lab_alpha E hW.1 hW.2]; exact ⟨_, hp, rfl⟩
    · rw [Finset.mem_coe, gmsl_lab_mem_T E hW.1 hW.2]; exact hS
  · rintro ⟨d, hd, hinf, hp, hS⟩
    have hg := E.g_mem d
    rw [← E.lab_g d] at hd hinf hp hS
    have hm := E.partner_mem hg.1 hg.2
    refine ⟨E.g d, (E.notL_iff hℓ hg.1 hg.2).1 hd,
      fun h => hinf ((gmsl_comp_finite_iff E hℓ hg.1 hg.2).1 h), ?_, ?_⟩
    · rw [gmsl_lab_alpha E hg.1 hg.2] at hp; exact (E.mem_L_iff hℓ hm.1 hm.2).1 hp
    · rwa [Finset.mem_coe, gmsl_lab_mem_T E hg.1 hg.2] at hS

lemma WinEnc.Minf_sub {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) : Minf X ℓ ⊆ Icc (a - 1) (b - 1) := by
  rintro k (hk | ⟨hk, hfin⟩)
  · have := hℓ hk; simp only [mem_Icc] at this ⊢; omega
  · by_contra h; exact gmsl_comp_out E hℓ (by simpa using h) hfin

lemma WinEnc.mem_Minf_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) :
    k ∈ Minf X ℓ ↔ lab M Tt r a k ∈ mMinf M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) := by
  unfold Minf mMinf
  simp only [mem_union, mem_setOf_eq]
  rw [E.mem_L_iff hℓ h1 h2, gmsl_comp_finite_iff E hℓ h1 h2]

/-- **`M^∞`** is the intrinsic `M^∞` of the finite map. -/
theorem gmsl_Minf_image {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    lab M Tt r a '' Minf X ℓ = mMinf M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) :=
  E.image_eq (E.Minf_sub hℓ) (fun _ h1 h2 => E.mem_Minf_iff hℓ h1 h2)

lemma WinEnc.mem_Mins_iff {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k : ℤ} (h1 : a - 1 ≤ k)
    (h2 : k ≤ b - 1) :
    k ∈ Mins X ℓ ↔ lab M Tt r a k ∈ mMins M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) := by
  unfold Mins mMins
  simp only [mem_diff, mem_setOf_eq]
  rw [E.mem_Minf_iff hℓ h1 h2, E.mem_L_iff hℓ h1 h2, gmsl_comp_finite_iff E hℓ h1 h2,
    gmsl_surrPrimal_iff E hℓ]
  by_cases hk : k ∈ ℓ
  · simp [hk]
  by_cases hr : rootBd r (mC E ℓ k)
  · obtain ⟨hs, he⟩ := gmsl_comp_inner E hℓ h1 h2 hr
    have hs' : comp X ℓ k ⊆ Icc (a - 1) (b - 1) := fun x hx => by
      have := hs hx; simp only [mem_Icc] at this ⊢; omega
    rw [gmsl_primal_iff E hℓ hs', he]
  · simp [hr]

/-- **`M^in`** is the intrinsic `M^in` of the finite map. -/
theorem gmsl_Mins_image {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    lab M Tt r a '' Mins X ℓ = mMins M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ) :=
  E.image_eq (S := Mins X ℓ) (fun k hk => E.Minf_sub hℓ hk.1) (fun _ h1 h2 => E.mem_Mins_iff hℓ h1 h2)

lemma WinEnc.ncard_image {S : Set ℤ} (hS : S ⊆ Icc (a - 1) (b - 1)) :
    (lab M Tt r a '' S).ncard = S.ncard :=
  Set.InjOn.ncard_image (fun x hx y hy h => gmsl_lab_inj E (hS hx).1 (hS hx).2 (hS hy).1
    (hS hy).2 h)

theorem gmsl_ncard_Minf {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    (Minf X ℓ).ncard = (mMinf M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ)).ncard := by
  rw [← gmsl_Minf_image E hℓ, E.ncard_image (E.Minf_sub hℓ)]

theorem gmsl_ncard_Mins {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) :
    (Mins X ℓ).ncard = (mMins M (↑T : Set D) (rootBd r) (lab M Tt r a '' ℓ)).ncard := by
  rw [← gmsl_Mins_image E hℓ, E.ncard_image (S := Mins X ℓ) (fun k hk => E.Minf_sub hℓ hk.1)]

/-! ### Loops -/

lemma gmsl_iter_coe (T : Finset D) (n : ℕ) :
    (mTour M (↑T : Set D))^[n] = (M.tour T)^[n] := by
  congr 1; funext d; exact gmsl_mTour_coe M T d

lemma WinEnc.iter_lab {k : ℤ} (n : ℕ)
    (h : ∀ i ≤ n, a - 1 ≤ (loopNext X)^[i] k ∧ (loopNext X)^[i] k ≤ b - 1) :
    (mTour M (↑T : Set D))^[n] (lab M Tt r a k) = lab M Tt r a ((loopNext X)^[n] k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega)),
      Function.iterate_succ_apply', E.tour_eq (h n (by omega)).1 (h n (by omega)).2]

/-- **FK loops.** A GMS loop (orbit of `π`) inside the window is a tour cycle of `(M, T)`. -/
theorem gmsl_loop_image {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) {k0 : ℤ} (hL : ℓ = orbit X k0) :
    lab M Tt r a '' ℓ = mOrbit M (↑T : Set D) (lab M Tt r a k0) := by
  have hin : ∀ i : ℕ, a - 1 ≤ (loopNext X)^[i] k0 ∧ (loopNext X)^[i] k0 ≤ b - 1 := fun i => by
    have := hℓ (by rw [hL]; exact ⟨i, rfl⟩); simp only [mem_Icc] at this; omega
  subst hL
  ext d
  constructor
  · rintro ⟨k, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, E.iter_lab n (fun i _ => hin i)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, (E.iter_lab n (fun i _ => hin i)).symm⟩

/-- **Conversely**, every tour cycle of `(M, T)` avoiding the root dart is the image of a GMS
loop inside the window. -/
theorem gmsl_loop_of_orbit {d : D} (hr : r ∉ mOrbit M (↑T : Set D) d) :
    IsLoop X (orbit X (E.g d)) ∧ orbit X (E.g d) ⊆ Icc a (b - 1) ∧
      lab M Tt r a '' orbit X (E.g d) = mOrbit M (↑T : Set D) d := by
  have key : ∀ n : ℕ, (a ≤ (loopNext X)^[n] (E.g d) ∧ (loopNext X)^[n] (E.g d) ≤ b - 1) ∧
      lab M Tt r a ((loopNext X)^[n] (E.g d)) = (mTour M (↑T : Set D))^[n] d := by
    intro n
    induction n with
    | zero =>
      show (a ≤ E.g d ∧ E.g d ≤ b - 1) ∧ lab M Tt r a (E.g d) = d
      obtain ⟨hg1, hg2⟩ := E.g_mem d
      refine ⟨⟨?_, hg2⟩, E.lab_g d⟩
      by_contra h
      have : E.g d = a - 1 := by omega
      apply hr; refine ⟨0, ?_⟩
      rw [← E.lab_g d, this, E.lab_root]; rfl
    | succ n ih =>
      obtain ⟨⟨h1, h2⟩, he⟩ := ih
      have hT := E.tour_eq (k := (loopNext X)^[n] (E.g d)) (by omega) h2
      rw [he] at hT
      have hm := E.loopNext_mem (k := (loopNext X)^[n] (E.g d)) (by omega) h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT]
      refine ⟨⟨hm.1, ?_⟩, rfl⟩
      by_contra h
      have hb : loopNext X ((loopNext X)^[n] (E.g d)) = b := by omega
      apply hr; refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply', hT, hb, E.lab_b]
  have hsub : orbit X (E.g d) ⊆ Icc a (b - 1) := by
    rintro _ ⟨n, rfl⟩; exact (key n).1
  refine ⟨⟨E.g d, rfl, (Set.finite_Icc _ _).subset hsub⟩, hsub, ?_⟩
  rw [gmsl_loop_image E hsub rfl, E.lab_g]

/-- The root dart is never on the image of a loop inside the window. -/
theorem gmsl_root_notin_loop {ℓ : Set ℤ} (hℓ : ℓ ⊆ Icc a (b - 1)) : r ∉ lab M Tt r a '' ℓ :=
  E.root_notin hℓ

end

end MapLink
end GMS
