import GMSConeTimes.MapLink2Cycle

open Sheffield Sheffield.Proved Set Relation

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical

section Defs
variable {D : Type*} (M : CombMap D)

/-- Two darts at the same vertex. -/
def gmse_SameV (x y : D) : Prop := ∃ n : ℤ, (M.σ ^ n) x = y

/-- A genuine simple cycle of the graph of `M`. -/
def IsGenCycle (C : Set D) : Prop :=
  ∃ n ≥ 1, ∃ c : ℕ → D, C = {x | ∃ i < n, x = c i ∨ x = M.α (c i)} ∧
    (∀ i < n, gmse_SameV M (M.α (c i)) (c ((i + 1) % n))) ∧
    (∀ i < n, ∀ j < n, gmse_SameV M (c i) (c j) → i = j) ∧
    (∀ i < n, ∀ j < n, c i ≠ M.α (c j))

/-- The dual component relation of the complement of `C`. -/
def gmse_Rd (C : Set D) (x y : D) : Prop := M.σ (M.α x) = y ∨ (x ∉ C ∧ M.α x = y)

end Defs

section SameV
variable {D : Type*} (M : CombMap D)

lemma gmse_sameV_refl (x : D) : gmse_SameV M x x := ⟨0, by simp⟩

lemma gmse_sameV_symm {x y : D} (h : gmse_SameV M x y) : gmse_SameV M y x := by
  obtain ⟨n, rfl⟩ := h; exact ⟨-n, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

lemma gmse_sameV_trans {x y z : D} (h : gmse_SameV M x y) (h' : gmse_SameV M y z) :
    gmse_SameV M x z := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'
  exact ⟨m + n, by rw [zpow_add, Equiv.Perm.mul_apply]⟩

lemma gmse_sameV_sigma (x : D) : gmse_SameV M x (M.σ x) := ⟨1, by simp⟩

lemma gmse_zpow_eqv (π : Equiv.Perm D) (x : D) (n : ℤ) :
    EqvGen (fun x y => π x = y) x ((π ^ n) x) := by
  induction n using Int.induction_on with
  | zero => simpa using EqvGen.refl x
  | succ k ih =>
    refine EqvGen.trans _ _ _ ih (EqvGen.rel _ _ ?_)
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred k ih =>
    refine EqvGen.trans _ _ _ ih (EqvGen.symm _ _ (EqvGen.rel _ _ ?_))
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring

lemma gmse_sameV_eqv {r : D → D → Prop} (hr : ∀ x, r x (M.σ x)) {x y : D}
    (h : gmse_SameV M x y) : EqvGen r x y := by
  obtain ⟨n, rfl⟩ := h
  exact eqvGen_of_imp (fun a b hab => by subst hab; exact EqvGen.rel _ _ (hr a))
    (gmse_zpow_eqv M.σ x n)

end SameV

/-! ### Two classes -/

section Two
variable {A : Type*} (r : A → A → Prop)

lemma gmse_card_two_iff :
    Nat.card (Quot r) = 2 ↔ ∃ a b, ¬ EqvGen r a b ∧ ∀ x, EqvGen r x a ∨ EqvGen r x b := by
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨x, y, hxy, hu⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    refine ⟨a, b, fun h => hxy (Quot.eqvGen_sound h), fun z => ?_⟩
    have : Quot.mk r z ∈ ({Quot.mk r a, Quot.mk r b} : Set (Quot r)) := hu ▸ Set.mem_univ _
    rcases this with h | h
    · exact Or.inl (Quot.eqvGen_exact h)
    · exact Or.inr (Quot.eqvGen_exact h)
  · rintro ⟨a, b, hab, h⟩
    refine ⟨Quot.mk r a, Quot.mk r b, fun h' => hab (Quot.eqvGen_exact h'), ?_⟩
    ext z
    obtain ⟨z, rfl⟩ := Quot.exists_rep z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases h z with h | h
    · exact Or.inl (Quot.eqvGen_sound h)
    · exact Or.inr (Quot.eqvGen_sound h)

lemma gmse_two_pigeon {a b : A} (h : ∀ x, EqvGen r x a ∨ EqvGen r x b) (x y z : A) :
    EqvGen r x y ∨ EqvGen r y z ∨ EqvGen r x z := by
  have S := fun {u v : A} (h : EqvGen r u v) => EqvGen.symm _ _ h
  have Tr := fun {u v w : A} (h : EqvGen r u v) (h' : EqvGen r v w) => EqvGen.trans _ _ _ h h'
  rcases h x with hx | hx <;> rcases h y with hy | hy <;> rcases h z with hz | hz
  all_goals first
    | exact Or.inl (Tr hx (S hy))
    | exact Or.inr (Or.inl (Tr hy (S hz)))
    | exact Or.inr (Or.inr (Tr hx (S hz)))

end Two

/-! ### The simple-cycle condition with a root, for an abstract relation -/

section Root
variable {D : Type*} (M : CombMap D) (T : Set D)

lemma gmse_simple_iff_card (r : D) (C : Set D) (S : D → D → Prop)
    (hS : ∀ x y, EqvGen (cutAdj M T C) x y ↔ EqvGen S x y) :
    IsSimpleCycle M T (rootBd r) C ↔ C.Nonempty ∧ (∀ d ∈ C, M.α d ∈ C) ∧
      Nat.card (Quot S) = 2 ∧ ∀ d ∈ C, ¬ EqvGen S d (M.α d) := by
  have hE : ∀ x y, EqvGen (cutAdj M T C) x y = EqvGen S x y := fun x y => propext (hS x y)
  have hin : ∀ d, d ∈ cInside M T (rootBd r) C ↔ ¬ EqvGen S d r := by
    intro d; simp only [cInside, rootBd, cutComp, Set.mem_ofPred_eq, hE]
  unfold IsSimpleCycle
  simp only [hin, hE, Set.Nonempty, Set.mem_compl_iff, not_not]
  rw [gmse_card_two_iff]
  have S' := fun {u v : D} (h : EqvGen S u v) => EqvGen.symm _ _ h
  have Tr := fun {u v w : D} (h : EqvGen S u v) (h' : EqvGen S v w) => EqvGen.trans _ _ _ h h'
  constructor
  · rintro ⟨hne, hcl, ⟨a, ha⟩, -, hconn, -, hC⟩
    refine ⟨hne, hcl, ⟨a, r, ha, fun x => ?_⟩, fun d hd h => ?_⟩
    · by_cases hx : EqvGen S x r
      · exact Or.inr hx
      · exact Or.inl (hconn x hx a ha)
    · have := hC d hd
      by_cases hdr : EqvGen S d r
      · exact this.mpr (Tr (S' h) hdr) hdr
      · exact hdr (Tr h (this.mp hdr))
  · rintro ⟨hne, hcl, ⟨a, b, hab, h⟩, hC⟩
    have P := gmse_two_pigeon S h
    refine ⟨hne, hcl, ?_, ⟨r, EqvGen.refl r⟩, ?_, ?_, ?_⟩
    · by_cases har : EqvGen S a r
      · exact ⟨b, fun hbr => hab (Tr har (S' hbr))⟩
      · exact ⟨a, har⟩
    · intro x hx y hy
      rcases P x y r with h | h | h
      · exact h
      · exact absurd h hy
      · exact absurd h hx
    · intro x hx y hy; exact Tr hx (S' hy)
    · intro d hd
      constructor
      · intro hdr
        rcases P d (M.α d) r with h | h | h
        · exact absurd h (hC d hd)
        · exact h
        · exact absurd h hdr
      · intro har hdr; exact hC d hd (Tr hdr (S' har))

/-- For `C ⊆ T`, the cut relation generates the dual component relation of `Cᶜ`. -/
lemma gmse_cut_eqv_C (hinv : ∀ d, M.α (M.α d) = d) (hT : ∀ d ∈ T, M.α d ∈ T) (C : Set D)
    (hC : ∀ d ∈ C, d ∈ T) (x y : D) :
    EqvGen (cutAdj M T C) x y ↔ EqvGen (gmse_Rd M C) x y := by
  constructor
  · refine eqvGen_of_imp ?_
    rintro a b (rfl | ⟨rfl, ha⟩)
    · unfold mTour
      split_ifs with h
      · exact EqvGen.rel _ _ (Or.inl rfl)
      · have haC : a ∉ C := fun h' => h (hC a h')
        have haa : M.α a ∉ C := fun h' => h (by simpa [hinv] using hT _ (hC _ h'))
        refine EqvGen.trans _ (M.α a) _ (EqvGen.rel _ _ (Or.inr ⟨haC, rfl⟩))
          (EqvGen.rel _ _ (Or.inl ?_))
        rw [hinv]
    · exact EqvGen.rel _ _ (Or.inr ⟨ha, rfl⟩)
  · refine eqvGen_of_imp ?_
    rintro a b (rfl | ⟨ha, rfl⟩)
    · by_cases h : a ∈ T
      · exact EqvGen.rel _ _ (Or.inl (by simp [mTour, h]))
      · have haC : a ∉ C := fun h' => h (hC a h')
        have haa : M.α a ∉ T := fun h' => h (by simpa [hinv] using hT _ h')
        refine EqvGen.trans _ (M.α a) _ (EqvGen.rel _ _ (Or.inr ⟨rfl, haC⟩))
          (EqvGen.rel _ _ (Or.inl ?_))
        simp [mTour, haa]
    · exact EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩)

/-- For `C ⊆ Tᶜ`, the cut relation generates the dual-map version of `gmse_Rd`. -/
lemma gmse_cut_eqv_H (hinv : ∀ d, M.α (M.α d) = d) (hT : ∀ d ∈ T, M.α d ∈ T) (C : Set D)
    (hC : ∀ d ∈ C, d ∉ T) (x y : D) :
    EqvGen (cutAdj M T C) x y ↔ EqvGen (gmse_Rd M.dual C) x y := by
  have hd : ∀ a b, gmse_Rd M.dual C a b ↔ M.σ a = b ∨ (a ∉ C ∧ M.α a = b) := by
    intro a b; simp [gmse_Rd, CombMap.dual, Equiv.Perm.mul_apply, hinv]
  constructor
  · refine eqvGen_of_imp ?_
    rintro a b (rfl | ⟨rfl, ha⟩)
    · unfold mTour
      split_ifs with h
      · have haC : a ∉ C := fun h' => hC a h' h
        exact EqvGen.trans _ (M.α a) _ (EqvGen.rel _ _ ((hd _ _).2 (Or.inr ⟨haC, rfl⟩)))
          (EqvGen.rel _ _ ((hd _ _).2 (Or.inl rfl)))
      · exact EqvGen.rel _ _ ((hd _ _).2 (Or.inl rfl))
    · exact EqvGen.rel _ _ ((hd _ _).2 (Or.inr ⟨ha, rfl⟩))
  · refine eqvGen_of_imp ?_
    intro a b hab
    rcases (hd a b).1 hab with rfl | ⟨ha, rfl⟩
    · by_cases h : a ∈ T
      · have haC : a ∉ C := fun h' => hC a h' h
        refine EqvGen.trans _ (M.α a) _ (EqvGen.rel _ _ (Or.inr ⟨rfl, haC⟩))
          (EqvGen.rel _ _ (Or.inl ?_))
        have haa : M.α a ∈ T := hT a h
        simp [mTour, haa, hinv]
      · exact EqvGen.rel _ _ (Or.inl (by simp [mTour, h]))
    · exact EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩)

end Root

end MapLink
end GMS
