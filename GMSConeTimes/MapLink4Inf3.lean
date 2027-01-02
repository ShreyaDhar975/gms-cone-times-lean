import GMSConeTimes.MapLink4Inf2

/-!
# Infinite volume and genuine cycles, part 3: transfer of the cut relation to a closed window

Setting: an all-matched word `X`, a word `Y` agreeing with `X` on `[a₀, b₀]` whose window
`[a, b] ⊇ [a₀, b₀]` is closed and encodes `(M, r, T)` (`WinEnc`, e.g. from `gmse_closure`), and
`L < R` such that every `j ∈ [L, R + 1]` and its mate lie in `[a₀ + 1, b₀ − 1]` ("margin"). Let
`C ⊆ [L + 1, R − 1]`.

Every dart `k ∉ C` is cut-connected to `k + 1` (the Mullin tour crosses no edge of `C`:
`gmse_cut_tt`), in the word map and in `M` (through the root, `lab b = lab (a − 1)`). Projecting
darts to `[L, R]` (`gmse_tau`) the two cut relations become relations on `[L, R]` that differ only
by pairs of endpoints `{L, R}`. Hence, if `L` and `R` are cut-connected in the word map, the two
cut relations coincide and (`gmse_transfer`)

  `IsSimpleCycle (wordMap X) (wT X) Set.Finite C ↔ IsSimpleCycle M T (rootBd r) (lab '' C)`.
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

/-! ### Generic lemmas -/

section Gen
variable {A : Type*} (N : CombMap A)

/-- A dart not in `C` is cut-connected to its successor along any tour. -/
lemma gmse_cut_tt (T' Tt' C' : Set A) (hinv : ∀ d, N.α (N.α d) = d)
    (hT : ∀ d ∈ T', N.α d ∈ T') {d : A} (hd : d ∉ C') :
    EqvGen (cutAdj N T' C') d (mTour N Tt' d) := by
  have hα : EqvGen (cutAdj N T' C') d (N.α d) := EqvGen.rel _ _ (Or.inr ⟨rfl, hd⟩)
  unfold mTour
  by_cases h1 : d ∈ Tt' <;> by_cases h2 : d ∈ T'
  · rw [if_pos h1]; exact EqvGen.rel _ _ (Or.inl (by simp [mTour, h2]))
  · rw [if_pos h1]
    have h3 : N.α d ∉ T' := fun h => h2 (by simpa [hinv] using hT _ h)
    exact EqvGen.trans _ _ _ hα (EqvGen.rel _ _ (Or.inl (by simp [mTour, h3])))
  · rw [if_neg h1]
    have h3 : N.α d ∈ T' := hT _ h2
    exact EqvGen.trans _ _ _ hα (EqvGen.rel _ _ (Or.inl (by simp [mTour, h3, hinv])))
  · rw [if_neg h1]; exact EqvGen.rel _ _ (Or.inl (by simp [mTour, h2]))

lemma gmse_mTour_inj (T' : Set A) (hinv : ∀ d, N.α (N.α d) = d)
    (hT : ∀ d ∈ T', N.α d ∈ T') : Function.Injective (mTour N T') := by
  intro x y h
  unfold mTour at h
  have h' := N.σ.injective h
  by_cases hx : x ∈ T' <;> by_cases hy : y ∈ T' <;> simp only [hx, hy, if_true, if_false] at h'
  · have := congrArg N.α h'; simpa [hinv] using this
  · exact absurd (by rw [← h']; exact hT _ hx) hy
  · exact absurd (by rw [h']; exact hT _ hy) hx
  · exact h'

/-- Projection of an equivalence-generated relation. -/
lemma gmse_proj {B : Type*} (rel : A → A → Prop) (π : A → B) (ι : B → A)
    (h : ∀ x, EqvGen rel x (ι (π x))) (x y : A) :
    EqvGen rel x y ↔ EqvGen (fun u v => ∃ x' y', rel x' y' ∧ π x' = u ∧ π y' = v) (π x) (π y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel a b hab => exact EqvGen.rel _ _ ⟨a, b, hab, rfl, rfl⟩
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro huv
    have key : ∀ u v, EqvGen (fun u v => ∃ x' y', rel x' y' ∧ π x' = u ∧ π y' = v) u v →
        EqvGen rel (ι u) (ι v) := by
      intro u v h'
      induction h' with
      | rel u v huv =>
        obtain ⟨x', y', hr, rfl, rfl⟩ := huv
        exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (h x'))
          (EqvGen.trans _ _ _ (EqvGen.rel _ _ hr) (h y'))
      | refl u => exact EqvGen.refl _
      | symm u v _ ih => exact EqvGen.symm _ _ ih
      | trans u v w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    exact EqvGen.trans _ _ _ (h x) (EqvGen.trans _ _ _ (key _ _ huv) (EqvGen.symm _ _ (h y)))

/-- Two relations differing only by pairs of endpoints, both connecting the endpoints. -/
lemma gmse_eqv_endpts (s s' : ℤ → ℤ → Prop) (L R : ℤ)
    (h1 : ∀ u v, s u v → ((u = L ∨ u = R) ∧ (v = L ∨ v = R)) ∨ s' u v)
    (h2 : ∀ u v, s' u v → ((u = L ∨ u = R) ∧ (v = L ∨ v = R)) ∨ s u v)
    (hs : EqvGen s L R) (hs' : EqvGen s' L R) (u v : ℤ) : EqvGen s u v ↔ EqvGen s' u v := by
  have gen : ∀ (p q : ℤ → ℤ → Prop), (∀ u v, p u v → ((u = L ∨ u = R) ∧ (v = L ∨ v = R)) ∨ q u v) →
      EqvGen q L R → ∀ u v, EqvGen p u v → EqvGen q u v := by
    intro p q hpq hq u v h
    induction h with
    | rel u v huv =>
      rcases hpq u v huv with ⟨hu | hu, hv | hv⟩ | h
      · subst hu hv; exact EqvGen.refl _
      · subst hu hv; exact hq
      · subst hu hv; exact EqvGen.symm _ _ hq
      · subst hu hv; exact EqvGen.refl _
      · exact EqvGen.rel _ _ h
    | refl u => exact EqvGen.refl _
    | symm u v _ ih => exact EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  exact ⟨gen s s' h1 hs' u v, gen s' s h2 hs u v⟩

/-- The simple-cycle condition in terms of a relation on `[L, R]`. -/
lemma gmse_reform (T' : Set A) (Bd : Set A → Prop) (C' : Set A) (τ : A → ℤ) (s : ℤ → ℤ → Prop)
    (L R : ℤ) (hLR : L ≤ R) (hE : ∀ x y, EqvGen (cutAdj N T' C') x y ↔ EqvGen s (τ x) (τ y))
    (hin : ∀ x, x ∈ cInside N T' Bd C' ↔ ¬ EqvGen s (τ x) L)
    (hsurj : ∀ u, L ≤ u → u ≤ R → ∃ x, τ x = u) (hrng : ∀ x, L ≤ τ x ∧ τ x ≤ R) :
    IsSimpleCycle N T' Bd C' ↔ C'.Nonempty ∧ (∀ d ∈ C', N.α d ∈ C') ∧
      (∃ u, L ≤ u ∧ u ≤ R ∧ ¬ EqvGen s u L) ∧
      (∀ u v, L ≤ u → u ≤ R → L ≤ v → v ≤ R → ¬ EqvGen s u L → ¬ EqvGen s v L → EqvGen s u v) ∧
      ∀ d ∈ C', (¬ EqvGen s (τ d) L ↔ EqvGen s (τ (N.α d)) L) := by
  unfold IsSimpleCycle
  simp only [Set.Nonempty, Set.mem_compl_iff, hin, hE, not_not]
  constructor
  · rintro ⟨h1, h2, ⟨x, hx⟩, -, h5, -, h7⟩
    refine ⟨h1, h2, ⟨τ x, (hrng x).1, (hrng x).2, hx⟩, fun u v hu1 hu2 hv1 hv2 hu hv => ?_,
      fun d hd => ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj u hu1 hu2
      obtain ⟨y, rfl⟩ := hsurj v hv1 hv2
      exact h5 x hu y hv
    · have := h7 d hd; tauto
  · rintro ⟨h1, h2, ⟨u, hu1, hu2, hu⟩, h5, h7⟩
    obtain ⟨x, rfl⟩ := hsurj u hu1 hu2
    obtain ⟨y, hy⟩ := hsurj L le_rfl hLR
    refine ⟨h1, h2, ⟨x, hu⟩, ⟨y, by rw [hy]; exact EqvGen.refl _⟩,
      fun x hx y hy => h5 _ _ (hrng x).1 (hrng x).2 (hrng y).1 (hrng y).2 hx hy,
      fun x hx y hy => EqvGen.trans _ _ _ hx (EqvGen.symm _ _ hy), fun d hd => ?_⟩
    have := h7 d hd; tauto

end Gen

/-! ### The word map -/

section Word
variable {X : Seq}

lemma gmse_loopNext_loopPrev (hA : AllM X) (i : ℤ) : loopNext X (loopPrev X i) = i := by
  unfold loopPrev
  split_ifs with h
  · unfold loopNext
    rw [sub_add_cancel, mate_mate hA]
    have : X (mate X i) = .flex ∨ FictB X (mate X i) := by
      rcases h with hF | hF
      · obtain ⟨m, hm⟩ := order_matched hA (k := i) (fun c h => by rw [hF] at h; simp at h)
        rw [(mate_of_match hm).2]
        exact Or.inr (fictB_of hm hF)
      · exact Or.inl hF.2
    rw [if_pos this]
  · unfold loopNext; rw [sub_add_cancel, if_neg h]

/-- Consecutive darts off `C` are cut-connected in the word map. -/
lemma gmse_word_step (hA : AllM X) (C : Set ℤ) {k : ℤ} (hk : k ∉ C) :
    EqvGen (cutAdj (wordMap X) (wT X) C) k (k + 1) := by
  have := gmse_cut_tt (wordMap X) (wT X) (wTt X) C (gmsl_word_alpha_inv hA)
    (fun d hd => (gmsl_wT_alpha hA d).2 hd) hk
  rwa [gmsl_word_tourTt hA] at this

/-- A cut of `X` by a match crossing `[L, R]`. -/
def gmse_Cross (X : Seq) : Prop := ∀ L R : ℤ, ∃ m o, IsMatch X m o ∧ m < L ∧ R < o

end Word

/-! ### The transfer -/

/-- The projection of darts onto `[L, R]`. -/
def gmse_tau (L R k : ℤ) : ℤ := max L (min R k)

section Transfer
variable {X : Seq} (hA : AllM X) {D : Type*} [Fintype D] [DecidableEq D] {Y : Seq} {a b : ℤ}
  {M : CombMap D} {r : D} {T Tt : Finset D} (E : WinEnc Y a b M r T Tt) (hT : M.EdgeClosed T)
  {a0 b0 L R : ℤ} (hXY : ∀ m, a0 ≤ m → m ≤ b0 → Y m = X m) (ha : a ≤ a0) (hb : b0 ≤ b)
  (hmar : ∀ j, L ≤ j → j ≤ R + 1 →
    (a0 + 1 ≤ j ∧ j ≤ b0 - 1) ∧ (a0 + 1 ≤ mate X j ∧ mate X j ≤ b0 - 1))
  {C : Set ℤ} (hC : C ⊆ Icc (L + 1) (R - 1))

/-- Darts whose local data agree in `X` and `Y`. -/
def gmse_good (X : Seq) (a0 b0 k : ℤ) : Prop :=
  (a0 + 1 ≤ k + 1 ∧ k + 1 ≤ b0 - 1) ∧ (a0 + 1 ≤ mate X (k + 1) ∧ mate X (k + 1) ≤ b0 - 1)

include hA hXY

lemma gmse_good_loopNext {k : ℤ} (hk : gmse_good X a0 b0 k) : loopNext Y k = loopNext X k := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hk
  obtain ⟨h1, h2, h3, h4⟩ := gmse_loc (c := .H) hA hXY (j := k + 1) (by omega) (by omega)
    (by omega) (by omega)
  unfold loopNext FictB
  rw [h1, hXY (k + 1) (by omega) (by omega),
    hXY (mate X (k + 1)) (by omega) (by omega)]

lemma gmse_good_partner {k : ℤ} (hk : gmse_good X a0 b0 k) : FK.partner Y k = FK.partner X k := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hk
  obtain ⟨h1, -⟩ := gmse_loc (c := .H) hA hXY (j := k + 1) (by omega) (by omega)
    (by omega) (by omega)
  unfold FK.partner; rw [h1]

lemma gmse_good_wT {k : ℤ} (hk : gmse_good X a0 b0 k) : k ∈ wT Y ↔ k ∈ wT X := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hk
  obtain ⟨h1, -, -, hq⟩ := gmse_loc (c := .H) hA hXY (j := k + 1) (by omega) (by omega)
    (by omega) (by omega)
  rw [add_sub_cancel_right] at hq
  have hmm : mate X (mate X (k + 1)) = k + 1 := mate_mate hA _
  obtain ⟨h1', -⟩ := gmse_loc (c := .H) hA hXY (j := mate X (k + 1))
    (by omega) (by omega) (by rw [hmm]; omega) (by rw [hmm]; omega)
  show InS Y (quadB Y k) ↔ InS X (quadB X k)
  rw [hq]
  have hqm : quadB X k = k + 1 ∨ quadB X k = mate X (k + 1) := by
    unfold quadB; split_ifs <;> simp
  have hb : btype Y (quadB X k) = btype X (quadB X k) := by
    unfold btype
    rcases hqm with h | h <;> rw [h]
    · rw [hXY (k + 1) (by omega) (by omega)]
    · rw [hXY _ (by omega) (by omega)]
  have hmq : mate Y (quadB X k) = mate X (quadB X k) := by
    rcases hqm with h | h <;> rw [h]
    · exact h1
    · exact h1'
  have hmq' : a0 ≤ mate X (quadB X k) ∧ mate X (quadB X k) ≤ b0 := by
    rcases hqm with h | h <;> rw [h]
    · omega
    · rw [hmm]; omega
  unfold InS
  rw [hb, hmq, hXY _ hmq'.1 hmq'.2]

omit hA hXY in
lemma gmse_good_of (hmar : ∀ j, L ≤ j → j ≤ R + 1 →
    (a0 + 1 ≤ j ∧ j ≤ b0 - 1) ∧ (a0 + 1 ≤ mate X j ∧ mate X j ≤ b0 - 1))
    {k : ℤ} (h1 : L ≤ k + 1) (h2 : k + 1 ≤ R + 1) : gmse_good X a0 b0 k := hmar (k + 1) h1 h2

include hmar in
lemma gmse_good_prev {i : ℤ} (h1 : L < i) (h2 : i < R) : gmse_good X a0 b0 (loopPrev X i) := by
  have hi := hmar i (by omega) (by omega)
  unfold loopPrev gmse_good
  split_ifs
  · rw [sub_add_cancel, mate_mate hA]; omega
  · rw [sub_add_cancel]; omega

include hmar in
lemma gmse_good_partner_of {i : ℤ} (h1 : L < i) (h2 : i < R) :
    gmse_good X a0 b0 (FK.partner X i) := by
  have hi := hmar (i + 1) (by omega) (by omega)
  unfold FK.partner gmse_good
  rw [sub_add_cancel, mate_mate hA]; omega

omit hA hXY in
include E ha hb in
lemma gmse_good_W {k : ℤ} (hk : gmse_good X a0 b0 k) :
    (a - 1 ≤ k ∧ k ≤ b - 1) ∧ (a - 1 ≤ loopNext X k ∧ loopNext X k ≤ b - 1) ∧
      (a - 1 ≤ FK.partner X k ∧ FK.partner X k ≤ b - 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
  unfold loopNext FK.partner
  refine ⟨⟨by omega, by omega⟩, ?_, by omega, by omega⟩
  split_ifs <;> omega

include E hT ha hb hmar hC

local notation "WM" => wordMap X
local notation "WT" => wT X
local notation "lb" => lab M Tt r a

lemma gmse_C_W {c : ℤ} (hc : c ∈ C) : a - 1 ≤ c ∧ c ≤ b - 1 := by
  have := hC hc; simp only [mem_Icc] at this
  have := hmar c (by omega) (by omega); omega

lemma gmse_lab_notin {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) : lb k ∈ lb '' C ↔ k ∈ C := by
  constructor
  · rintro ⟨c, hc, he⟩
    have := gmse_C_W hA E hT hXY ha hb hmar hC hc
    rwa [gmsl_lab_inj E this.1 this.2 h1 h2 he] at hc
  · exact fun h => ⟨k, h, rfl⟩

lemma gmse_M_step {k : ℤ} (h1 : a - 1 ≤ k) (h2 : k ≤ b - 1) (hk : k ∉ C) :
    EqvGen (cutAdj M (↑T : Set D) (lb '' C)) (lb k) (lb (k + 1)) := by
  have hinv := E.planar.2.1
  have := gmse_cut_tt M (↑T : Set D) (↑Tt : Set D) (lb '' C) hinv (fun d hd => hT d hd)
    (d := lb k) (by rw [gmse_lab_notin hA E hT hXY ha hb hmar hC h1 h2]; exact hk)
  rwa [gmsl_mTour_coe, gmsl_window_tourTt E h1] at this

lemma gmse_M_left (hLR : L ≤ R) (n : ℕ) (hn : a - 1 + n ≤ L) :
    EqvGen (cutAdj M (↑T : Set D) (lb '' C)) r (lb (a - 1 + n)) := by
  induction n with
  | zero => simp only [CharP.cast_eq_zero, add_zero, E.lab_root]; exact EqvGen.refl _
  | succ n ih =>
    have h := gmse_M_step hA E hT hXY ha hb hmar hC (k := a - 1 + n) (by omega)
      (by have := hmar L le_rfl (by omega); omega)
      (fun h' => by have := hC h'; simp only [mem_Icc] at this; omega)
    push_cast
    rw [← add_assoc]
    exact EqvGen.trans _ _ _ (ih (by omega)) h

lemma gmse_M_right (hLR : L ≤ R) (n : ℕ) (hn : R ≤ b - n) :
    EqvGen (cutAdj M (↑T : Set D) (lb '' C)) (lb (b - n)) r := by
  induction n with
  | zero => simp only [CharP.cast_eq_zero, sub_zero, E.lab_b]; exact EqvGen.refl _
  | succ n ih =>
    have hR : a - 1 ≤ R := by have := hmar R (by omega) (by omega); omega
    have h := gmse_M_step hA E hT hXY ha hb hmar hC (k := b - (n + 1 : ℕ)) (by omega)
      (by omega) (fun h' => by have := hC h'; simp only [mem_Icc] at this; push_cast at this; omega)
    rw [show b - ((n + 1 : ℕ) : ℤ) + 1 = b - n by push_cast; ring] at h
    exact EqvGen.trans _ _ _ h (ih (by omega))

lemma gmse_LR_le : L + 1 ≤ R - 1 ∨ C = ∅ := by
  by_cases h : C = ∅
  · exact Or.inr h
  · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 h
    have := hC hc; simp only [mem_Icc] at this; left; omega

/-- Every dart of `M` is cut-connected to the dart of its projection. -/
lemma gmse_M_tau (hLR : L ≤ R) (d : D) :
    EqvGen (cutAdj M (↑T : Set D) (lb '' C)) d (lb (gmse_tau L R (E.g d))) := by
  obtain ⟨k1, k2⟩ := E.g_mem d
  have hd : d = lb (E.g d) := (E.lab_g d).symm
  have hLW : a - 1 ≤ L := by have := hmar L le_rfl (by omega); omega
  have hRW : R ≤ b - 1 := by have := hmar R (by omega) (by omega); omega
  unfold gmse_tau
  rcases lt_or_ge (E.g d) L with h | h
  · rw [show max L (min R (E.g d)) = L by omega]
    have h1 := gmse_M_left hA E hT hXY ha hb hmar hC hLR (E.g d - (a - 1)).toNat (by omega)
    have h2 := gmse_M_left hA E hT hXY ha hb hmar hC hLR (L - (a - 1)).toNat (by omega)
    rw [show a - 1 + ((E.g d - (a - 1)).toNat : ℤ) = E.g d by omega, ← hd] at h1
    rw [show a - 1 + ((L - (a - 1)).toNat : ℤ) = L by omega] at h2
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ h1) h2
  rcases lt_or_ge R (E.g d) with h' | h'
  · rw [show max L (min R (E.g d)) = R by omega]
    have h1 := gmse_M_right hA E hT hXY ha hb hmar hC hLR (b - E.g d).toNat (by omega)
    have h2 := gmse_M_right hA E hT hXY ha hb hmar hC hLR (b - R).toNat (by omega)
    rw [show b - ((b - E.g d).toNat : ℤ) = E.g d by omega, ← hd] at h1
    rw [show b - ((b - R).toNat : ℤ) = R by omega] at h2
    exact EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ h2)
  · rw [show max L (min R (E.g d)) = E.g d by omega, ← hd]; exact EqvGen.refl _

omit E hT ha hb hmar in
lemma gmse_X_tau (hLR : L ≤ R) (k : ℤ) :
    EqvGen (cutAdj WM WT C) k (gmse_tau L R k) := by
  have notC : ∀ j, (j < L + 1 ∨ R - 1 < j) → j ∉ C := fun j hj h => by
    have := hC h; simp only [mem_Icc] at this; omega
  have left : ∀ n : ℕ, EqvGen (cutAdj WM WT C) (L - n) L := by
    intro n; induction n with
    | zero => simpa using EqvGen.refl L
    | succ n ih =>
      have := gmse_word_step hA C (k := L - (n + 1 : ℕ)) (notC _ (by omega))
      rw [show L - ((n + 1 : ℕ) : ℤ) + 1 = L - n by push_cast; ring] at this
      exact EqvGen.trans _ _ _ this ih
  have right : ∀ n : ℕ, EqvGen (cutAdj WM WT C) R (R + n) := by
    intro n; induction n with
    | zero => simpa using EqvGen.refl R
    | succ n ih =>
      have := gmse_word_step hA C (k := R + n) (notC _ (by omega))
      rw [show R + ((n + 1 : ℕ) : ℤ) = R + n + 1 by push_cast; ring]
      exact EqvGen.trans _ _ _ ih this
  unfold gmse_tau
  rcases lt_or_ge k L with h | h
  · rw [show max L (min R k) = L by omega]
    have := left (L - k).toNat; rwa [show L - ((L - k).toNat : ℤ) = k by omega] at this
  rcases lt_or_ge R k with h' | h'
  · rw [show max L (min R k) = R by omega]
    have := right (k - R).toNat; rw [show R + ((k - R).toNat : ℤ) = k by omega] at this
    exact EqvGen.symm _ _ this
  · rw [show max L (min R k) = k by omega]; exact EqvGen.refl _

/-- The projected cut relation of the word map. -/
def gmse_sX (X : Seq) (C : Set ℤ) (L R : ℤ) (u v : ℤ) : Prop :=
  ∃ x y, cutAdj (wordMap X) (wT X) C x y ∧ gmse_tau L R x = u ∧ gmse_tau L R y = v

/-- The projected cut relation of the finite map. -/
def gmse_sM (E : WinEnc Y a b M r T Tt) (C : Set ℤ) (L R : ℤ) (u v : ℤ) : Prop :=
  ∃ d e, cutAdj M (↑T : Set D) (lab M Tt r a '' C) d e ∧ gmse_tau L R (E.g d) = u ∧
    gmse_tau L R (E.g e) = v

lemma gmse_claim1 (hLR : L ≤ R) (u v : ℤ) (h : gmse_sM E C L R u v) :
    ((u = L ∨ u = R) ∧ (v = L ∨ v = R)) ∨ gmse_sX X C L R u v := by
  obtain ⟨d, e, hde, rfl, rfl⟩ := h
  by_cases hP : (gmse_tau L R (E.g d) = L ∨ gmse_tau L R (E.g d) = R) ∧
    (gmse_tau L R (E.g e) = L ∨ gmse_tau L R (E.g e) = R)
  · exact Or.inl hP
  right
  have hinv := E.planar.2.1
  obtain ⟨d1, d2⟩ := E.g_mem d
  obtain ⟨e1, e2⟩ := E.g_mem e
  have hd : d = lb (E.g d) := (E.lab_g d).symm
  have he : e = lb (E.g e) := (E.lab_g e).symm
  unfold gmse_tau at hP
  rw [not_and_or] at hP
  rcases hP with hP | hP
  · -- the source is in the middle
    have hj : L < E.g d ∧ E.g d < R := by omega
    have hg := gmse_good_of (X := X) (a0 := a0) (b0 := b0) hmar (k := E.g d) (by omega) (by omega)
    obtain ⟨hW, hnW, hpW⟩ := gmse_good_W E ha hb hg
    refine ⟨E.g d, E.g e, ?_, rfl, rfl⟩
    rw [gmsl_cutAdj_iff hA]
    rcases hde with h | ⟨h, hn⟩
    · left
      rw [hd, gmsl_mTour_coe, gmsl_lab_tour E hW.1 hW.2, gmse_good_loopNext hA hXY hg] at h
      rw [h, E.g_lab hnW.1 hnW.2]
    · right
      rw [hd, gmsl_lab_alpha E hW.1 hW.2, gmse_good_partner hA hXY hg] at h
      rw [h, E.g_lab hpW.1 hpW.2]
      refine ⟨rfl, fun hc => hn ?_⟩
      rw [hd]; exact ⟨_, hc, rfl⟩
  · -- the target is in the middle
    have hi : L < E.g e ∧ E.g e < R := by omega
    rcases hde with h | ⟨h, hn⟩
    · have hg := gmse_good_prev hA hXY hmar hi.1 hi.2
      obtain ⟨hW, hnW, -⟩ := gmse_good_W E ha hb hg
      have hnx := gmse_loopNext_loopPrev hA (E.g e)
      have h' : mTour M (↑T : Set D) (lb (loopPrev X (E.g e))) = e := by
        rw [gmsl_mTour_coe, gmsl_lab_tour E hW.1 hW.2, gmse_good_loopNext hA hXY hg, hnx, ← he]
      rw [← h'] at h
      have hdd := gmse_mTour_inj M _ hinv (fun x hx => hT x hx) h
      refine ⟨loopPrev X (E.g e), E.g e, ?_, ?_, rfl⟩
      · rw [gmsl_cutAdj_iff hA]; exact Or.inl hnx.symm
      · rw [← hdd, E.g_lab hW.1 hW.2]
    · have hg := gmse_good_partner_of hA hXY hmar hi.1 hi.2
      obtain ⟨hW, -, -⟩ := gmse_good_W E ha hb hg
      have hd' : d = lb (FK.partner X (E.g e)) := by
        have h1 : d = M.α e := by rw [h, hinv]
        have h2 : M.α (lb (E.g e)) = lb (FK.partner Y (E.g e)) := gmsl_lab_alpha E e1 e2
        rw [← he] at h2
        rw [h1, h2, gmse_good_partner hA hXY (gmse_good_of hmar (by omega) (by omega))]
      refine ⟨FK.partner X (E.g e), E.g e, ?_, ?_, rfl⟩
      · rw [gmsl_cutAdj_iff hA]
        refine Or.inr ⟨(partner_partner hA _).symm, fun hc => hn ?_⟩
        rw [hd']; exact ⟨_, hc, rfl⟩
      · rw [hd', E.g_lab hW.1 hW.2]

lemma gmse_claim2 (hLR : L ≤ R) (u v : ℤ) (h : gmse_sX X C L R u v) :
    ((u = L ∨ u = R) ∧ (v = L ∨ v = R)) ∨ gmse_sM E C L R u v := by
  obtain ⟨x, y, hxy, rfl, rfl⟩ := h
  by_cases hP : (gmse_tau L R x = L ∨ gmse_tau L R x = R) ∧
    (gmse_tau L R y = L ∨ gmse_tau L R y = R)
  · exact Or.inl hP
  right
  rw [gmsl_cutAdj_iff hA] at hxy
  unfold gmse_tau at hP
  rw [not_and_or] at hP
  rcases hP with hP | hP
  · have hg := gmse_good_of (X := X) (a0 := a0) (b0 := b0) hmar (k := x) (by omega) (by omega)
    obtain ⟨hW, hnW, hpW⟩ := gmse_good_W E ha hb hg
    rcases hxy with rfl | ⟨rfl, hn⟩
    · refine ⟨lb x, lb (loopNext X x), Or.inl ?_, by rw [E.g_lab hW.1 hW.2], by
        rw [E.g_lab hnW.1 hnW.2]⟩
      rw [gmsl_mTour_coe, gmsl_lab_tour E hW.1 hW.2, gmse_good_loopNext hA hXY hg]
    · refine ⟨lb x, lb (FK.partner X x), Or.inr ⟨?_, ?_⟩, by rw [E.g_lab hW.1 hW.2], by
        rw [E.g_lab hpW.1 hpW.2]⟩
      · rw [gmsl_lab_alpha E hW.1 hW.2, gmse_good_partner hA hXY hg]
      · rw [gmse_lab_notin hA E hT hXY ha hb hmar hC hW.1 hW.2]; exact hn
  · have hi : L < y ∧ y < R := by omega
    rcases hxy with rfl | ⟨rfl, hn⟩
    · have hg := gmse_good_prev hA hXY hmar hi.1 hi.2
      rw [loopPrev_loopNext hA] at hg
      obtain ⟨hW, hnW, -⟩ := gmse_good_W E ha hb hg
      refine ⟨lb x, lb (loopNext X x), Or.inl ?_, by rw [E.g_lab hW.1 hW.2], by
        rw [E.g_lab hnW.1 hnW.2]⟩
      rw [gmsl_mTour_coe, gmsl_lab_tour E hW.1 hW.2, gmse_good_loopNext hA hXY hg]
    · have hg := gmse_good_partner_of hA hXY hmar hi.1 hi.2
      rw [partner_partner hA] at hg
      obtain ⟨hW, hnW, hpW⟩ := gmse_good_W E ha hb hg
      refine ⟨lb x, lb (FK.partner X x), Or.inr ⟨?_, ?_⟩, by rw [E.g_lab hW.1 hW.2], by
        rw [E.g_lab hpW.1 hpW.2]⟩
      · rw [gmsl_lab_alpha E hW.1 hW.2, gmse_good_partner hA hXY hg]
      · rw [gmse_lab_notin hA E hT hXY ha hb hmar hC hW.1 hW.2]; exact hn

lemma gmse_M_LR (hLR : L ≤ R) : EqvGen (gmse_sM E C L R) L R := by
  have hLW : a - 1 ≤ L := by have := hmar L le_rfl (by omega); omega
  have hRW : R ≤ b - 1 := by have := hmar R (by omega) (by omega); omega
  have h1 := gmse_M_left hA E hT hXY ha hb hmar hC hLR (L - (a - 1)).toNat (by omega)
  have h2 := gmse_M_right hA E hT hXY ha hb hmar hC hLR (b - R).toNat (by omega)
  rw [show a - 1 + ((L - (a - 1)).toNat : ℤ) = L by omega] at h1
  rw [show b - ((b - R).toNat : ℤ) = R by omega] at h2
  have h := EqvGen.trans _ _ _ (EqvGen.symm _ _ h1) (EqvGen.symm _ _ h2)
  rw [gmse_proj _ (fun d => gmse_tau L R (E.g d)) lb (gmse_M_tau hA E hT hXY ha hb hmar hC hLR)]
    at h
  have e1 : gmse_tau L R (E.g (lb L)) = L := by
    rw [E.g_lab hLW (by omega)]; unfold gmse_tau; omega
  have e2 : gmse_tau L R (E.g (lb R)) = R := by
    rw [E.g_lab (by omega) hRW]; unfold gmse_tau; omega
  rw [e1, e2] at h
  exact h

/-- **Transfer of the simple-cycle condition** to the finite map of a closed window, assuming the
two ends `L`, `R` are cut-connected in the infinite map. -/
theorem gmse_transfer (hLR : L ≤ R) (hE : EqvGen (cutAdj WM WT C) L R) :
    IsSimpleCycle WM WT Set.Finite C ↔ IsSimpleCycle M (↑T : Set D) (rootBd r) (lb '' C) := by
  have hinv := E.planar.2.1
  have hLW : a - 1 ≤ L := by have := hmar L le_rfl (by omega); omega
  have hRW : R ≤ b - 1 := by have := hmar R (by omega) (by omega); omega
  set s := gmse_sX X C L R with hs
  have hprojX := gmse_proj (cutAdj WM WT C) (gmse_tau L R) id
    (gmse_X_tau hA hXY hC hLR)
  have hprojM := gmse_proj (cutAdj M (↑T : Set D) (lb '' C)) (fun d => gmse_tau L R (E.g d)) lb
    (gmse_M_tau hA E hT hXY ha hb hmar hC hLR)
  have tL : gmse_tau L R L = L := by unfold gmse_tau; omega
  have tR : gmse_tau L R R = R := by unfold gmse_tau; omega
  have hsLR : EqvGen s L R := by
    have := (hprojX L R).1 hE; rwa [tL, tR] at this
  have heq := gmse_eqv_endpts _ _ L R (gmse_claim2 hA E hT hXY ha hb hmar hC hLR)
    (gmse_claim1 hA E hT hXY ha hb hmar hC hLR) hsLR (gmse_M_LR hA E hT hXY ha hb hmar hC hLR)
  have hEX : ∀ x y, EqvGen (cutAdj WM WT C) x y ↔ EqvGen s (gmse_tau L R x) (gmse_tau L R y) :=
    hprojX
  have hEM : ∀ x y, EqvGen (cutAdj M (↑T : Set D) (lb '' C)) x y ↔
      EqvGen s (gmse_tau L R (E.g x)) (gmse_tau L R (E.g y)) := by
    intro x y; rw [hprojM, heq]; rfl
  have rng : ∀ k, L ≤ gmse_tau L R k ∧ gmse_tau L R k ≤ R := by intro k; unfold gmse_tau; omega
  have hinX : ∀ x, x ∈ cInside WM WT Set.Finite C ↔ ¬ EqvGen s (gmse_tau L R x) L := by
    intro x
    have hxL : EqvGen (cutAdj WM WT C) x L ↔ EqvGen s (gmse_tau L R x) L := by
      rw [hEX, tL]
    rw [← hxL]
    unfold cInside cutComp
    simp only [mem_setOf_eq]
    constructor
    · intro hfin hxL'
      apply Set.Iic_infinite L
      refine hfin.subset fun k hk => ?_
      have := gmse_X_tau hA hXY hC hLR k
      unfold gmse_tau at this
      rw [show max L (min R k) = L by simp only [mem_Iic] at hk; omega] at this
      exact EqvGen.trans _ _ _ hxL' (EqvGen.symm _ _ this)
    · intro hn
      refine (Set.finite_Icc L R).subset fun k hk => ?_
      simp only [mem_setOf_eq] at hk
      simp only [mem_Icc]
      by_contra hc
      apply hn
      have := gmse_X_tau hA hXY hC hLR k
      unfold gmse_tau at this
      rcases lt_or_ge k L with h | h
      · rw [show max L (min R k) = L by omega] at this
        exact EqvGen.trans _ _ _ hk this
      · rw [show max L (min R k) = R by omega] at this
        exact EqvGen.trans _ _ _ hk (EqvGen.trans _ _ _ this (EqvGen.symm _ _ hE))
  have hinM : ∀ d, d ∈ cInside M (↑T : Set D) (rootBd r) (lb '' C) ↔
      ¬ EqvGen s (gmse_tau L R (E.g d)) L := by
    intro d
    unfold cInside cutComp rootBd
    simp only [mem_setOf_eq]
    rw [hEM, E.g_root]
    have : gmse_tau L R (a - 1) = L := by unfold gmse_tau; omega
    rw [this]
  rw [gmse_reform WM WT Set.Finite C (gmse_tau L R) s L R hLR hEX hinX
      (fun u h1 h2 => ⟨u, by unfold gmse_tau; omega⟩) rng,
    gmse_reform M (↑T : Set D) (rootBd r) (lb '' C) (fun d => gmse_tau L R (E.g d)) s L R hLR hEM hinM
      (fun u h1 h2 => ⟨lb u, by rw [E.g_lab (by omega) (by omega)]; unfold gmse_tau; omega⟩)
      (fun d => rng _)]
  have hgood : ∀ c ∈ C, gmse_good X a0 b0 c := fun c hc => by
    have := hC hc; simp only [mem_Icc] at this
    exact gmse_good_of hmar (by omega) (by omega)
  have hαM : ∀ c ∈ C, M.α (lb c) = lb (FK.partner X c) ∧
      (a - 1 ≤ FK.partner X c ∧ FK.partner X c ≤ b - 1) ∧ E.g (lb c) = c := by
    intro c hc
    obtain ⟨hW, -, hpW⟩ := gmse_good_W E ha hb (hgood c hc)
    exact ⟨by rw [gmsl_lab_alpha E hW.1 hW.2, gmse_good_partner hA hXY (hgood c hc)], hpW,
      E.g_lab hW.1 hW.2⟩
  have iff1 : C.Nonempty ↔ (lb '' C).Nonempty := Set.image_nonempty.symm
  have iff2 : (∀ d ∈ C, (wordMap X).α d ∈ C) ↔ ∀ d ∈ lb '' C, M.α d ∈ lb '' C := by
    constructor
    · rintro h _ ⟨c, hc, rfl⟩
      rw [(hαM c hc).1]; exact ⟨_, by rw [← gmsl_word_alpha hA]; exact h c hc, rfl⟩
    · intro h c hc
      have := h _ ⟨c, hc, rfl⟩
      rw [(hαM c hc).1, gmse_lab_notin hA E hT hXY ha hb hmar hC (hαM c hc).2.1.1
        (hαM c hc).2.1.2] at this
      rwa [gmsl_word_alpha hA]
  have iff3 : (∀ d ∈ C, (¬ EqvGen s (gmse_tau L R d) L ↔ EqvGen s (gmse_tau L R ((wordMap X).α d)) L)) ↔
      ∀ d ∈ lb '' C, (¬ EqvGen s (gmse_tau L R (E.g d)) L ↔
        EqvGen s (gmse_tau L R (E.g (M.α d))) L) := by
    constructor
    · rintro h _ ⟨c, hc, rfl⟩
      rw [(hαM c hc).1, (hαM c hc).2.2, E.g_lab (hαM c hc).2.1.1 (hαM c hc).2.1.2,
        ← gmsl_word_alpha hA]
      exact h c hc
    · intro h c hc
      have := h _ ⟨c, hc, rfl⟩
      rw [(hαM c hc).1, (hαM c hc).2.2, E.g_lab (hαM c hc).2.1.1 (hαM c hc).2.1.2,
        ← gmsl_word_alpha hA] at this
      exact this
  rw [iff1, iff2, iff3]

end Transfer

end MapLink
end GMS
