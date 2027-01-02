import GMSConeTimes.MapLink4Core

/-!
# Simple cycles (bond form) versus genuine cycles: the core planar-duality argument

For a planar map `M` and an edge set `C`, let `cs C` be the number of classes of the dual
component relation of the complement of `C` (`gmse_Rd`). Then `C` is (the edge set of) a genuine
simple cycle iff `cs C = 2` and no edge of `C` has both darts in the same class.
-/

open Sheffield Sheffield.Proved Sheffield.Proved.MapAux Set Relation

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

section Core
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- Number of classes of the dual component relation of the complement of `C`. -/
def gmse_cs (C : Finset D) : ℕ := Nat.card (Quot (gmse_Rd M (C : Set D)))

lemma gmse_cs_dual (C : Finset D) :
    gmse_cs M C = M.dual.numComponents (Finset.univ \ C) := by
  unfold gmse_cs CombMap.numComponents
  apply card_quot_congr
  · rintro a b (h | ⟨h1, h2⟩)
    · exact EqvGen.rel _ _ (Or.inl h)
    · exact EqvGen.rel _ _ (Or.inr ⟨by simpa using h1, h2⟩)
  · rintro a b (h | ⟨h1, h2⟩)
    · exact EqvGen.rel _ _ (Or.inl h)
    · exact EqvGen.rel _ _ (Or.inr ⟨by simpa using h1, h2⟩)

lemma gmse_euler (hM : M.IsPlanar) (C : Finset D) (hC : M.EdgeClosed C) :
    2 * (gmse_cs M C : ℤ) + 2 * M.numVertices = 2 * M.numComponents C + C.card + 2 := by
  obtain ⟨h1, h2⟩ := euler_pair M hM C hC
  rw [← gmse_cs_dual] at h2
  have h3 := card_eq_two_mul_numEdges M hM.1 hM.2.1
  have h4 := hM.2.2.2
  have h5 : ((Finset.univ \ C).card : ℤ) = Fintype.card D - C.card := by
    rw [Finset.card_univ_sdiff, Nat.cast_sub (Finset.card_le_univ C)]
  rw [h5, h3] at h2
  push_cast at h2
  linarith

lemma gmse_cs_ins (hinv : ∀ d, M.α (M.α d) = d) (C' : Finset D) (e : D) (he : e ∉ C') :
    gmse_cs M C' = Nat.card (Quot (addP (gmse_Rd M
      ((insert e (insert (M.α e) C') : Finset D) : Set D)) e (M.α e))) := by
  unfold gmse_cs
  apply card_quot_congr
  · rintro a b (h | ⟨ha, rfl⟩)
    · exact EqvGen.rel _ _ (Or.inl (Or.inl h))
    · by_cases h1 : a = e
      · subst h1; exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      · by_cases h2 : a = M.α e
        · subst h2; rw [hinv]; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
        · refine EqvGen.rel _ _ (Or.inl (Or.inr ⟨?_, rfl⟩))
          simp only [Finset.mem_coe, Finset.mem_insert, not_or]
          exact ⟨h1, h2, by simpa using ha⟩
  · rintro a b ((h | ⟨ha, rfl⟩) | ⟨rfl, rfl⟩)
    · exact EqvGen.rel _ _ (Or.inl h)
    · refine EqvGen.rel _ _ (Or.inr ⟨?_, rfl⟩)
      simp only [Finset.mem_coe, Finset.mem_insert, not_or] at ha
      simpa using ha.2.2
    · exact EqvGen.rel _ _ (Or.inr ⟨by simpa using he, rfl⟩)

lemma gmse_cs_mono {A B : Finset D} (h : A ⊆ B) : gmse_cs M A ≤ gmse_cs M B := by
  unfold gmse_cs
  refine card_quot_le (fun a b hab => EqvGen.rel _ _ ?_)
  rcases hab with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨fun h' => h1 (Finset.mem_coe.2 (h (Finset.mem_coe.1 h'))), h2⟩

lemma gmse_cs_empty (hM : M.IsPlanar) : gmse_cs M ∅ = 1 := by
  have hc := hM.2.2.1
  unfold CombMap.IsConnected at hc
  obtain ⟨hne, hall⟩ := card_quot_eq_one_iff.1 hc
  unfold gmse_cs
  refine card_quot_eq_one_iff.2 ⟨hne, fun a b => eqvGen_of_imp ?_ (hall a b)⟩
  rintro x y (rfl | rfl)
  · refine EqvGen.trans _ (M.α x) _ (EqvGen.rel _ _ (Or.inr ⟨by simp, rfl⟩))
      (EqvGen.rel _ _ (Or.inl ?_))
    rw [hM.2.1]
  · exact EqvGen.rel _ _ (Or.inr ⟨by simp, rfl⟩)

lemma gmse_comp_empty : M.numComponents ∅ = M.numVertices := by
  unfold CombMap.numComponents CombMap.numVertices
  apply card_quot_congr
  · rintro x y (h | ⟨h, -⟩)
    · exact EqvGen.rel _ _ h
    · simp at h
  · intro x y h; exact EqvGen.rel _ _ (Or.inl h)

lemma gmse_split (hinv : ∀ d, M.α (M.α d) = d) (C : Finset D) (hC : M.EdgeClosed C) {d : D}
    (hd : d ∈ C) : ∃ C' : Finset D, M.EdgeClosed C' ∧ d ∉ C' ∧ M.α d ∉ C' ∧ C' ⊆ C ∧
      C = insert d (insert (M.α d) C') := by
  refine ⟨C.filter (fun x => x ≠ d ∧ x ≠ M.α d), ?_, by simp, by simp,
    Finset.filter_subset _ _, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hC x hx.1, fun h => hx.2.2 ?_, fun h => hx.2.1 ?_⟩
    · rw [← h, hinv]
    · have := congrArg M.α h; simpa [hinv] using this
  · ext x
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hx
      by_cases h1 : x = d
      · exact Or.inl h1
      by_cases h2 : x = M.α d
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
    · rintro (rfl | rfl | ⟨hx, -⟩)
      · exact hd
      · exact hC _ hd
      · exact hx

/-- The edges `c 0, …, c (k-1)`. -/
def gmse_P (c : ℕ → D) : ℕ → Finset D
  | 0 => ∅
  | k + 1 => insert (c k) (insert (M.α (c k)) (gmse_P c k))

lemma gmse_mem_P (c : ℕ → D) (k : ℕ) (x : D) :
    x ∈ gmse_P M c k ↔ ∃ i < k, x = c i ∨ x = M.α (c i) := by
  induction k with
  | zero => simp [gmse_P]
  | succ k ih =>
    simp only [gmse_P, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact ⟨k, by omega, Or.inl h⟩
      · exact ⟨k, by omega, Or.inr h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr (Or.inr ⟨i, hi, h⟩)
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

lemma gmse_P_closed (hinv : ∀ d, M.α (M.α d) = d) (c : ℕ → D) (k : ℕ) :
    M.EdgeClosed (gmse_P M c k) := by
  intro x hx
  rw [gmse_mem_P] at hx ⊢
  obtain ⟨i, hi, h | h⟩ := hx
  · exact ⟨i, hi, Or.inr (by rw [h])⟩
  · exact ⟨i, hi, Or.inl (by rw [h, hinv])⟩

/-- Cycle data: a closed walk `c` of length `n` with distinct vertices. -/
def gmse_CycD (n : ℕ) (c : ℕ → D) : Prop :=
  1 ≤ n ∧ (∀ i < n, gmse_SameV M (M.α (c i)) (c ((i + 1) % n))) ∧
    (∀ i < n, ∀ j < n, gmse_SameV M (c i) (c j) → i = j) ∧
    (∀ i < n, ∀ j < n, c i ≠ M.α (c j))

lemma gmse_isGenCycle_iff (C : Set D) : IsGenCycle M C ↔
    ∃ n c, gmse_CycD M n c ∧ C = {x | ∃ i < n, x = c i ∨ x = M.α (c i)} := by
  constructor
  · rintro ⟨n, hn, c, h1, h2, h3, h4⟩; exact ⟨n, c, ⟨hn, h2, h3, h4⟩, h1⟩
  · rintro ⟨n, c, ⟨hn, h2, h3, h4⟩, h1⟩; exact ⟨n, hn, c, h1, h2, h3, h4⟩

lemma gmse_chain (hM : M.IsPlanar) (n : ℕ) (c : ℕ → D) (hc : gmse_CycD M n c) :
    ∀ k, k + 1 ≤ n → M.numComponents (gmse_P M c k) + k = M.numVertices ∧
      (gmse_P M c k).card = 2 * k := by
  obtain ⟨hn, h2, h3, h4⟩ := hc
  have hinv := hM.2.1
  have hfp := hM.1
  intro k
  induction k with
  | zero => intro _; simp [gmse_P, gmse_comp_empty]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hnot : c k ∉ gmse_P M c k := by
      rw [gmse_mem_P]
      rintro ⟨i, hi, h | h⟩
      · have := h3 k (by omega) i (by omega) (by rw [h]; exact gmse_sameV_refl M _)
        omega
      · exact h4 k (by omega) i (by omega) h
    have hQ : ∀ i < k, ¬ gmse_SameV M (c i) (c (k + 1)) ∧
        ¬ gmse_SameV M (M.α (c i)) (c (k + 1)) := by
      intro i hi
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := h3 i (by omega) (k + 1) (by omega) h; omega
      · have e := h2 i (by omega)
        rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)] at e
        have := h3 (i + 1) (by omega) (k + 1) (by omega)
          (gmse_sameV_trans M (gmse_sameV_symm M e) h)
        omega
    have hrel : ¬ EqvGen (compRel M (gmse_P M c k)) (c k) (M.α (c k)) := by
      intro h
      have inv := eqvGen_invariant (fun z => gmse_SameV M z (c (k + 1))) ?_ h
      · have e := h2 k (by omega)
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < n)] at e
        have := h3 k (by omega) (k + 1) (by omega) (inv.2 e)
        omega
      · rintro a b (rfl | ⟨ha, rfl⟩)
        · exact ⟨fun h => gmse_sameV_trans M (gmse_sameV_symm M (gmse_sameV_sigma M a)) h,
            fun h => gmse_sameV_trans M (gmse_sameV_sigma M a) h⟩
        · rw [gmse_mem_P] at ha
          obtain ⟨i, hi, rfl | rfl⟩ := ha
          · exact iff_of_false (hQ i hi).1 (hQ i hi).2
          · rw [hinv]; exact iff_of_false (hQ i hi).2 (hQ i hi).1
    have hcomp := comp_insert M hinv (gmse_P M c k) (c k)
    have hadd := card_addP hrel
    have hcard := card_ins M hfp hinv (gmse_P M c k) (gmse_P_closed M hinv c k) (c k) hnot
    have hnc : M.numComponents (gmse_P M c k) = Nat.card (Quot (compRel M (gmse_P M c k))) :=
      rfl
    refine ⟨?_, ?_⟩
    · show M.numComponents (insert (c k) (insert (M.α (c k)) (gmse_P M c k))) + (k + 1) = _
      rw [hcomp]
      omega
    · show (insert (c k) (insert (M.α (c k)) (gmse_P M c k))).card = _
      rw [hcard, ih2]; ring

lemma gmse_cycle_props (hM : M.IsPlanar) (n : ℕ) (c : ℕ → D) (hc : gmse_CycD M n c) :
    gmse_cs M (gmse_P M c n) = 2 ∧
      ¬ EqvGen (gmse_Rd M (gmse_P M c n : Set D)) (c (n - 1)) (M.α (c (n - 1))) := by
  have hinv := hM.2.1
  have hfp := hM.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hc.1; omega⟩
  obtain ⟨hc1, hc2⟩ := gmse_chain M hM (m + 1) c hc m le_rfl
  obtain ⟨hn, h2, h3, h4⟩ := hc
  rw [Nat.add_sub_cancel]
  have hnot : c m ∉ gmse_P M c m := by
    rw [gmse_mem_P]
    rintro ⟨i, hi, h | h⟩
    · have := h3 m (by omega) i (by omega) (by rw [h]; exact gmse_sameV_refl M _); omega
    · exact h4 m (by omega) i (by omega) h
  have hpath : ∀ i ≤ m, EqvGen (compRel M (gmse_P M c m)) (c 0) (c i) := by
    intro i
    induction i with
    | zero => intro _; exact EqvGen.refl _
    | succ i ih =>
      intro hi
      have e := h2 i (by omega)
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)] at e
      refine EqvGen.trans _ _ _ (ih (by omega)) (EqvGen.trans _ (M.α (c i)) _
        (EqvGen.rel _ _ (Or.inr ⟨?_, rfl⟩))
        (gmse_sameV_eqv M (r := compRel M (gmse_P M c m)) (fun x => Or.inl rfl) e))
      rw [gmse_mem_P]; exact ⟨i, by omega, Or.inl rfl⟩
  have hlast : EqvGen (compRel M (gmse_P M c m)) (c m) (M.α (c m)) := by
    have e := h2 m (by omega)
    rw [Nat.mod_self] at e
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (hpath m le_rfl))
      (EqvGen.symm _ _ (gmse_sameV_eqv M (r := compRel M (gmse_P M c m))
        (fun x => Or.inl rfl) e))
  have hcomp := comp_insert M hinv (gmse_P M c m) (c m)
  rw [card_addP_of_rel hlast] at hcomp
  have hcard := card_ins M hfp hinv (gmse_P M c m) (gmse_P_closed M hinv c m) (c m) hnot
  have E1 := gmse_euler M hM (gmse_P M c (m + 1)) (gmse_P_closed M hinv c (m + 1))
  have E0 := gmse_euler M hM (gmse_P M c m) (gmse_P_closed M hinv c m)
  have hPs : gmse_P M c (m + 1) = insert (c m) (insert (M.α (c m)) (gmse_P M c m)) := rfl
  rw [hPs, hcomp, hcard] at E1
  have hnc : M.numComponents (gmse_P M c m) = Nat.card (Quot (compRel M (gmse_P M c m))) := rfl
  rw [← hnc] at E1
  push_cast at E1
  have hcs2 : gmse_cs M (gmse_P M c (m + 1)) = 2 := by
    rw [hPs]; omega
  refine ⟨hcs2, fun h => ?_⟩
  have h' : EqvGen (gmse_Rd M ((insert (c m) (insert (M.α (c m)) (gmse_P M c m)) : Finset D) :
      Set D)) (c m) (M.α (c m)) := h
  have hi := gmse_cs_ins M hinv (gmse_P M c m) (c m) hnot
  rw [card_addP_of_rel h'] at hi
  have : gmse_cs M (gmse_P M c m) = 2 := hi.trans hcs2
  omega

lemma gmse_addmod {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma gmse_rot (n : ℕ) (c : ℕ → D) (hc : gmse_CycD M n c) (j : ℕ) (hj : j < n) :
    ∃ c' : ℕ → D, gmse_CycD M n c' ∧ gmse_P M c' n = gmse_P M c n ∧ c' (n - 1) = c j := by
  obtain ⟨hn, h2, h3, h4⟩ := hc
  obtain ⟨j', hj'n, hjj⟩ : ∃ j', j' < n ∧ (j' + (n - 1)) % n = j := by
    refine ⟨(j + 1) % n, Nat.mod_lt _ (by omega), ?_⟩
    rcases Nat.lt_or_ge (j + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have : j + 1 = n := by omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun i => c ((j' + i) % n), ⟨hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have := h2 ((j' + i) % n) (Nat.mod_lt _ (by omega))
    show gmse_SameV M (M.α (c ((j' + i) % n))) (c ((j' + (i + 1) % n) % n))
    rw [Nat.add_mod_mod]
    rw [Nat.mod_add_mod, add_assoc] at this
    exact this
  · intro i hi k hk h
    have := h3 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
    rw [gmse_addmod hj'n hi, gmse_addmod hj'n hk] at this
    split_ifs at this <;> omega
  · intro i hi k hk
    exact h4 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))
  · ext x
    rw [gmse_mem_P, gmse_mem_P]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨(j' + i) % n, Nat.mod_lt _ (by omega), h⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨i, hi, e⟩ : ∃ i < n, (j' + i) % n = k := by
        by_cases h1 : j' ≤ k
        · exact ⟨k - j', by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
        · refine ⟨k + n - j', by omega, ?_⟩
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨i, hi, ?_⟩
      show x = c ((j' + i) % n) ∨ x = M.α (c ((j' + i) % n))
      rw [e]; exact h
  · show c ((j' + (n - 1)) % n) = c j
    rw [hjj]

lemma gmse_cycle_props_all (hM : M.IsPlanar) (n : ℕ) (c : ℕ → D) (hc : gmse_CycD M n c) :
    gmse_cs M (gmse_P M c n) = 2 ∧
      ∀ j < n, ¬ EqvGen (gmse_Rd M (gmse_P M c n : Set D)) (c j) (M.α (c j)) := by
  refine ⟨(gmse_cycle_props M hM n c hc).1, fun j hj => ?_⟩
  obtain ⟨c', hc', hP, hcj⟩ := gmse_rot M n c hc j hj
  have := (gmse_cycle_props M hM n c' hc').2
  rwa [hP, hcj] at this

/-! ### Walks -/

/-- Vertex representatives of a walk: `vt 0 = a`, `vt (i+1) = α (w i)`. -/
def gmse_vt (a : D) (w : ℕ → D) : ℕ → D
  | 0 => a
  | i + 1 => M.α (w i)

/-- A walk from the vertex of `a` to the vertex of `b` along edges `w 0, …, w (m-1)` of `C'`. -/
def gmse_IsWalk (C' : Finset D) (a b : D) (m : ℕ) (w : ℕ → D) : Prop :=
  (∀ i < m, w i ∈ C') ∧ (∀ i < m, gmse_SameV M (gmse_vt M a w i) (w i)) ∧
    gmse_SameV M (gmse_vt M a w m) b

lemma gmse_walk_of_rtg (C' : Finset D) {a b : D}
    (h : ReflTransGen (fun x y => gmse_SameV M x y ∨ (x ∈ C' ∧ M.α x = y)) a b) :
    ∃ m w, gmse_IsWalk M C' a b m w := by
  induction h with
  | refl => exact ⟨0, fun _ => a, by simp, by simp, gmse_sameV_refl M a⟩
  | @tail y z _ hyz ih =>
    obtain ⟨m, w, h1, h2, h3⟩ := ih
    rcases hyz with hs | ⟨hy, rfl⟩
    · exact ⟨m, w, h1, h2, gmse_sameV_trans M h3 hs⟩
    · have hv : ∀ i ≤ m, gmse_vt M a (fun i => if i < m then w i else y) i =
          gmse_vt M a w i := by
        intro i hi
        cases i with
        | zero => rfl
        | succ i => simp [gmse_vt, show i < m by omega]
      refine ⟨m + 1, fun i => if i < m then w i else y, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp only; split_ifs with h
        · exact h1 i h
        · exact hy
      · rw [hv i (by omega)]; simp only
        split_ifs with h
        · exact h2 i h
        · have : i = m := by omega
          subst this; exact h3
      · simpa [gmse_vt] using gmse_sameV_refl M (M.α y)

lemma gmse_splice (C' : Finset D) {a b : D} {m : ℕ} {w : ℕ → D}
    (hw : gmse_IsWalk M C' a b m w) {i k : ℕ} (hik : i < k) (hkm : k ≤ m)
    (hs : gmse_SameV M (gmse_vt M a w i) (gmse_vt M a w k)) :
    gmse_IsWalk M C' a b (m - (k - i)) (fun t => if t < i then w t else w (t + (k - i))) := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hv : ∀ t, gmse_vt M a (fun t => if t < i then w t else w (t + (k - i))) t =
      if t ≤ i then gmse_vt M a w t else gmse_vt M a w (t + (k - i)) := by
    intro t
    cases t with
    | zero => simp [gmse_vt]
    | succ s =>
      by_cases hs : s < i
      · simp [gmse_vt, hs, show s + 1 ≤ i by omega]
      · simp only [gmse_vt, hs, ite_false, show ¬ (s + 1 ≤ i) by omega]
        rw [show s + 1 + (k - i) = (s + (k - i)) + 1 by omega]
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · simp only; split_ifs
    · exact h1 t (by omega)
    · exact h1 _ (by omega)
  · rw [hv t]; simp only
    split_ifs with ha hb hb
    · exact h2 t (by omega)
    · have e : t + (k - i) = k := by omega
      have e2 : t = i := by omega
      rw [e]; rw [e2]; exact gmse_sameV_trans M hs (h2 k (by omega))
    · omega
    · exact h2 _ (by omega)
  · rw [hv]
    split_ifs with ha
    · have e : k = m := by omega
      rw [show m - (k - i) = i by omega]
      rw [e] at hs
      exact gmse_sameV_trans M hs h3
    · rw [show m - (k - i) + (k - i) = m by omega]; exact h3

lemma gmse_min_walk (C' : Finset D) {a b : D} (hex : ∃ m w, gmse_IsWalk M C' a b m w) :
    ∃ m w, gmse_IsWalk M C' a b m w ∧
      ∀ i ≤ m, ∀ k ≤ m, gmse_SameV M (gmse_vt M a w i) (gmse_vt M a w k) → i = k := by
  classical
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w, hw, fun i hi k hk hs => ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.find_min' hex ⟨_, gmse_splice M C' hw h hk hs⟩
    omega
  · have := Nat.find_min' hex ⟨_, gmse_splice M C' hw h hi (gmse_sameV_symm M hs)⟩
    omega

/-- `c 0 = d`, `c (i+1) = w i`. -/
def gmse_cons (d : D) (w : ℕ → D) : ℕ → D
  | 0 => d
  | i + 1 => w i

/-- The vertex index of `gmse_cons d w i` along the walk. -/
def gmse_pr (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => i

lemma gmse_pr_le {m i : ℕ} (h : i ≤ m) : gmse_pr m i ≤ m := by
  cases i with
  | zero => exact le_rfl
  | succ i => show i ≤ m; omega

lemma gmse_pr_inj {m i k : ℕ} (hi : i ≤ m) (hk : k ≤ m) (h : gmse_pr m i = gmse_pr m k) :
    i = k := by
  cases i with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => change m = k at h; omega
  | succ i =>
    cases k with
    | zero => change i = m at h; omega
    | succ k => change i = k at h; omega

lemma gmse_rtg_symm {r : D → D → Prop} (hs : ∀ x y, r x y → r y x) {x y : D}
    (h : ReflTransGen r x y) : ReflTransGen r y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hs _ _ hbc) ih

/-! ### The core equivalence -/

theorem gmse_core_fwd (hM : M.IsPlanar) (C : Finset D) (hC : M.EdgeClosed C)
    (h2 : gmse_cs M C = 2) (hno : ∀ d ∈ C, ¬ EqvGen (gmse_Rd M (C : Set D)) d (M.α d)) :
    IsGenCycle M (C : Set D) := by
  have hinv := hM.2.1
  have hfp := hM.1
  obtain ⟨d, hd⟩ : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; rw [gmse_cs_empty M hM] at h2; omega
  -- removing one edge
  have hremove : ∀ f ∈ C, ∃ C'', M.EdgeClosed C'' ∧ f ∉ C'' ∧ M.α f ∉ C'' ∧ C'' ⊆ C ∧
      C = insert f (insert (M.α f) C'') ∧ gmse_cs M C'' = 1 := by
    intro f hf
    obtain ⟨C'', hC'', hfC'', hafC'', hsub'', hCeq''⟩ := gmse_split M hinv C hC hf
    refine ⟨C'', hC'', hfC'', hafC'', hsub'', hCeq'', ?_⟩
    have h1 := gmse_cs_ins M hinv C'' f hfC''
    rw [← hCeq''] at h1
    have h3 := card_addP (hno f hf)
    unfold gmse_cs at h2 h1 ⊢; omega
  obtain ⟨C', hC', hdC', hadC', hsub, hCeq, hcs'⟩ := hremove d hd
  have hcomp_eq : M.numComponents C = M.numComponents C' := by
    have E1 := gmse_euler M hM C hC
    have E0 := gmse_euler M hM C' hC'
    have hc := card_ins M hfp hinv C' hC' d hdC'
    rw [← hCeq] at hc
    omega
  have hconn : EqvGen (compRel M C') d (M.α d) := by
    by_contra hn
    have h1 := comp_insert M hinv C' d
    rw [← hCeq] at h1
    have h3 := card_addP hn
    have : M.numComponents C' = Nat.card (Quot (compRel M C')) := rfl
    omega
  have hWs : ∀ x y, (gmse_SameV M x y ∨ (x ∈ C' ∧ M.α x = y)) →
      (gmse_SameV M y x ∨ (y ∈ C' ∧ M.α y = x)) := by
    rintro x y (h | ⟨hx, rfl⟩)
    · exact Or.inl (gmse_sameV_symm M h)
    · exact Or.inr ⟨hC' x hx, hinv x⟩
  have hrtg : ∀ x y, EqvGen (compRel M C') x y →
      ReflTransGen (fun x y => gmse_SameV M x y ∨ (x ∈ C' ∧ M.α x = y)) x y := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | ⟨hx, rfl⟩
      · exact ReflTransGen.single (Or.inl (gmse_sameV_sigma M x))
      · exact ReflTransGen.single (Or.inr ⟨hx, rfl⟩)
    | refl x => exact ReflTransGen.refl
    | symm x y _ ih => exact gmse_rtg_symm hWs ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hex : ∃ m w, gmse_IsWalk M C' (M.α d) d m w :=
    gmse_walk_of_rtg M C' (hrtg _ _ (EqvGen.symm _ _ hconn))
  obtain ⟨m, w, ⟨hw1, hw2, hw3⟩, hdv⟩ := gmse_min_walk M C' hex
  have hva : ∀ i, M.α (gmse_cons d w i) = gmse_vt M (M.α d) w i := by
    intro i; cases i <;> rfl
  have hcv : ∀ i ≤ m, gmse_SameV M (gmse_cons d w i) (gmse_vt M (M.α d) w (gmse_pr m i)) := by
    intro i hi
    cases i with
    | zero => exact gmse_sameV_symm M hw3
    | succ i => exact gmse_sameV_symm M (hw2 i (by omega))
  have H2 : ∀ i < m + 1, gmse_SameV M (M.α (gmse_cons d w i))
      (gmse_cons d w ((i + 1) % (m + 1))) := by
    intro i hi
    rw [hva]
    rcases Nat.lt_or_ge i m with h | h
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)]; exact hw2 i h
    · have : i = m := by omega
      subst this; rw [Nat.mod_self]; exact hw3
  have H3 : ∀ i < m + 1, ∀ k < m + 1, gmse_SameV M (gmse_cons d w i) (gmse_cons d w k) →
      i = k := by
    intro i hi k hk h
    have := hdv _ (gmse_pr_le (by omega : i ≤ m)) _ (gmse_pr_le (by omega : k ≤ m))
      (gmse_sameV_trans M (gmse_sameV_symm M (hcv i (by omega)))
        (gmse_sameV_trans M h (hcv k (by omega))))
    exact gmse_pr_inj (by omega) (by omega) this
  have H4 : ∀ i < m + 1, ∀ k < m + 1, gmse_cons d w i ≠ M.α (gmse_cons d w k) := by
    intro i hi k hk h
    cases i with
    | zero =>
      cases k with
      | zero => exact hfp d h.symm
      | succ k =>
        have h' : d = M.α (w k) := h
        have : w k = M.α d := by rw [h', hinv]
        exact hadC' (by rw [← this]; exact hw1 k (by omega))
    | succ i =>
      cases k with
      | zero =>
        have h' : w i = M.α d := h
        exact hadC' (by rw [← h']; exact hw1 i (by omega))
      | succ k =>
        have h' : w i = M.α (w k) := h
        have e1 : gmse_SameV M (gmse_vt M (M.α d) w i) (gmse_vt M (M.α d) w (k + 1)) := by
          have := hw2 i (by omega); rw [h'] at this; exact this
        have := hdv i (by omega) (k + 1) (by omega) e1
        subst this
        have e2 : gmse_SameV M (gmse_vt M (M.α d) w k) (gmse_vt M (M.α d) w (k + 2)) := by
          have := hw2 k (by omega)
          show gmse_SameV M _ (M.α (w (k + 1)))
          rw [h', hinv]; exact this
        have := hdv k (by omega) (k + 2) (by omega) e2
        omega
  have hcyc : gmse_CycD M (m + 1) (gmse_cons d w) := ⟨by omega, H2, H3, H4⟩
  have hsub0 : gmse_P M (gmse_cons d w) (m + 1) ⊆ C := by
    intro x hx
    rw [gmse_mem_P] at hx
    obtain ⟨i, hi, rfl | rfl⟩ := hx
    · cases i with
      | zero => exact hd
      | succ i => exact hsub (hw1 i (by omega))
    · cases i with
      | zero => exact hC d hd
      | succ i => exact hsub (hC' _ (hw1 i (by omega)))
  obtain ⟨hcs0, -⟩ := gmse_cycle_props_all M hM (m + 1) (gmse_cons d w) hcyc
  have hsup : C ⊆ gmse_P M (gmse_cons d w) (m + 1) := by
    intro f hf
    by_contra hfn
    obtain ⟨C'', hC'', hfC'', hafC'', hsub'', hCeq'', hcs''⟩ := hremove f hf
    have hle : gmse_P M (gmse_cons d w) (m + 1) ⊆ C'' := by
      intro x hx
      have hxC := hsub0 hx
      rw [hCeq''] at hxC
      rcases Finset.mem_insert.1 hxC with rfl | hx2
      · exact absurd hx hfn
      · rcases Finset.mem_insert.1 hx2 with rfl | hx3
        · exact absurd (by simpa [hinv] using gmse_P_closed M hinv _ _ _ hx) hfn
        · exact hx3
    have := gmse_cs_mono M hle
    omega
  have hCeq0 : C = gmse_P M (gmse_cons d w) (m + 1) := Finset.Subset.antisymm hsup hsub0
  refine (gmse_isGenCycle_iff M _).2 ⟨m + 1, gmse_cons d w, hcyc, ?_⟩
  ext x
  show x ∈ C ↔ _
  rw [hCeq0, gmse_mem_P]
  exact Iff.rfl

theorem gmse_core_bwd (hM : M.IsPlanar) (C : Finset D) (h : IsGenCycle M (C : Set D)) :
    M.EdgeClosed C ∧ gmse_cs M C = 2 ∧
      ∀ d ∈ C, ¬ EqvGen (gmse_Rd M (C : Set D)) d (M.α d) := by
  obtain ⟨n, c, hc, hC⟩ := (gmse_isGenCycle_iff M _).1 h
  have hinv := hM.2.1
  have hCP : C = gmse_P M c n := by
    ext x; rw [gmse_mem_P]; exact Finset.mem_coe.symm.trans (Set.ext_iff.1 hC x)
  subst hCP
  obtain ⟨h2, hj⟩ := gmse_cycle_props_all M hM n c hc
  refine ⟨gmse_P_closed M hinv c n, h2, fun d hd => ?_⟩
  rw [gmse_mem_P] at hd
  obtain ⟨j, hj', rfl | rfl⟩ := hd
  · exact hj j hj'
  · rw [hinv]; exact fun h => hj j hj' (EqvGen.symm _ _ h)

/-- **Core theorem** (planar duality, finite form): an edge set `C` is a genuine simple cycle iff
the dual components of its complement are exactly two, and no edge of `C` has both sides in the
same dual component. -/
theorem gmse_core (hM : M.IsPlanar) (C : Finset D) :
    (M.EdgeClosed C ∧ gmse_cs M C = 2 ∧
      ∀ d ∈ C, ¬ EqvGen (gmse_Rd M (C : Set D)) d (M.α d)) ↔ IsGenCycle M (C : Set D) :=
  ⟨fun ⟨a, b, c⟩ => gmse_core_fwd M hM C a b c, gmse_core_bwd M hM C⟩

/-- The core theorem for a `Set` of darts. -/
theorem gmse_core_set (hM : M.IsPlanar) (C : Set D) :
    ((∀ d ∈ C, M.α d ∈ C) ∧ Nat.card (Quot (gmse_Rd M C)) = 2 ∧
      ∀ d ∈ C, ¬ EqvGen (gmse_Rd M C) d (M.α d)) ↔ IsGenCycle M C := by
  classical
  have key := gmse_core M hM C.toFinset
  simp only [Set.coe_toFinset, Set.mem_toFinset, CombMap.EdgeClosed, gmse_cs] at key
  exact key

lemma gmse_ne_of_card (hM : M.IsPlanar) (C : Set D) (h : Nat.card (Quot (gmse_Rd M C)) = 2) :
    C.Nonempty := by
  rcases Set.eq_empty_or_nonempty C with rfl | hne
  · have h1 := gmse_cs_empty M hM
    unfold gmse_cs at h1
    rw [Finset.coe_empty] at h1
    omega
  · exact hne

/-- **(A)** For `C ⊆ S` (primal type), the bond-form simple cycle of `MapLink2Cycle` is exactly a
genuine simple cycle of the primal graph. -/
theorem gmse_cycle_iff_primal (hM : M.IsPlanar) (T : Set D) (hT : ∀ d ∈ T, M.α d ∈ T) (r : D)
    (C : Set D) (hC : CycType T .C C) : IsSimpleCycle M T (rootBd r) C ↔ IsGenCycle M C := by
  have hinv := hM.2.1
  have hCT : ∀ d ∈ C, d ∈ T := fun d hd => (hC d hd).2 rfl
  rw [gmse_simple_iff_card M T r C (gmse_Rd M C) (gmse_cut_eqv_C M T hinv hT C hCT),
    ← gmse_core_set M hM C]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨gmse_ne_of_card M hM C h.2.1, h⟩

/-- **(B)** For `C ⊆ S*` (dual type), the bond-form simple cycle of `MapLink2Cycle` is exactly a
genuine simple cycle of the dual graph (vertices = faces of `M`). -/
theorem gmse_cycle_iff_dual (hM : M.IsPlanar) (T : Set D) (hT : ∀ d ∈ T, M.α d ∈ T) (r : D)
    (C : Set D) (hC : CycType T .H C) : IsSimpleCycle M T (rootBd r) C ↔ IsGenCycle M.dual C := by
  have hinv := hM.2.1
  have hM' := dual_isPlanar M hM
  have hCT : ∀ d ∈ C, d ∉ T := fun d hd h => by
    have := (hC d hd).1 h; cases this
  rw [gmse_simple_iff_card M T r C (gmse_Rd M.dual C) (gmse_cut_eqv_H M T hinv hT C hCT),
    ← gmse_core_set M.dual hM' C]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨gmse_ne_of_card M.dual hM' C h.2.1, h⟩

end Core


end MapLink
end GMS
