import GMSConeTimes.MapDefs

/-!
# §2 Layer B: the loops

Assume `AllM X` (P2: every symbol is matched).
* `loopNext_m`, `loopNext_o`, `loopNext_succ`: the values of `π`.
* `loopPrev_loopNext`, `loopNext_injective`: `π` is injective.
* `TopD X o k`: `k ∈ [φ(o), o − 1]` lies in no `F`-excursion strictly inside `(φ(o), o)`.
* **`orbit_eq_top`**: for an `F`-time `o`, the orbit of `φ(o)` is `{k | TopD X o k}`. This is the
  loop `L(o)` traced by `λ` between `φ(o)` and `o`, skipping the inner bubbles.
* **`orbit_finite_iff`**: every finite orbit is `L(o)` for an `F`-time `o`, whose greatest element
  is `o − 1`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

lemma mate_of_match {m o : ℤ} (h : IsMatch X m o) : mate X m = o ∧ mate X o = m := by
  obtain ⟨h1, h2⟩ := Sheffield.Proved.AM.phi_of_isMatch h
  simp [mate, h1, h2]

lemma isFT_mate {o : ℤ} (h : IsFT X o) : mate X o = mOf X o := (mate_of_match h.match).2

lemma fictB_of {m o : ℤ} (h : IsMatch X m o) (hF : X o = .flex) : FictB X m :=
  ⟨burger_of_isMatch h, by rw [(mate_of_match h).1]; exact hF⟩

lemma not_flex_of_burger {k : ℤ} {b : Burger} (h : X k = .burger b) : X k ≠ .flex := by
  rw [h]; simp

lemma fictB_iff (hA : AllM X) {m : ℤ} :
    FictB X m ↔ ∃ o, IsMatch X m o ∧ X o = .flex := by
  constructor
  · rintro ⟨⟨b, hb⟩, hF⟩
    obtain ⟨l, hl⟩ := hA m
    have hm := matched_burger hb hl
    exact ⟨l, hm, by rw [← (mate_of_match hm).1]; exact hF⟩
  · rintro ⟨o, h, hF⟩; exact fictB_of h hF

/-- `π(m − 1) = o` at a fictional quadrilateral `(m, o)`. -/
lemma loopNext_m {m o : ℤ} (h : IsMatch X m o) (hF : X o = .flex) : loopNext X (m - 1) = o := by
  have : FictB X (m - 1 + 1) := by rw [sub_add_cancel]; exact fictB_of h hF
  simp only [loopNext, if_pos (Or.inr this), sub_add_cancel, (mate_of_match h).1]

/-- `π(o − 1) = m` at a fictional quadrilateral `(m, o)`. -/
lemma loopNext_o {m o : ℤ} (h : IsMatch X m o) (hF : X o = .flex) : loopNext X (o - 1) = m := by
  simp only [loopNext, sub_add_cancel, hF, true_or, if_true, (mate_of_match h).2]

lemma loopNext_succ {k : ℤ} (h1 : X (k + 1) ≠ .flex) (h2 : ¬ FictB X (k + 1)) :
    loopNext X k = k + 1 := by
  simp only [loopNext, if_neg (not_or.2 ⟨h1, h2⟩)]

lemma loopPrev_loopNext (hA : AllM X) (k : ℤ) : loopPrev X (loopNext X k) = k := by
  by_cases h1 : X (k + 1) = .flex
  · obtain ⟨m, hm⟩ := order_matched hA (fun b e => by rw [h1] at e; simp at e)
    have e := loopNext_o hm h1
    rw [show k = k + 1 - 1 by ring, e]
    simp only [loopPrev, if_pos (Or.inr (fictB_of hm h1)), (mate_of_match hm).1]
  · by_cases h2 : FictB X (k + 1)
    · obtain ⟨o, hm, hF⟩ := (fictB_iff hA).1 h2
      have e := loopNext_m hm hF
      rw [show k = k + 1 - 1 by ring, e]
      simp only [loopPrev, if_pos (Or.inl hF), (mate_of_match hm).2]
    · rw [loopNext_succ h1 h2]
      simp only [loopPrev, if_neg (not_or.2 ⟨h1, h2⟩), add_sub_cancel_right]

lemma loopNext_injective (hA : AllM X) : Function.Injective (loopNext X) := fun a b h => by
  rw [← loopPrev_loopNext hA a, h, loopPrev_loopNext hA b]

/-! ### The loop `L(o)` -/

/-- `k ∈ [φ(o), o − 1]` lies in no `F`-excursion strictly inside `(φ(o), o)`. -/
def TopD (X : Seq) (o k : ℤ) : Prop :=
  mOf X o ≤ k ∧ k ≤ o - 1 ∧
    ¬ ∃ i', IsFT X i' ∧ mOf X o < mOf X i' ∧ mOf X i' ≤ k ∧ k < i'

/-- An `F`-excursion starting strictly inside `(φ(o), o)` ends before `o`. -/
lemma inner_lt {o i' : ℤ} (ho : IsFT X o) (hi : IsFT X i') (h1 : mOf X o < mOf X i')
    (h2 : mOf X i' < o) : i' < o := by
  rcases excursion_laminar ho.match ho.1 hi.match hi.1 with (h | h) | ⟨-, h⟩ | ⟨h, -⟩
  · omega
  · have := hi.lt; omega
  · rcases eq_or_lt_of_le h with e | e
    · exfalso
      rw [e] at h1
      exact lt_irrefl _ h1
    · exact e
  · omega

lemma topD_m {o : ℤ} (ho : IsFT X o) : TopD X o (mOf X o) :=
  ⟨le_rfl, by have := ho.lt; omega, fun ⟨i', _, h1, h2, _⟩ => by omega⟩

lemma topD_last {o : ℤ} (ho : IsFT X o) : TopD X o (o - 1) := by
  refine ⟨by have := ho.lt; omega, le_rfl, ?_⟩
  rintro ⟨i', hi, h1, h2, h3⟩
  have := inner_lt ho hi h1 (by omega)
  omega

/-- From a top-level `k < o − 1`, `π` moves to the next top-level element. -/
theorem topD_next (hA : AllM X) {o k : ℤ} (ho : IsFT X o) (hk : TopD X o k) (hko : k ≠ o - 1) :
    TopD X o (loopNext X k) ∧ k < loopNext X k ∧
      ∀ k', k < k' → k' < loopNext X k → ¬ TopD X o k' := by
  obtain ⟨hk1, hk2, hk3⟩ := hk
  have hko' : k < o - 1 := lt_of_le_of_ne hk2 hko
  set m := mOf X o
  by_cases h1 : X (k + 1) = .flex
  · -- `k + 1` is an `F` inside `(m, o)`: impossible at top level
    exfalso
    obtain ⟨m3, hm3⟩ := order_matched hA (fun b e => by rw [h1] at e; simp at e)
    have hFT : IsFT X (k + 1) := ⟨h1, m3, hm3⟩
    have hm3e : mOf X (k + 1) = m3 := mOf_eq hm3
    have hlt3 := hm3.1
    rcases excursion_laminar ho.match ho.1 hm3 h1 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
    · omega
    · omega
    · rcases eq_or_lt_of_le h with e | e
      · have hm3' : IsMatch X (mOf X o) (k + 1) := by rw [e]; exact hm3
        have := Sheffield.isMatch_unique X ho.match hm3'
        omega
      · exact hk3 ⟨k + 1, hFT, by rw [hm3e]; exact e, by rw [hm3e]; omega, by omega⟩
    · omega
  · by_cases h2 : FictB X (k + 1)
    · obtain ⟨o3, hm3, hF3⟩ := (fictB_iff hA).1 h2
      have e := loopNext_m hm3 hF3
      rw [add_sub_cancel_right] at e
      rw [e]
      have hFT3 : IsFT X o3 := ⟨hF3, k + 1, hm3⟩
      have hm3e : mOf X o3 = k + 1 := mOf_eq hm3
      have hkm : m < k + 1 := by omega
      have ho3 : o3 < o := inner_lt ho hFT3 (by rw [hm3e]; exact hkm) (by rw [hm3e]; omega)
      have hlt : k < o3 := by have := hm3.1; omega
      refine ⟨⟨by omega, by omega, ?_⟩, hlt, fun k' hk'1 hk'2 ⟨_, _, hk'3⟩ => hk'3
        ⟨o3, hFT3, by rw [hm3e]; exact hkm, by rw [hm3e]; omega, hk'2⟩⟩
      rintro ⟨i3, hi3, h31, h32, h33⟩
      have hlt3 := hm3.1
      have hi3m := mOf_eq hi3.match
      -- an excursion containing `o3` strictly inside `(m, o)` would contain `k`
      rcases excursion_laminar hm3 hF3 hi3.match hi3.1 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · omega
      · rw [mOf_eq hi3.match] at h31 h32
        omega
      · rcases eq_or_lt_of_le h with e' | e'
        · have := Sheffield.isMatch_unique X (e' ▸ hi3.match) hm3
          omega
        · exact hk3 ⟨i3, hi3, h31, by rw [mOf_eq hi3.match]; omega, by omega⟩
    · rw [loopNext_succ h1 h2]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, fun k' h1' h2' => by omega⟩
      rintro ⟨i3, hi3, h31, h32, h33⟩
      rcases eq_or_lt_of_le h32 with e' | e'
      · -- the excursion starts at `k + 1`: then `k + 1` is a fictional burger
        apply h2
        rw [← e']
        exact fictB_of hi3.match hi3.1
      · exact hk3 ⟨i3, hi3, h31, by omega, by omega⟩

lemma topD_iterate (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    ∀ n : ℕ, TopD X o ((loopNext X)^[n] (mOf X o)) := by
  intro n
  induction n with
  | zero => exact topD_m ho
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : (loopNext X)^[n] (mOf X o) = o - 1
    · rw [h, loopNext_o ho.match ho.1]; exact topD_m ho
    · exact (topD_next hA ho ih h).1

/-- **The loop `L(o)`** is the set of top-level indices of the bubble of `o`. -/
theorem orbit_eq_top (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    orbit X (mOf X o) = {k | TopD X o k} := by
  ext k
  constructor
  · rintro ⟨n, rfl⟩; exact topD_iterate hA ho n
  · intro hk
    -- strong induction on `k − φ(o)`
    have key : ∀ d : ℕ, ∀ k, TopD X o k → k - mOf X o = d → Reach X (mOf X o) k := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k hk hd
        rcases eq_or_lt_of_le hk.1 with e | e
        · exact ⟨0, by rw [Function.iterate_zero, id, e]⟩
        · -- the previous top-level element
          set P := {j : ℤ | TopD X o j ∧ j < k}
          have hPne : P.Nonempty := ⟨mOf X o, topD_m ho, e⟩
          have hPbdd : BddAbove P := ⟨k, fun j hj => hj.2.le⟩
          have hk' := Int.csSup_mem hPne hPbdd
          set k' := sSup P
          have hk'ne : k' ≠ o - 1 := by have := hk'.2; have := hk.2.1; omega
          obtain ⟨h1, h2, h3⟩ := topD_next hA ho hk'.1 hk'ne
          have hnext : loopNext X k' = k := by
            rcases lt_trichotomy (loopNext X k') k with h | h | h
            · have := le_csSup hPbdd ⟨h1, h⟩; omega
            · exact h
            · exact absurd hk (h3 k hk'.2 h)
          have hk'2 := hk'.2
          have hk'1 := hk'.1.1
          have hlt : (k' - mOf X o).toNat < d := by omega
          obtain ⟨n, hn⟩ := ih (k' - mOf X o).toNat hlt k' hk'.1 (by omega)
          exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, hnext]⟩
    exact key (k - mOf X o).toNat k hk (by have := hk.1; omega)

lemma top_subset {o : ℤ} : {k | TopD X o k} ⊆ Icc (mOf X o) (o - 1) := fun k hk => ⟨hk.1, hk.2.1⟩

lemma orbit_finite (hA : AllM X) {o : ℤ} (ho : IsFT X o) : (orbit X (mOf X o)).Finite := by
  rw [orbit_eq_top hA ho]; exact (Set.finite_Icc _ _).subset top_subset

lemma reach_trans {a b c : ℤ} (h1 : Reach X a b) (h2 : Reach X b c) : Reach X a c := by
  obtain ⟨n, rfl⟩ := h1; obtain ⟨p, rfl⟩ := h2
  exact ⟨p + n, by rw [Function.iterate_add_apply]⟩

lemma orbit_subset {a b : ℤ} (h : Reach X a b) : orbit X b ⊆ orbit X a :=
  fun _ hc => reach_trans h hc

/-- **Every finite orbit is a loop `L(o)`.** -/
theorem orbit_finite_iff (hA : AllM X) {k : ℤ} (hfin : (orbit X k).Finite) :
    ∃ o, IsFT X o ∧ orbit X k = orbit X (mOf X o) ∧ IsGreatest (orbit X k) (o - 1) := by
  classical
  have hne : (orbit X k).Nonempty := ⟨k, 0, rfl⟩
  obtain ⟨K, hK, hKmax⟩ := hfin.toFinset.exists_max_image id (by simpa using hne)
  rw [hfin.mem_toFinset] at hK
  have hKmax' : ∀ j ∈ orbit X k, j ≤ K := fun j hj => hKmax j (hfin.mem_toFinset.2 hj)
  have hnext : loopNext X K ∈ orbit X k := reach_trans hK ⟨1, rfl⟩
  have hle := hKmax' _ hnext
  -- `K + 1` is an `F`
  have hF : X (K + 1) = .flex := by
    by_contra h1
    by_cases h2 : FictB X (K + 1)
    · obtain ⟨o3, hm3, hF3⟩ := (fictB_iff hA).1 h2
      have e := loopNext_m hm3 hF3
      rw [add_sub_cancel_right] at e
      rw [e] at hle; have := hm3.1; omega
    · rw [loopNext_succ h1 h2] at hle; omega
  obtain ⟨m, hm⟩ := order_matched hA (fun b e => by rw [hF] at e; simp at e)
  have ho : IsFT X (K + 1) := ⟨hF, m, hm⟩
  have hmo : mOf X (K + 1) = m := mOf_eq hm
  have hKm : loopNext X K = m := by
    have := loopNext_o hm hF; rwa [add_sub_cancel_right] at this
  have hmk : Reach X k m := by rw [← hKm]; exact hnext
  -- `k` lies on the cycle through `m`
  have hcyc : Reach X m m ∧ ∃ p : ℕ, 0 < p ∧ (loopNext X)^[p] m = m := by
    have hmK : Reach X m K := by
      have := (orbit_eq_top hA ho).symm ▸ (show K ∈ {j | TopD X (K + 1) j} from by
        have := topD_last ho; rwa [add_sub_cancel_right] at this)
      rw [hmo] at this; exact this
    obtain ⟨q, hq⟩ := hmK
    exact ⟨⟨0, rfl⟩, q + 1, by omega, by rw [Function.iterate_succ_apply', hq, hKm]⟩
  obtain ⟨-, p, hp, hpm⟩ := hcyc
  obtain ⟨a, ha⟩ := hmk
  have hkm : Reach X m k := by
    have hper : ∀ c : ℕ, (loopNext X)^[p * c] m = m := by
      intro c
      induction c with
      | zero => rfl
      | succ c ih => rw [Nat.mul_succ, Function.iterate_add_apply, hpm, ih]
    refine ⟨(p - 1) * a, ?_⟩
    apply (loopNext_injective hA).iterate a
    rw [← Function.iterate_add_apply, ha]
    have : a + (p - 1) * a = p * a := by
      rcases Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega) with ⟨p', rfl⟩
      simp [Nat.succ_mul]; ring
    rw [this, hper]
  refine ⟨K + 1, ho, ?_, ?_⟩
  · rw [hmo]
    exact Set.Subset.antisymm (orbit_subset hkm) (orbit_subset (show Reach X k m from ⟨a, ha⟩))
  · rw [add_sub_cancel_right]; exact ⟨hK, hKmax'⟩

end FK
end GMS
