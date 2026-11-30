import GMSConeTimes.AppLateBB
import GMSConeTimes.ConeLimit

/-!
# Appendix A: forward cone times, pre-burger times and the window condition

Continuum side, by reflection `reflZ Z s = Z(−s)`:
* `coneRB Z r t`: `Z(s) ≥ Z(t)` coordinatewise on `[t, t + r]` (`t` is a forward `π/2`-cone time
  with `v̄_Z(t) − t ≥ r`); `coneRB Z r t ↔ coneR (reflZ Z) r (−t)`;
* `tauSetB Z a r` (forward cone times `t ≤ a` with excursion `≥ r`) and `tauZB = sup tauSetB`,
  the time `τ̄^{a,r}` of Theorem `thm-cone-limit-forward`; `tauZB Z a r = −τ^{−a,r}(reflZ Z)`.

Discrete side:
* `IsetB n X a r`: pre-burger times `i ≤ an` (`X_{i+1}` a burger) with `φ̄(i) − i ≥ rn − 1`, i.e.
  `X(i+1, k)` order-free whenever `k − i < rn − 1`; `tauCloseB`: its greatest element `ῑₙ^{a,r}`
  exists and `|ῑₙ/n − t| ≤ ε`.
* `condW n X δ r j`: the net counts `cB_b − cO_b` of `X(j+1, k)` are `≥ −δ√n` for `k − j ≤ rn` (a
  condition on finitely many letters after `j`); `SjB`: `j` is the greatest `j ≤ an` with it.
* Word lemmas: `walk_net` (`net − cF ≤ D_b(k) − D_b(j) ≤ net`), `condW_of_IsetB`,
  `cO_le_of_walk_shift` (forward Lindley bound on `X(j+1,k)`), `orders_prefix_gen`, `excursion_ext`
  (an order-free stretch with many burgers followed by a word with few orders gives a long
  pre-burger excursion).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal Pointwise

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### Reflection and forward cone times -/

/-- The time-reversed path. -/
def reflZ (Z : ℝ → ℝ × ℝ) (s : ℝ) : ℝ × ℝ := Z (-s)

lemma continuous_reflZ {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) : Continuous (reflZ Z) :=
  hZ.comp continuous_neg

/-- `Z(s) ≥ Z(t)` coordinatewise for `s ∈ [t, t + r]`. -/
def coneRB (Z : ℝ → ℝ × ℝ) (r t : ℝ) : Prop := ∀ s ∈ Icc t (t + r), InCone Z t s

lemma coneRB_iff (Z : ℝ → ℝ × ℝ) (r t : ℝ) : coneRB Z r t ↔ coneR (reflZ Z) r (-t) := by
  constructor
  · intro h s hs
    have := h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [InCone, reflZ] using this
  · intro h s hs
    have := h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [InCone, reflZ] using this

/-- The forward cone times `t ≤ a` with `v̄_Z(t) − t ≥ r`. -/
def tauSetB (Z : ℝ → ℝ × ℝ) (a r : ℝ) : Set ℝ := {t | t ≤ a ∧ coneRB Z r t}

/-- `τ̄^{a,r}`: the largest element of `tauSetB`. -/
def tauZB (Z : ℝ → ℝ × ℝ) (a r : ℝ) : ℝ := sSup (tauSetB Z a r)

lemma tauSetB_eq (Z : ℝ → ℝ × ℝ) (a r : ℝ) : tauSetB Z a r = -tauSet (reflZ Z) (-a) r := by
  ext t
  simp only [tauSetB, tauSet, Set.mem_neg, Set.mem_ofPred_eq, coneRB_iff, neg_neg]
  exact and_congr_left' (by constructor <;> intro h <;> linarith)

lemma tauZB_eq (Z : ℝ → ℝ × ℝ) (a r : ℝ) : tauZB Z a r = -tauZ (reflZ Z) (-a) r := by
  unfold tauZB tauZ
  rw [tauSetB_eq, Real.sSup_neg]

lemma tauZB_mem {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a r : ℝ} (hr : 0 ≤ r)
    (hne : (tauSet (reflZ Z) (-a) r).Nonempty) : tauZB Z a r ∈ tauSetB Z a r := by
  rw [tauZB_eq, tauSetB_eq, Set.neg_mem_neg]
  exact tauZ_mem (continuous_reflZ hZ) hr hne

/-! ### Pre-burger times -/

/-- The pre-burger times `i ≤ an` with `φ̄(i) − i ≥ rn − 1`. -/
def IsetB (n : ℕ) (X : Seq) (a r : ℝ) : Set ℤ :=
  {i | (i : ℝ) ≤ a * n ∧ (X (i + 1)).isBurger = true ∧
    ∀ k : ℤ, i + 1 ≤ k → ((k - i : ℤ) : ℝ) < r * n - 1 → (window X (i + 1) k).orders = []}

/-- `τ̄ₙ^{a,r}` is within `ε` of `t`: `ῑₙ^{a,r} = max IsetB` exists and `|ῑₙ/n − t| ≤ ε`. -/
def tauCloseB (n : ℕ) (X : Seq) (a r t ε : ℝ) : Prop :=
  ∃ i, IsGreatest (IsetB n X a r) i ∧ |(i : ℝ) / n - t| ≤ ε

/-! ### The window condition -/

/-- The net counts of `X(j+1, k)` are `≥ −δ√n` for `0 < k − j ≤ rn`. -/
def condW (n : ℕ) (X : Seq) (δ r : ℝ) (j : ℤ) : Prop :=
  ∀ k : ℤ, j < k → ((k - j : ℤ) : ℝ) ≤ r * n → ∀ b : Burger,
    -(δ * √(n : ℝ)) ≤ (cB (window X (j + 1) k) b : ℝ) - cO (window X (j + 1) k) b

lemma depOn_condW (n : ℕ) (δ r : ℝ) (j : ℤ) :
    DepOn (Finset.Icc (j + 1) (j + (⌊r * n⌋₊ : ℤ))) {X | condW n X δ r j} := by
  intro X X' h
  simp only [condW, Set.mem_ofPred_eq]
  refine forall_congr' fun k => forall_congr' fun hjk => forall_congr' fun hk => ?_
  have hk' : k ≤ j + (⌊r * n⌋₊ : ℤ) := by
    have h1 : ((k - j : ℤ) : ℝ) ≤ r * n := hk
    have h2 : (0 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - j)
    have h3 : (k - j).toNat ≤ ⌊r * n⌋₊ := Nat.le_floor (by
      have : ((k - j).toNat : ℝ) = ((k - j : ℤ) : ℝ) := by
        rw [show ((k - j).toNat : ℝ) = (((k - j).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg
          (by omega)]
      rw [this]; exact h1)
    omega
  rw [window_congr fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)]

lemma measurableSet_condW (n : ℕ) (δ r : ℝ) (j : ℤ) : MeasurableSet {X : Seq | condW n X δ r j} :=
  (depOn_condW n δ r j).measurableSet

/-- `j` is the greatest `j ≤ an` with `condW`. -/
def SjB (n : ℕ) (X : Seq) (δ r a : ℝ) (j : ℤ) : Prop :=
  condW n X δ r j ∧ j ≤ ⌊a * n⌋ ∧ ∀ j' : ℤ, j < j' → j' ≤ ⌊a * n⌋ → ¬ condW n X δ r j'

lemma depOn_SjB (n : ℕ) (δ r a : ℝ) (j : ℤ) :
    DepOn (Finset.Icc (j + 1) (⌊a * n⌋ + (⌊r * n⌋₊ : ℤ))) {X | SjB n X δ r a j} := by
  intro X X' h
  simp only [SjB, Set.mem_ofPred_eq]
  by_cases hj : j ≤ ⌊a * n⌋
  · have h1 := depOn_condW n δ r j X X' fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; omega)
    simp only [Set.mem_ofPred_eq] at h1
    rw [h1]
    refine and_congr_right' (and_congr_right' (forall_congr' fun j' => forall_congr' fun hjj =>
      forall_congr' fun hj' => not_congr ?_))
    have := depOn_condW n δ r j' X X' fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; omega)
    simpa using this
  · simp only [hj, false_and, and_false]

lemma measurableSet_SjB (n : ℕ) (δ r a : ℝ) (j : ℤ) : MeasurableSet {X : Seq | SjB n X δ r a j} :=
  (depOn_SjB n δ r a j).measurableSet

lemma SjB_disjoint (n : ℕ) (δ r a : ℝ) :
    Pairwise (Function.onFun Disjoint fun j => {X : Seq | SjB n X δ r a j}) := by
  intro j j' hne
  refine Set.disjoint_left.2 fun X hX hX' => hne ?_
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd hX'.1 (hX.2.2 j' h hX'.2.1)
  · exact h
  · exact absurd hX.1 (hX'.2.2 j h hX.2.1)

/-! ### Walks and window counts -/

lemma walk_net {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {j k : ℤ} (hjk : j ≤ k) :
    (cB (window X (j + 1) k) b : ℝ) - cO (window X (j + 1) k) b - cF (window X (j + 1) k) ≤
        dB X b k - dB X b j ∧
      (dB X b k - dB X b j : ℝ) ≤ (cB (window X (j + 1) k) b : ℝ) - cO (window X (j + 1) k) b := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = j + d := ⟨(k - j).toNat, by omega⟩
  have h := dB_seg_bounds hX b (j + 1) d
  rw [show j + 1 + (d : ℤ) - 1 = j + d by ring, show j + 1 - 1 = j by ring] at h
  exact h

lemma dB_step_ge {X : Seq} (b : Burger) (k : ℤ) : (dB X b k : ℝ) - 1 ≤ dB X b (k + 1) := by
  have h := Sheffield.walk_sub_walk (fun i => val b (Y X i)) (k + 1)
  rw [show k + 1 - 1 = k by ring] at h
  have h1 := abs_val_le b (Y X (k + 1))
  have : (dB X b (k + 1) - dB X b k : ℤ) = val b (Y X (k + 1)) := h
  have h2 : ((dB X b (k + 1) - dB X b k : ℤ) : ℝ) = (val b (Y X (k + 1)) : ℝ) := by rw [this]
  push_cast at h2
  rw [abs_le] at h1
  linarith [h1.1]

lemma dB_ge_sub {X : Seq} (b : Burger) {k0 : ℤ} : ∀ d : ℕ,
    (dB X b k0 : ℝ) - d ≤ dB X b (k0 + d)
  | 0 => by simp
  | d + 1 => by
    have ih := dB_ge_sub (X := X) b (k0 := k0) d
    have := dB_step_ge (X := X) b (k0 + d)
    push_cast
    rw [show k0 + ((d : ℤ) + 1) = k0 + d + 1 by ring]
    linarith

/-- Every element of `IsetB` satisfies `condW` (for `2 ≤ δ√n`). -/
lemma condW_of_IsetB {n : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {δ a r : ℝ}
    (hδ : 2 ≤ δ * √(n : ℝ)) {i : ℤ} (hi : i ∈ IsetB n X a r) : condW n X δ r i := by
  intro k hik hk b
  set k0 := max (k - 2) i
  have hk0i : i ≤ k0 := le_max_right _ _
  have hk0k : k0 ≤ k := max_le (by omega) hik.le
  have h1 : (0 : ℝ) ≤ dB X b k0 - dB X b i := by
    rcases eq_or_lt_of_le hk0i with h | h
    · rw [← h]; simp
    · have hfree : (window X (i + 1) k0).orders = [] := by
        refine hi.2.2 k0 (by omega) ?_
        have : k0 = k - 2 := by
          rcases le_total (k - 2) i with h' | h'
          · exfalso
            have : k0 = i := max_eq_right h'
            omega
          · exact max_eq_left h'
        rw [this]
        have : ((k - 2 - i : ℤ) : ℝ) = ((k - i : ℤ) : ℝ) - 2 := by push_cast; ring
        rw [this]; linarith
      have hw := (walk_net hX b h.le).1
      have hO : cO (window X (i + 1) k0) b = 0 := by simp [cO, hfree]
      have hF : cF (window X (i + 1) k0) = 0 := by simp [cF, hfree]
      rw [hO, hF] at hw
      push_cast at hw
      have : (0 : ℝ) ≤ cB (window X (i + 1) k0) b := Nat.cast_nonneg _
      linarith
  have h2 : (dB X b k0 : ℝ) - 2 ≤ dB X b k := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = k0 + d := ⟨(k - k0).toNat, by omega⟩
    have hd2 : d ≤ 2 := by
      have : k - k0 ≤ 2 := by simp only [k0]; omega
      omega
    have := dB_ge_sub (X := X) b (k0 := k0) d
    rw [← hd] at this
    have : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    linarith
  have h3 := (walk_net hX b hik.le).2
  linarith

/-- The forward Lindley bound on `X(j+1, j+L)`. -/
lemma cO_le_of_walk_shift {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℤ) (L : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ l : ℤ, j ≤ l → l ≤ j + L → -((dB X b l : ℝ) - dB X b j) ≤ c) :
    (cO (window X (j + 1) (j + L)) b : ℝ) ≤ c := by
  have hw : window (tr j X) 1 (L : ℤ) = window X (j + 1) (j + L) := by
    rw [window_tr]; congr 1 <;> ring
  rw [← hw]
  refine cO_le_of_walk (noflex_tr hX j) b L c hc fun k hk0 hkL => ?_
  rw [dB_tr]
  have := h (k + j) (by omega) (by omega)
  push_cast at this ⊢
  linarith

lemma orders_prefix_gen (X : Seq) {a k k' : ℤ} (hak : a ≤ k + 1) (hkk : k ≤ k') :
    (window X a k).orders <+: (window X a k').orders := by
  unfold window
  rw [Sheffield.Proved.segment_append X a k k' hak hkk]
  unfold reduce
  rw [List.foldl_append]
  exact orders_prefix_foldl _ _

/-- An order-free stretch `X(i'+1, j)` with `≥ c` burgers of each type, followed by a word whose
prefixes have `cO_b + cF ≤ c`, keeps `X(i'+1, k)` order-free up to `j + K`. -/
lemma excursion_ext {X : Seq} {i' j : ℤ} {K : ℕ} {c : ℝ} (hij : i' < j)
    (h0 : (window X (i' + 1) j).orders = [])
    (hB : ∀ b, c ≤ cB (window X (i' + 1) j) b)
    (hfar : ∀ k : ℤ, j < k → k ≤ j + K → ∀ b,
      (cO (window X (j + 1) k) b : ℝ) + cF (window X (j + 1) k) ≤ c) :
    ∀ k : ℤ, i' + 1 ≤ k → k ≤ j + K → (window X (i' + 1) k).orders = [] := by
  intro k hk1 hk2
  rcases le_or_gt k j with hkj | hkj
  · have := orders_prefix_gen X (a := i' + 1) (k := k) (k' := j) (by omega) hkj
    rw [h0] at this
    exact List.prefix_nil.1 this
  · have hseg : window X (i' + 1) k = reduce (Sheffield.segment X (i' + 1) j ++
        Sheffield.segment X (j + 1) k) := by
      unfold window
      rw [Sheffield.Proved.segment_append X (i' + 1) j k (by omega) (by omega)]
    rw [hseg]
    have hb : ∀ b, cO (reduce (Sheffield.segment X (j + 1) k)) b +
        cF (reduce (Sheffield.segment X (j + 1) k)) ≤ cB (reduce (Sheffield.segment X (i' + 1) j)) b :=
      fun b => by
        have h1 := hfar k hkj hk2 b
        have h2 := hB b
        have : (cO (window X (j + 1) k) b : ℝ) + cF (window X (j + 1) k) ≤
            cB (window X (i' + 1) j) b := h1.trans h2
        exact_mod_cast this
    exact compB _ _ h0 (hb .H) (hb .C)

end AO
end GMS
