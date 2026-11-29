import GMSConeTimes.FExc

/-!
# Counting lemma for Lemma `prop-F-symmetry`

For `i ∈ [1, M]` write `K_i = K_i^n` and `φ_i = φ(K_i)`, and consider
* `A0 i`: `K_i ≠ i` (some `F` in `(i, i+n]` has its match at or before `i`) and `φ(K_i)` exists;
* `Aε i`: `A0 i` and `i − φ_i ≥ ε (K_i − φ_i)` (the paper's `A_i^n(ε)`);
* `Sh i`: `A0 i` and `K_i − φ_i < L` (short excursion).

`count_bad`: if `K_i ≤ n` for all `i ∈ [1, M]` (`M ≤ n`), then
`#{A0} ≤ #{Aε} + #{Sh} + (2ε + 1/L) n + 1`.

The proof groups the `i`'s by the value of `K_i`. Two different values have disjoint intervals
`[φ, K)` (by `noncross` and maximality of `K_i`); for each value `j` with `φ(j) ≥ 1` and
`j − φ(j) ≥ L` at most `ε (j − φ(j)) + 1 ≤ (ε + 1/L)(j − φ(j))` of its `i`'s fail `Aε`, and
`Σ (j − φ(j)) ≤ n`; at most one value has `φ(j) ≤ 0`, and it has at most `εn` bad `i`'s.

**Finding** (minor). The paper's eq. `eqn-A(ep)-sum` asserts `Σ 𝟙_{A_i(ε)} ≥ (1−ε) Σ_{I ∈ 𝓘_n} |I|
+ (1−ε) K_0^n`. The number of `i ∈ [φ(j), j−1]` with `i ≥ φ(j) + ε|I|` is `|I| − ⌈ε|I|⌉`, which can be
`0 < (1−ε)|I|` (e.g. `|I| = 1`). The inequality fails when `𝓘_n` contains many short intervals.
Here the short excursions are counted separately; their expected number is `o(n)` since
`K_0^n → ∞` in probability (Proposition `prop-infinite-F`).
-/

open Sheffield

noncomputable section

namespace GMS
namespace FS

open XA

variable (X : Seq) (n : ℕ)

/-- `A_i^n(0)` (with `φ(K_i)` defined). -/
def A0 (i : ℤ) : Prop := Kin X i n ≠ i ∧ HasPhi X (Kin X i n)

/-- `A_i^n(ε)`. -/
def Aε (ε : ℝ) (i : ℤ) : Prop :=
  A0 X n i ∧ ε * ((Kin X i n : ℝ) - phiF X (Kin X i n)) ≤ (i : ℝ) - phiF X (Kin X i n)

/-- Short excursion at `i`. -/
def Sh (L : ℕ) (i : ℤ) : Prop := A0 X n i ∧ Kin X i n - phiF X (Kin X i n) < L

variable {X n}

lemma A0_facts {i : ℤ} (h : A0 X n i) :
    i + 1 ≤ Kin X i n ∧ Kin X i n ≤ i + n ∧ X (Kin X i n) = .flex ∧
      phiF X (Kin X i n) ≤ i ∧ HasPhi X (Kin X i n) := by
  obtain ⟨h1, h2, h3, h4⟩ := Kin_spec h.1
  exact ⟨h1, h2, h3.1, (appF_iff (by omega) h3.1 h.2).1 h3, h.2⟩

/-- Distinct values of `K` give disjoint excursions. -/
lemma disjoint_of_ne {i i' : ℤ} (hi : 0 ≤ i) (hi' : 0 ≤ i') (hA : A0 X n i) (hA' : A0 X n i')
    (hK : Kin X i n ≤ n) (hK' : Kin X i' n ≤ n) (hlt : Kin X i n < Kin X i' n) :
    Kin X i n ≤ phiF X (Kin X i' n) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0_facts hA
  obtain ⟨b1, b2, b3, b4, b5⟩ := A0_facts hA'
  rcases noncross hlt a3 a5 b5 with h | h
  · exfalso
    have happ : AppF X i (Kin X i' n) :=
      (appF_iff (by omega) b3 b5).2 (h.trans a4)
    have := (Kin_spec hA.1).2.2.2 _ (by omega) (by omega) happ
    omega
  · exact h.le

open scoped Classical in
/-- **Counting lemma.** -/
theorem count_bad {M : ℕ} (hMn : M ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {L : ℕ} (hL : 1 ≤ L)
    (hK : ∀ i ∈ Finset.Icc (1 : ℤ) M, Kin X i n ≤ n) :
    (((Finset.Icc (1 : ℤ) M).filter (A0 X n)).card : ℝ) ≤
      ((Finset.Icc (1 : ℤ) M).filter (Aε X n ε)).card +
        ((Finset.Icc (1 : ℤ) M).filter (Sh X n L)).card + (2 * ε + 1 / L) * n + 1 := by
  set R := Finset.Icc (1 : ℤ) M
  set S := R.filter (fun i => A0 X n i ∧ ¬ Aε X n ε i ∧ ¬ Sh X n L i)
  have hsplit : (R.filter (A0 X n)).card ≤
      (R.filter (Aε X n ε)).card + (R.filter (Sh X n L)).card + S.card := by
    have h1 : R.filter (A0 X n) ⊆ R.filter (Aε X n ε) ∪ R.filter (Sh X n L) ∪ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union, S] at hi ⊢
      by_cases ha : Aε X n ε i
      · exact Or.inl (Or.inl ⟨hi.1, ha⟩)
      · by_cases hs : Sh X n L i
        · exact Or.inl (Or.inr ⟨hi.1, hs⟩)
        · exact Or.inr ⟨hi.1, hi.2, ha, hs⟩
    refine (Finset.card_le_card h1).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- bound `|S|`
  set K : ℤ → ℤ := fun i => Kin X i n
  set φ : ℤ → ℤ := fun j => phiF X j
  set V := S.image K
  have hSfacts : ∀ i ∈ S, 1 ≤ i ∧ i ≤ M ∧ A0 X n i ∧
      (i : ℝ) - φ (K i) < ε * ((K i : ℝ) - φ (K i)) ∧ (L : ℤ) ≤ K i - φ (K i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, S, R] at hi
    obtain ⟨⟨h1, h2⟩, hA, hnA, hnS⟩ := hi
    refine ⟨h1, h2, hA, ?_, ?_⟩
    · by_contra hc; push Not at hc; exact hnA ⟨hA, hc⟩
    · by_contra hc; push Not at hc; exact hnS ⟨hA, hc⟩
  -- values of `K` on `S`
  have hVfacts : ∀ j ∈ V, ∃ i ∈ S, K i = j := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj; exact ⟨i, hi, rfl⟩
  have hdisj : ∀ j ∈ V, ∀ j' ∈ V, j < j' → j ≤ φ j' := by
    intro j hj j' hj' hlt
    obtain ⟨i, hi, rfl⟩ := hVfacts j hj
    obtain ⟨i', hi', rfl⟩ := hVfacts j' hj'
    obtain ⟨h1, h2, hA, -⟩ := hSfacts i hi
    obtain ⟨h1', h2', hA', -⟩ := hSfacts i' hi'
    exact disjoint_of_ne (by omega) (by omega) hA hA'
      (hK i (by simp [R]; omega)) (hK i' (by simp [R]; omega)) hlt
  have hVle : ∀ j ∈ V, j ≤ n ∧ φ j < j ∧ (L : ℤ) ≤ j - φ j ∧ 2 ≤ j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := hVfacts j hj
    obtain ⟨h1, h2, hA, -, hL'⟩ := hSfacts i hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := A0_facts hA
    exact ⟨hK i (by simp [R]; omega), by omega, hL', by change 2 ≤ Kin X i n; omega⟩
  -- fibers
  have hfib : ∀ j ∈ V, S.filter (fun i => K i = j) ⊆
      Finset.Ico (max 1 (φ j)) (⌈(φ j : ℝ) + ε * ((j : ℝ) - φ j)⌉) := by
    intro j hj i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiS, rfl⟩ := hi
    obtain ⟨h1, h2, hA, hbad, -⟩ := hSfacts i hiS
    obtain ⟨a1, a2, a3, a4, a5⟩ := A0_facts hA
    simp only [Finset.mem_Ico]
    refine ⟨max_le h1 a4, ?_⟩
    rw [Int.lt_ceil]
    linarith
  -- a general bound on `#Ico a ⌈x⌉`
  have hIco : ∀ (a : ℤ) (x : ℝ), (((Finset.Ico a ⌈x⌉).card : ℕ) : ℝ) ≤ max 0 (x - a + 1) := by
    intro a x
    rw [Int.card_Ico]
    rcases le_or_gt (⌈x⌉ - a) 0 with h0 | h0
    · rw [Int.toNat_of_nonpos h0]; simp
    · rw [show (((⌈x⌉ - a).toNat : ℕ) : ℝ) = ((⌈x⌉ - a : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0.le]]
      push_cast
      have := Int.ceil_lt_add_one x
      exact le_max_of_le_right (by linarith)
  have hcard1 : ∀ j ∈ V, 1 ≤ φ j →
      ((S.filter (fun i => K i = j)).card : ℝ) ≤ (ε + 1 / L) * ((j : ℝ) - φ j) := by
    intro j hj hφ
    have h1 := Finset.card_le_card (hfib j hj)
    rw [max_eq_right hφ] at h1
    have h2 := hIco (φ j) ((φ j : ℝ) + ε * ((j : ℝ) - φ j))
    have hLj : (L : ℝ) ≤ (j : ℝ) - φ j := by exact_mod_cast (hVle j hj).2.2.1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hjφ : (0 : ℝ) ≤ (j : ℝ) - φ j := le_trans hL0.le hLj
    have h3 : (1 : ℝ) ≤ 1 / L * ((j : ℝ) - φ j) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL0]; linarith
    calc ((S.filter (fun i => K i = j)).card : ℝ)
        ≤ (((Finset.Ico (φ j) ⌈(φ j : ℝ) + ε * ((j : ℝ) - φ j)⌉).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ max 0 ((φ j : ℝ) + ε * ((j : ℝ) - φ j) - φ j + 1) := h2
      _ = ε * ((j : ℝ) - φ j) + 1 := by
          rw [max_eq_right (by nlinarith)]; ring
      _ ≤ _ := by nlinarith
  have hcard0 : ∀ j ∈ V, φ j ≤ 0 → ((S.filter (fun i => K i = j)).card : ℝ) ≤ ε * n := by
    intro j hj hφ
    have h1 := Finset.card_le_card (hfib j hj)
    rw [max_eq_left (by omega : φ j ≤ 1)] at h1
    have h2 := hIco 1 ((φ j : ℝ) + ε * ((j : ℝ) - φ j))
    have hφ' : (φ j : ℝ) ≤ 0 := by exact_mod_cast hφ
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (hVle j hj).1
    have hj0 : (0 : ℝ) ≤ j := by
      have := (hVle j hj).2.2.2; have : (0 : ℤ) ≤ j := by omega
      exact_mod_cast this
    calc ((S.filter (fun i => K i = j)).card : ℝ)
        ≤ (((Finset.Ico 1 ⌈(φ j : ℝ) + ε * ((j : ℝ) - φ j)⌉).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ max 0 ((φ j : ℝ) + ε * ((j : ℝ) - φ j) - (1 : ℤ) + 1) := h2
      _ ≤ max 0 (ε * j) := by
          refine max_le_max le_rfl ?_
          push_cast
          nlinarith
      _ ≤ ε * n := max_le (by positivity) (by nlinarith)
  -- split the values
  set V1 := V.filter (fun j => 1 ≤ φ j)
  set V0 := V.filter (fun j => ¬ 1 ≤ φ j)
  have hV0 : V0.card ≤ 1 := by
    refine Finset.card_le_one.2 fun j hj j' hj' => ?_
    simp only [Finset.mem_filter, V0] at hj hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdisj j hj.1 j' hj'.1 h
      have := (hVle j hj.1).2.2.2
      omega
    · have := hdisj j' hj'.1 j hj.1 h
      have := (hVle j' hj'.1).2.2.2
      omega
  -- disjoint intervals in `[1, n)`
  have hsumI : (∑ j ∈ V1, ((j : ℝ) - φ j)) ≤ n := by
    have hpw : (V1 : Set ℤ).PairwiseDisjoint (fun j => Finset.Ico (φ j) j) := by
      intro j hj j' hj' hne
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, V1] at hj hj'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Ico] at hx hx'
      rcases lt_or_gt_of_ne hne with h | h
      · have := hdisj j hj.1 j' hj'.1 h; omega
      · have := hdisj j' hj'.1 j hj.1 h; omega
    have hsub : V1.biUnion (fun j => Finset.Ico (φ j) j) ⊆ Finset.Ico 1 (n : ℤ) := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, V1] at hx ⊢
      obtain ⟨j, ⟨hjV, hφ⟩, h1, h2⟩ := hx
      have := (hVle j hjV).1
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpw, Int.card_Ico] at hc
    have heq : ∀ j ∈ V1, ((j : ℝ) - φ j) = (((Finset.Ico (φ j) j).card : ℕ) : ℝ) := by
      intro j hj
      rw [Int.card_Ico]
      have := (hVle j (Finset.mem_filter.1 hj).1).2.1
      rw [show (((j - φ j).toNat : ℕ) : ℝ) = ((j - φ j : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast; ring
    rw [Finset.sum_congr rfl heq]
    have : ((∑ j ∈ V1, (Finset.Ico (φ j) j).card : ℕ) : ℝ) ≤ (((n : ℤ) - 1).toNat : ℝ) := by
      exact_mod_cast hc
    push_cast at this
    refine this.trans ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [show (((n : ℤ) - 1).toNat : ℝ) = ((n : ℤ) - 1 : ℤ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast; linarith
  have hS : (S.card : ℝ) ≤ (2 * ε + 1 / L) * n := by
    rw [Finset.card_eq_sum_card_image K S]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not V (fun j => 1 ≤ φ j)]
    have h1 : ∑ j ∈ V1, ((S.filter (fun i => K i = j)).card : ℝ) ≤
        ∑ j ∈ V1, (ε + 1 / L) * ((j : ℝ) - φ j) :=
      Finset.sum_le_sum fun j hj => hcard1 j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
    have h0 : ∑ j ∈ V0, ((S.filter (fun i => K i = j)).card : ℝ) ≤ ∑ j ∈ V0, ε * n :=
      Finset.sum_le_sum fun j hj =>
        hcard0 j (Finset.mem_filter.1 hj).1 (by have := (Finset.mem_filter.1 hj).2; omega)
    rw [← Finset.mul_sum] at h1
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    have hV0' : (V0.card : ℝ) ≤ 1 := by exact_mod_cast hV0
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hεn : 0 ≤ ε * n := by positivity
    have : (V0.card : ℝ) * (ε * n) ≤ ε * n := by nlinarith
    have hpos : 0 ≤ ε + 1 / (L : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsumI hpos
    change ∑ j ∈ V1, _ + ∑ j ∈ V0, _ ≤ _
    nlinarith
  have hsplit' : (((R.filter (A0 X n)).card : ℕ) : ℝ) ≤
      (R.filter (Aε X n ε)).card + (R.filter (Sh X n L)).card + S.card := by
    exact_mod_cast hsplit
  linarith

end FS
end GMS
