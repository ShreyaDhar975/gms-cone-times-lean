import GMSConeTimes.FSymCount
import GMSConeTimes.BMImports

/-!
# Probabilistic ingredients for Lemma `prop-F-symmetry`

* Translation equivariance of `Present`, `AppF`, `phiF`, `Kin`, and of the events `A0`, `Aε`,
  `Sh`; measurability of these events.
* `ae_hasPhi`: a.s. every `F` has a match (from Sheffield's `allmatched`).
* `cF_le_count`: the number of `F`'s in `X(1,m)` is at most the number of `j ≤ m` with
  `AppF X 0 j`.
* `tendsto_A0`, `tendsto_Sh`: `P(A_0^n(0)) → 1` and `P(short excursion at 0) → 0`, from
  Proposition `prop-infinite-F` (`infinite_flex_of_shimura`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace FS

open XA Sheffield.Proved.IS

/-- Translation `X ↦ X(· + c)`. -/
def tr (c : ℤ) (X : Seq) : Seq := fun m => X (m + c)

lemma window_tr (c : ℤ) (X : Seq) (a b : ℤ) : window (tr c X) a b = window X (a + c) (b + c) :=
  window_translate X c a b

lemma present_tr (c : ℤ) (X : Seq) (p t : ℤ) : Present (tr c X) p t ↔ Present X (p + c) (t + c) := by
  unfold Present
  rw [window_tr, show p + 1 + c = p + c + 1 by ring]
  rfl

lemma appF_tr (c : ℤ) (X : Seq) (i j : ℤ) : AppF (tr c X) i j ↔ AppF X (i + c) (j + c) := by
  unfold AppF
  rw [window_tr, show i + 1 + c = i + c + 1 by ring, show j - 1 + c = j + c - 1 by ring]
  rfl

lemma hasPhi_tr (c : ℤ) (X : Seq) (j : ℤ) : HasPhi (tr c X) j ↔ HasPhi X (j + c) := by
  unfold HasPhi
  constructor
  · rintro ⟨p, hp, hpr⟩
    rw [present_tr, show j - 1 + c = j + c - 1 by ring] at hpr
    exact ⟨p + c, by omega, hpr⟩
  · rintro ⟨p, hp, hpr⟩
    refine ⟨p - c, by omega, ?_⟩
    rw [present_tr, show p - c + c = p by ring, show j - 1 + c = j + c - 1 by ring]
    exact hpr

lemma phiF_tr (c : ℤ) (X : Seq) (j : ℤ) (h : HasPhi X (j + c)) :
    phiF (tr c X) j = phiF X (j + c) - c := by
  have h' : HasPhi (tr c X) j := (hasPhi_tr c X j).2 h
  obtain ⟨a1, a2, a3⟩ := phiF_spec h
  obtain ⟨b1, b2, b3⟩ := phiF_spec h'
  apply le_antisymm
  · rw [present_tr, show j - 1 + c = j + c - 1 by ring] at b2
    have := a3 _ (by omega) b2
    omega
  · have := b3 (phiF X (j + c) - c) (by omega)
      (by rw [present_tr, show phiF X (j + c) - c + c = phiF X (j + c) by ring,
        show j - 1 + c = j + c - 1 by ring]; exact a2)
    omega

lemma Kin_tr (c : ℤ) (X : Seq) (i : ℤ) (n : ℕ) : Kin (tr c X) i n = Kin X (i + c) n - c := by
  by_cases h : ∃ j, i + 1 ≤ j ∧ j ≤ i + n ∧ AppF (tr c X) i j
  · obtain ⟨j, hj1, hj2, hj⟩ := h
    have hne : Kin (tr c X) i n ≠ i := by
      intro he
      have := Kin_spec (X := tr c X) (i := i) (n := n)
      by_contra
      have hle : j ≤ Kin (tr c X) i n := by
        classical
        unfold Kin
        rw [dif_pos ⟨j, by simp [hj1, hj2, hj]⟩]
        exact Finset.le_max' _ j (by simp [hj1, hj2, hj])
      omega
    have hj' : AppF X (i + c) (j + c) := (appF_tr c X i j).1 hj
    have hne' : Kin X (i + c) n ≠ i + c := by
      intro he
      have hle : j + c ≤ Kin X (i + c) n := by
        classical
        unfold Kin
        have hm : j + c ∈ (Finset.Icc (i + c + 1) (i + c + n)).filter (AppF X (i + c)) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hj'⟩
        rw [dif_pos ⟨j + c, hm⟩]
        exact Finset.le_max' _ (j + c) hm
      omega
    obtain ⟨a1, a2, a3, a4⟩ := Kin_spec hne
    obtain ⟨b1, b2, b3, b4⟩ := Kin_spec hne'
    apply le_antisymm
    · have := b4 (Kin (tr c X) i n + c) (by omega) (by omega) ((appF_tr c X i _).1 a3)
      omega
    · have := a4 (Kin X (i + c) n - c) (by omega) (by omega)
        ((appF_tr c X i _).2 (by rw [show Kin X (i + c) n - c + c = Kin X (i + c) n by ring]; exact b3))
      omega
  · push Not at h
    rw [Kin_eq_self (fun j hj1 hj2 hj => h j hj1 hj2 hj)]
    rw [Kin_eq_self (fun j hj1 hj2 hj => h (j - c) (by omega) (by omega)
      ((appF_tr c X i _).2 (by rw [show j - c + c = j by ring]; exact hj)))]
    ring

lemma A0_tr (X : Seq) (n : ℕ) (i : ℤ) : A0 X n i ↔ A0 (tr i X) n 0 := by
  unfold A0
  rw [Kin_tr, zero_add, hasPhi_tr, show Kin X i n - i + i = Kin X i n by ring]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma Aε_tr (X : Seq) (n : ℕ) (ε : ℝ) (i : ℤ) : Aε X n ε i ↔ Aε (tr i X) n ε 0 := by
  unfold Aε
  rw [← A0_tr]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    have hφ : HasPhi X (Kin X i n) := hA.2
    rw [Kin_tr, zero_add, phiF_tr i X _ (by rw [show Kin X i n - i + i = Kin X i n by ring]; exact hφ),
      show Kin X i n - i + i = Kin X i n by ring]
    push_cast
    linarith
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    have hφ : HasPhi X (Kin X i n) := hA.2
    rw [Kin_tr, zero_add, phiF_tr i X _ (by rw [show Kin X i n - i + i = Kin X i n by ring]; exact hφ),
      show Kin X i n - i + i = Kin X i n by ring] at h
    push_cast at h
    linarith

lemma Sh_tr (X : Seq) (n L : ℕ) (i : ℤ) : Sh X n L i ↔ Sh (tr i X) n L 0 := by
  unfold Sh
  rw [← A0_tr]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [Kin_tr, zero_add, phiF_tr i X _ (by rw [show Kin X i n - i + i = Kin X i n by ring]; exact hA.2),
      show Kin X i n - i + i = Kin X i n by ring]
    omega
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [Kin_tr, zero_add, phiF_tr i X _ (by rw [show Kin X i n - i + i = Kin X i n by ring]; exact hA.2),
      show Kin X i n - i + i = Kin X i n by ring] at h
    omega

/-! ### Measurability -/

lemma depOn_present (p t : ℤ) : DepOn (Finset.Icc p (max p t)) {X | Present X p t} := by
  intro X X' h
  have hXp : X p = X' p := h p (by simp)
  have hw : window X (p + 1) t = window X' (p + 1) t :=
    window_eq_of_agree fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
  simp only [Set.mem_ofPred_eq, Present, hXp, hw]

lemma measurableSet_present (p t : ℤ) : MeasurableSet {X : Seq | Present X p t} :=
  (depOn_present p t).measurableSet

/-- `{X | Kin X i n = k}` depends only on `X_{i+1} … X_{i+n}`. -/
lemma depOn_Kin (i : ℤ) (n : ℕ) (P : ℤ → Prop) :
    DepOn (Finset.Icc (i + 1) (i + n)) {X | P (Kin X i n)} := by
  intro X X' h
  have happ : ∀ j, i + 1 ≤ j → j ≤ i + n → (AppF X i j ↔ AppF X' i j) := by
    intro j hj1 hj2
    have hw : window X (i + 1) (j - 1) = window X' (i + 1) (j - 1) :=
      window_eq_of_agree fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    have hXj : X j = X' j := h j (by simp only [Finset.mem_Icc]; omega)
    simp only [AppF, hXj, hw]
  have hK : Kin X i n = Kin X' i n := by
    classical
    unfold Kin
    have hf : (Finset.Icc (i + 1) (i + n)).filter (AppF X i) =
        (Finset.Icc (i + 1) (i + n)).filter (AppF X' i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (happ j h1 h2).1 h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (happ j h1 h2).2 h3⟩
    simp only [hf]
  simp only [Set.mem_ofPred_eq, hK]

/-- `{X | HasPhi X k ∧ Q (φ(k))}` is measurable. -/
lemma measurableSet_phi (k : ℤ) (Q : ℤ → Prop) :
    MeasurableSet {X : Seq | HasPhi X k ∧ Q (phiF X k)} := by
  have : {X : Seq | HasPhi X k ∧ Q (phiF X k)} =
      ⋃ m : ℤ, ⋃ (_ : Q m ∧ m < k), ({X | Present X m (k - 1)} ∩
        ⋂ p ∈ Finset.Ioo m k, {X | ¬ Present X p (k - 1)}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_Ioo, exists_prop]
    constructor
    · rintro ⟨hφ, hQ⟩
      obtain ⟨h1, h2, h3⟩ := phiF_spec hφ
      refine ⟨phiF X k, ⟨hQ, h1⟩, h2, fun p hp hpr => ?_⟩
      have := h3 p hp.2 hpr
      omega
    · rintro ⟨m, ⟨hQ, hmk⟩, hm, hno⟩
      have hφ : HasPhi X k := ⟨m, hmk, hm⟩
      obtain ⟨h1, h2, h3⟩ := phiF_spec hφ
      have hle := h3 m hmk hm
      have hge : phiF X k ≤ m := by
        by_contra hc; push Not at hc
        exact hno _ ⟨hc, h1⟩ h2
      exact ⟨hφ, by rw [show phiF X k = m by omega]; exact hQ⟩
  rw [this]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
  refine (measurableSet_present _ _).inter ?_
  refine Finset.measurableSet_biInter _ fun p _ => (measurableSet_present _ _).compl

/-- Decomposition by the value of `K_0^n`. -/
lemma measurableSet_byK (n : ℕ) (R : ℤ → Seq → Prop)
    (hR : ∀ k, MeasurableSet {X | R k X}) :
    MeasurableSet {X : Seq | Kin X 0 n ≠ 0 ∧ R (Kin X 0 n) X} := by
  have : {X : Seq | Kin X 0 n ≠ 0 ∧ R (Kin X 0 n) X} =
      ⋃ k ∈ Finset.Icc (1 : ℤ) n, ({X | Kin X 0 n = k} ∩ {X | R k X}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc,
      exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a1, a2, -⟩ := Kin_spec h1
      exact ⟨Kin X 0 n, ⟨by omega, by omega⟩, rfl, h2⟩
    · rintro ⟨k, ⟨hk1, -⟩, rfl, h2⟩
      exact ⟨by omega, h2⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    ((depOn_Kin 0 n (fun j => j = k)).measurableSet).inter (hR k)

lemma measurableSet_A0 (n : ℕ) : MeasurableSet {X : Seq | A0 X n 0} :=
  measurableSet_byK n (fun k X => HasPhi X k) fun k => by
    simpa using measurableSet_phi k (fun _ => True)

lemma measurableSet_Aε (n : ℕ) (ε : ℝ) : MeasurableSet {X : Seq | Aε X n ε 0} := by
  have h := measurableSet_byK n
    (fun k X => HasPhi X k ∧ ε * ((k : ℝ) - phiF X k) ≤ (0 : ℝ) - phiF X k)
    fun k => measurableSet_phi k (fun m : ℤ => ε * ((k : ℝ) - m) ≤ (0 : ℝ) - m)
  convert h using 1
  ext X; simp only [Set.mem_ofPred_eq, Aε, A0, Int.cast_zero]; tauto

lemma measurableSet_Sh (n L : ℕ) : MeasurableSet {X : Seq | Sh X n L 0} := by
  have h := measurableSet_byK n (fun k X => HasPhi X k ∧ k - phiF X k < (L : ℤ))
    fun k => measurableSet_phi k (fun m : ℤ => k - m < (L : ℤ))
  convert h using 1
  ext X; simp only [Set.mem_ofPred_eq, Sh, A0]; tauto

lemma measurable_tr (c : ℤ) : Measurable (tr c) :=
  measurable_pi_iff.2 fun m => measurable_pi_apply (m + c)

lemma measure_tr_eq (p : unitInterval) (c : ℤ) {A : Set Seq} (hA : MeasurableSet A) :
    mu p {X | tr c X ∈ A} = mu p A :=
  (RW.mp_translate p c).measure_preimage hA.nullMeasurableSet

end FS
end GMS
