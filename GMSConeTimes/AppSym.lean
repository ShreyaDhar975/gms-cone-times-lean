import GMSConeTimes.AppExc

/-!
# Appendix A: **Lemma `prop-ancestor-symmetry`**

With `KinB X 0 n` the left end of the outermost pre-burger interval straddling `0` with left end
in `[−n, −1]` (`P_n` of the paper, up to the shift by one), let
`A_n(ε) = {KinB X 0 n ≠ 0, ε (φ̄(K) − K) ≤ φ̄(K) − 0}` (the part of the interval to the right of
`0` is at least an `ε` fraction). There are `ε₀ > 0`, `n₀` and `q₀ ∈ (0, 1/3)` with
`P(A_n(ε)) ≥ 3 q₀` for `ε ∈ (0, ε₀]`, `n ≥ n₀` (`ancestor_symmetry`).

Proof: the argument of `F_symmetry`, reading the word backward, with pre-burger intervals in
place of `F`-excursions (`count_badB`), the time-reflected walk event (`GaB_of_PsiR`; positive
probability by the support theorem for the reflected target path), and
`prop-infinite-F` for no-order times (`infinite_noOrder_of_shimura`) and flexible orders
(`infinite_flex_of_shimura`, which gives `φ̄ < ∞` a.s.).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

/-! ### Translation -/

lemma preB_tr (c : ℤ) (X : Seq) (k : ℤ) : PreB (tr c X) k ↔ PreB X (k + c) := by
  unfold PreB; simp only [tr, show k + 1 + c = k + c + 1 by ring]

lemma appB_tr (c : ℤ) (X : Seq) (i k : ℤ) : AppB (tr c X) i k ↔ AppB X (i + c) (k + c) := by
  unfold AppB
  rw [preB_tr, window_tr, show k + 1 + c = k + c + 1 by ring, show i - 1 + c = i + c - 1 by ring]

lemma hasPhiB_tr (c : ℤ) (X : Seq) (k : ℤ) : HasPhiB (tr c X) k ↔ HasPhiB X (k + c) := by
  unfold HasPhiB
  constructor
  · rintro ⟨j, hj, hw⟩
    rw [window_tr, show k + 1 + c = k + c + 1 by ring] at hw
    exact ⟨j + c, by omega, hw⟩
  · rintro ⟨j, hj, hw⟩
    refine ⟨j - c, by omega, ?_⟩
    rw [window_tr, show k + 1 + c = k + c + 1 by ring, show j - c + c = j by ring]
    exact hw

lemma phiB_tr (c : ℤ) (X : Seq) (k : ℤ) (h : HasPhiB X (k + c)) :
    phiB (tr c X) k = phiB X (k + c) - c := by
  have h' : HasPhiB (tr c X) k := (hasPhiB_tr c X k).2 h
  obtain ⟨a1, a2, a3⟩ := phiB_spec h
  obtain ⟨b1, b2, b3⟩ := phiB_spec h'
  rw [window_tr, show k + 1 + c = k + c + 1 by ring] at b2
  apply le_antisymm
  · by_contra hc; push Not at hc
    have := b3 (phiB X (k + c) - c) (by omega) hc
    rw [window_tr, show k + 1 + c = k + c + 1 by ring, show phiB X (k + c) - c + c = phiB X (k + c)
      by ring] at this
    exact a2 this
  · by_contra hc; push Not at hc
    exact b2 (a3 _ (by omega) (by omega))

lemma KinB_tr (c : ℤ) (X : Seq) (i : ℤ) (n : ℕ) : KinB (tr c X) i n = KinB X (i + c) n - c := by
  classical
  by_cases h : ∃ k, i - n ≤ k ∧ k ≤ i - 1 ∧ AppB (tr c X) i k
  · obtain ⟨k, hk1, hk2, hk⟩ := h
    have hne : KinB (tr c X) i n ≠ i := KinB_ne_of hk1 hk2 hk
    have hk' : AppB X (i + c) (k + c) := (appB_tr c X i k).1 hk
    have hne' : KinB X (i + c) n ≠ i + c := KinB_ne_of (by omega) (by omega) hk'
    obtain ⟨a1, a2, a3, a4⟩ := KinB_spec hne
    obtain ⟨b1, b2, b3, b4⟩ := KinB_spec hne'
    apply le_antisymm
    · have := a4 (KinB X (i + c) n - c) (by omega) (by omega)
        ((appB_tr c X i _).2 (by rwa [sub_add_cancel]))
      omega
    · have := b4 (KinB (tr c X) i n + c) (by omega) (by omega) ((appB_tr c X i _).1 a3)
      omega
  · push Not at h
    have e1 : KinB (tr c X) i n = i := by
      by_contra hne
      obtain ⟨a1, a2, a3, -⟩ := KinB_spec hne
      exact h _ a1 a2 a3
    have e2 : KinB X (i + c) n = i + c := by
      by_contra hne
      obtain ⟨a1, a2, a3, -⟩ := KinB_spec hne
      exact h (KinB X (i + c) n - c) (by omega) (by omega)
        ((appB_tr c X i _).2 (by rwa [sub_add_cancel]))
    rw [e1, e2]; ring

lemma A0B_tr (X : Seq) (n : ℕ) (i : ℤ) : A0B X n i ↔ A0B (tr i X) n 0 := by
  unfold A0B
  rw [KinB_tr, zero_add, hasPhiB_tr, show KinB X i n - i + i = KinB X i n by ring]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma AεB_tr (X : Seq) (n : ℕ) (ε : ℝ) (i : ℤ) : AεB X n ε i ↔ AεB (tr i X) n ε 0 := by
  unfold AεB
  rw [← A0B_tr]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [KinB_tr, zero_add, phiB_tr i X _ (by rw [sub_add_cancel]; exact hA.2), sub_add_cancel]
    push_cast
    linarith
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [KinB_tr, zero_add, phiB_tr i X _ (by rw [sub_add_cancel]; exact hA.2), sub_add_cancel] at h
    push_cast at h
    linarith

lemma ShB_tr (X : Seq) (n L : ℕ) (i : ℤ) : ShB X n L i ↔ ShB (tr i X) n L 0 := by
  unfold ShB
  rw [← A0B_tr]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [KinB_tr, zero_add, phiB_tr i X _ (by rw [sub_add_cancel]; exact hA.2), sub_add_cancel]
    omega
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    rw [KinB_tr, zero_add, phiB_tr i X _ (by rw [sub_add_cancel]; exact hA.2), sub_add_cancel] at h
    omega

/-! ### Measurability -/

lemma depOn_KinB (i : ℤ) (n : ℕ) (P : ℤ → Prop) :
    DepOn (Finset.Icc (i - n) i) {X | P (KinB X i n)} := by
  intro X X' h
  have happ : ∀ k, i - n ≤ k → k ≤ i - 1 → (AppB X i k ↔ AppB X' i k) := by
    intro k hk1 hk2
    have hw : window X (k + 1) (i - 1) = window X' (k + 1) (i - 1) :=
      window_eq_of_agree fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    have hx : X (k + 1) = X' (k + 1) := h _ (by simp only [Finset.mem_Icc]; omega)
    unfold AppB PreB
    rw [hw, hx]
  have hK : KinB X i n = KinB X' i n := by
    classical
    unfold KinB
    have hf : (Finset.Icc (i - n) (i - 1)).filter (AppB X i) =
        (Finset.Icc (i - n) (i - 1)).filter (AppB X' i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (happ k h1 h2).1 h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (happ k h1 h2).2 h3⟩
    simp only [hf]
  simp only [Set.mem_ofPred_eq, hK]

lemma measurableSet_phiB (k : ℤ) (Q : ℤ → Prop) :
    MeasurableSet {X : Seq | HasPhiB X k ∧ Q (phiB X k)} := by
  have : {X : Seq | HasPhiB X k ∧ Q (phiB X k)} =
      ⋃ m : ℤ, ⋃ (_ : Q m ∧ k + 1 ≤ m), ({X | (window X (k + 1) m).orders ≠ []} ∩
        ⋂ j ∈ Finset.Ico (k + 1) m, {X | (window X (k + 1) j).orders = []}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_Ico, exists_prop]
    constructor
    · rintro ⟨hφ, hQ⟩
      obtain ⟨h1, h2, h3⟩ := phiB_spec hφ
      exact ⟨phiB X k, ⟨hQ, h1⟩, h2, fun j hj => h3 j hj.1 hj.2⟩
    · rintro ⟨m, ⟨hQ, hkm⟩, hm, hno⟩
      have hφ : HasPhiB X k := ⟨m, hkm, hm⟩
      obtain ⟨h1, h2, h3⟩ := phiB_spec hφ
      have hle : phiB X k ≤ m := csInf_le ⟨k + 1, fun j hj => hj.1⟩ ⟨hkm, hm⟩
      have hge : m ≤ phiB X k := by
        by_contra hc; push Not at hc
        exact h2 (hno _ ⟨h1, hc⟩)
      exact ⟨hφ, by rw [show phiB X k = m by omega]; exact hQ⟩
  rw [this]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
  refine ((depOn_window (a := k + 1) (b := m) (fun r => r.orders = [])).measurableSet.compl).inter ?_
  exact Finset.measurableSet_biInter _ fun j _ =>
    (depOn_window (a := k + 1) (b := j) (fun r => r.orders = [])).measurableSet

lemma measurableSet_byKB (n : ℕ) (R : ℤ → Seq → Prop) (hR : ∀ k, MeasurableSet {X | R k X}) :
    MeasurableSet {X : Seq | KinB X 0 n ≠ 0 ∧ R (KinB X 0 n) X} := by
  have : {X : Seq | KinB X 0 n ≠ 0 ∧ R (KinB X 0 n) X} =
      ⋃ k ∈ Finset.Icc (-(n : ℤ)) (-1), ({X | KinB X 0 n = k} ∩ {X | R k X}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a1, a2, -⟩ := KinB_spec h1
      exact ⟨KinB X 0 n, ⟨by omega, by omega⟩, rfl, h2⟩
    · rintro ⟨k, ⟨-, hk2⟩, rfl, h2⟩
      exact ⟨by omega, h2⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    ((depOn_KinB 0 n (fun j => j = k)).measurableSet).inter (hR k)

lemma measurableSet_A0B (n : ℕ) : MeasurableSet {X : Seq | A0B X n 0} :=
  measurableSet_byKB n (fun k X => HasPhiB X k) fun k => by
    simpa using measurableSet_phiB k (fun _ => True)

lemma measurableSet_AεB (n : ℕ) (ε : ℝ) : MeasurableSet {X : Seq | AεB X n ε 0} := by
  have h := measurableSet_byKB n
    (fun k X => HasPhiB X k ∧ ε * ((phiB X k : ℝ) - k) ≤ (phiB X k : ℝ) - (0 : ℤ))
    fun k => measurableSet_phiB k (fun m : ℤ => ε * ((m : ℝ) - k) ≤ (m : ℝ) - (0 : ℤ))
  convert h using 1
  ext X; simp only [Set.mem_ofPred_eq, AεB, A0B]; tauto

lemma measurableSet_ShB (n L : ℕ) : MeasurableSet {X : Seq | ShB X n L 0} := by
  have h := measurableSet_byKB n (fun k X => HasPhiB X k ∧ phiB X k - k < (L : ℤ))
    fun k => measurableSet_phiB k (fun m : ℤ => m - k < (L : ℤ))
  convert h using 1
  ext X; simp only [Set.mem_ofPred_eq, ShB, A0B]; tauto

/-! ### `φ̄ < ∞` a.s. -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma ae_hasPhiB {p : unitInterval}
    (hinf : ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex) :
    ∀ᵐ X ∂(mu p), ∀ k : ℤ, HasPhiB X k := by
  rw [ae_all_iff]
  intro k
  set S1 : Set Seq := {X | ∃ i : ℕ, 1 ≤ (window X 1 i).orders.count .flex}
  have hS1m : MeasurableSet S1 := by
    have : S1 = ⋃ i : ℕ, {X : Seq | 1 ≤ (window X 1 i).orders.count .flex} := by ext X; simp [S1]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (depOn_window (a := 1) (b := (i : ℤ)) (fun r => 1 ≤ r.orders.count .flex)).measurableSet
  have h1 : mu p S1ᶜ = 0 := ae_iff.1 (hinf.mono fun X hX => hX 1)
  have h2 : mu p {X | tr k X ∈ S1}ᶜ = 0 := by
    have := measure_tr_eq p k hS1m.compl
    rw [show {X : Seq | tr k X ∈ S1ᶜ} = {X | tr k X ∈ S1}ᶜ from rfl] at this
    rw [this, h1]
  rw [ae_iff]
  refine measure_mono_null (fun X hX => ?_) h2
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hX ⊢
  rintro ⟨i, hi⟩
  apply hX
  rw [window_tr] at hi
  have hne : (window X (1 + k) (i + k)).orders ≠ [] := by
    intro h0; rw [h0] at hi; simp at hi
  have hi1 : (1 : ℤ) ≤ i := by
    by_contra hlt; push Not at hlt
    rw [PS.window_empty X (by omega)] at hne; exact hne rfl
  exact ⟨i + k, by omega, by rwa [show 1 + k = k + 1 by ring] at hne⟩

/-! ### The walk event -/

/-- `M = ⌊n/2⌋ − 1`. -/
def Mh (n : ℕ) : ℕ := n / 2 - 1

/-- `GaB`: `KinB X i n ≥ −n` for `i ∈ [−M, −1]`. -/
def GaB (n : ℕ) : Set Seq := {X | ∀ i ∈ Finset.Icc (-(Mh n : ℤ)) (-1), -(n : ℤ) ≤ KinB X i n}

lemma measurableSet_GaB (n : ℕ) : MeasurableSet (GaB n) := by
  have : GaB n = ⋂ i ∈ Finset.Icc (-(Mh n : ℤ)) (-1), {X | -(n : ℤ) ≤ KinB X i n} := by
    ext X; simp [GaB]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (depOn_KinB i n (fun k => -(n : ℤ) ≤ k)).measurableSet

lemma GaB_of_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {n : ℕ} (hMn : Mh n ≤ n)
    (hW : ∀ t : ℤ, -((n : ℤ) + Mh n) ≤ t → t ≤ -(n : ℤ) - 1 →
      ∃ b, dB X b (-(Mh n : ℤ) - 1) + 1 ≤ dB X b t) : X ∈ GaB n := by
  intro i hi
  simp only [Finset.mem_Icc] at hi
  by_contra hc
  push Not at hc
  have hne : KinB X i n ≠ i := by omega
  obtain ⟨k1, k2, hk3, -⟩ := KinB_spec hne
  set k := KinB X i n
  obtain ⟨b, hb⟩ := hW k (by omega) (by omega)
  have := dB_le_of_appB hX b hk3 (s := -(Mh n : ℤ) - 1) (by omega) (by omega)
  omega

/-- `t ↦ −t` on `[−2, 2]`. -/
def negR : C(Set.Icc (-2 : ℝ) 2, Set.Icc (-2 : ℝ) 2) :=
  ⟨fun t => ⟨-(t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩,
    (continuous_subtype_val.neg).subtype_mk _⟩

/-- The time-reflected test function. -/
def PsiR : PathT2 →ᵇ ℝ := Psi.compContinuous ⟨fun γ => γ.comp negR, ContinuousMap.continuous_precomp _⟩

lemma PsiR_apply (γ : PathT2) : PsiR γ = Psi (γ.comp negR) := rfl

lemma GaB_of_PsiR {n : ℕ} (hn : 8 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hΨ : 0 < PsiR (ZnPath n X 2)) : X ∈ GaB n := by
  rw [PsiR_apply] at hΨ
  obtain ⟨h1, h2⟩ := Psi_pos hΨ
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM : Mh n + 1 = n / 2 := by simp only [Mh]; omega
  have hMn : Mh n ≤ n := by simp only [Mh]; omega
  refine GaB_of_walk hX hMn fun t ht1 ht2 => ?_
  set M := Mh n
  have hM2 : ((M + 1 : ℕ) : ℝ) * 2 ≤ n := by
    rw [hM]; have : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2; exact_mod_cast this
  have htm : |t| ≤ 2 * n := by rw [abs_le]; constructor <;> omega
  have hMm : |(-(M : ℤ) - 1)| ≤ 2 * n := by rw [abs_le]; constructor <;> omega
  set τ : Set.Icc (-2 : ℝ) 2 := ⟨-((t : ℝ) / n), by
    have := mem_Icc_div2 hn1 htm; constructor <;> linarith [this.1, this.2]⟩
  set σ : Set.Icc (-2 : ℝ) 2 := ⟨-(((-(M : ℤ) - 1 : ℤ) : ℝ) / n), by
    have := mem_Icc_div2 hn1 hMm; constructor <;> linarith [this.1, this.2]⟩
  have hτ : rho1 τ = τ := by
    refine rho1_of ?_ ?_
    · show 1 ≤ -((t : ℝ) / n)
      rw [neg_div', le_div_iff₀ hn0]
      have : (t : ℝ) ≤ -(n : ℝ) - 1 := by exact_mod_cast ht2
      linarith
    · show -((t : ℝ) / n) ≤ 3 / 2
      rw [neg_div', div_le_iff₀ hn0]
      have : -((n : ℝ) + M) ≤ t := by exact_mod_cast ht1
      have hMr : (M : ℝ) * 2 ≤ n := by
        have : ((M + 1 : ℕ) : ℝ) * 2 ≤ n := hM2
        push_cast at this; linarith
      linarith
  have hσ : rho0 σ = σ := by
    refine rho0_of ?_ ?_
    · show 0 ≤ -(((-(M : ℤ) - 1 : ℤ) : ℝ) / n)
      push_cast
      rw [neg_div', le_div_iff₀ hn0]; nlinarith
    · show -(((-(M : ℤ) - 1 : ℤ) : ℝ) / n) ≤ 1 / 2
      rw [neg_div', div_le_iff₀ hn0]
      have : ((M + 1 : ℕ) : ℝ) * 2 ≤ n := hM2
      push_cast at this ⊢
      linarith
  have hnegτ : negR τ = ⟨(t : ℝ) / n, mem_Icc_div2 hn1 htm⟩ := by
    apply Subtype.ext; simp [negR, τ]
  have hnegσ : negR σ = ⟨(((-(M : ℤ) - 1 : ℤ) : ℝ)) / n, mem_Icc_div2 hn1 hMm⟩ := by
    apply Subtype.ext; simp [negR, σ]
  have hmax := h2 τ
  rw [hτ, ContinuousMap.comp_apply, hnegτ] at hmax
  have hlow := h1 σ
  rw [hσ, ContinuousMap.comp_apply, hnegσ] at hlow
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have key : ∀ b, 1 / 2 < crd b (ZnPath n X 2 ⟨(t : ℝ) / n, mem_Icc_div2 hn1 htm⟩) →
      dB X b (-(M : ℤ) - 1) + 1 ≤ dB X b t := by
    intro b hb
    have e1 := dB_Zn2 hn1 hX htm b
    have e2 := dB_Zn2 hn1 hX hMm b
    have hlb : crd b (ZnPath n X 2 ⟨(((-(M : ℤ) - 1 : ℤ) : ℝ)) / n, mem_Icc_div2 hn1 hMm⟩) < 1 / 2 := by
      cases b <;> simp only [crd] <;> linarith [hlow.1, hlow.2]
    have : (dB X b (-(M : ℤ) - 1) : ℝ) < dB X b t := by
      rw [e1, e2]
      exact mul_lt_mul_of_pos_left (by linarith) hsn
    have : dB X b (-(M : ℤ) - 1) < dB X b t := by exact_mod_cast this
    omega
  rcases lt_max_iff.1 hmax with h | h
  · exact ⟨.H, key .H h⟩
  · exact ⟨.C, key .C h⟩

/-- `E Ψ_R(Z) > 0`, by the support theorem (target path `fPath ∘ neg`). -/
lemma integral_PsiR_pos (Sup : Imported.BMSupport) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) :
    0 < ∫ ω, PsiR (Zlimit B p 2 ω) ∂P' := by
  set fR : PathT2 := fPath.comp negR
  have hfR0 : fR ⟨0, by norm_num, by norm_num⟩ = 0 := by
    simp only [fR, ContinuousMap.comp_apply]
    have : negR ⟨0, by norm_num, by norm_num⟩ = ⟨0, by norm_num, by norm_num⟩ := by
      apply Subtype.ext; simp [negR]
    rw [this]; exact fPath_zero
  set K : Set PathT2 := Metric.closedBall fR (1 / 8)
  have hK : IsClosed K := Metric.isClosed_closedBall
  have hZ := aemeasurable_ZlimitT B hB p 2
  set ν := P'.map (Zlimit B p 2)
  rw [← integral_map hZ PsiR.continuous.aestronglyMeasurable]
  have hle : ∫ γ, K.indicator (1 : PathT2 → ℝ) γ ∂ν ≤ ∫ γ, PsiR γ ∂ν := by
    refine integral_mono ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet)
      (PsiR.integrable ν) (fun γ => ?_)
    by_cases hγ : γ ∈ K
    · rw [Set.indicator_of_mem hγ, PsiR_apply, Psi_one_of_near, Pi.one_apply]
      refine (ContinuousMap.dist_le (by norm_num)).2 fun t => ?_
      have := (ContinuousMap.dist_apply_le_dist (f := γ) (g := fR) (negR t)).trans hγ
      simp only [fR, ContinuousMap.comp_apply] at this ⊢
      have hnn : negR (negR t) = t := by apply Subtype.ext; simp [negR]
      rwa [hnn] at this
    · rw [Set.indicator_of_notMem hγ]; exact (Psi_mem _).1
  rw [integral_indicator_one hK.measurableSet] at hle
  refine lt_of_lt_of_le ?_ hle
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hZ hK.measurableSet]
  have hpos := Sup P' B hB hind p hp 2 ⟨by norm_num, by norm_num⟩ fR hfR0 (1 / 16) (by norm_num)
  have hsub : {ω | dist (Zlimit B p 2 ω) fR < 1 / 16} ⊆ Zlimit B p 2 ⁻¹' K := by
    intro ω hω
    have hω' : dist (Zlimit B p 2 ω) fR < 1 / 16 := hω
    show dist (Zlimit B p 2 ω) fR ≤ 1 / 8
    exact le_of_lt (lt_of_lt_of_le hω' (by norm_num))
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub)))
    (measure_ne_top _ _)

lemma integral_PsiR_le_one (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) :
    ∫ ω, PsiR (Zlimit B p 2 ω) ∂P' ≤ 1 := by
  have := integral_mono_of_nonneg (μ := P') (f := fun ω => PsiR (Zlimit B p 2 ω))
    (g := fun _ => (1 : ℝ)) (Eventually.of_forall fun ω => (Psi_mem _).1) (integrable_const 1)
    (Eventually.of_forall fun ω => (Psi_mem _).2)
  simpa using this

lemma eventually_GaB (p : unitInterval) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    {I : ℝ} (hI : I = ∫ ω, PsiR (Zlimit B p 2 ω) ∂P') (hIpos : 0 < I) :
    ∀ᶠ n in atTop, I / 2 ≤ (mu p (GaB n)).toReal := by
  have hlim := burger_limit p 2 two_pos P' B hB hind PsiR
  rw [← hI] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, I / 2 < ∫ X, PsiR (ZnPath n X 2) ∂(mu p) :=
    hlim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 8] with n hn hn8
  refine le_trans hn.le ?_
  have hG := measurableSet_GaB n
  by_cases hint : Integrable (fun X => PsiR (ZnPath n X 2)) (mu p)
  · rw [← measureReal_def, ← integral_indicator_one hG]
    refine integral_mono_ae hint ((integrable_const (μ := mu p) (1 : ℝ)).indicator hG) ?_
    filter_upwards [ae_noflex p] with X hX
    rcases (Psi_mem ((ZnPath n X 2).comp negR)).1.lt_or_eq with hpos | h0
    · rw [Set.indicator_of_mem (GaB_of_PsiR hn8 hX hpos), Pi.one_apply]; exact (Psi_mem _).2
    · rw [PsiR_apply, ← h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) X
  · rw [integral_undef hint]; exact ENNReal.toReal_nonneg

/-! ### `P(A_0^n(0)) → 1`, `P(Sh_0) → 0` -/

lemma burger_of_noOrd {X : Seq} {a b : ℤ} (hab : a ≤ b) (h : (window X a b).orders = []) :
    ∃ c, X a = .burger c := by
  rw [window_cons X hab] at h
  rcases hx : X a with c | c | _
  · exact ⟨c, rfl⟩
  · rw [hx] at h; simp [Reduced.stepLeft] at h
  · rw [hx] at h; simp [Reduced.stepLeft] at h

lemma A0B_of_noOrd {X : Seq} (hφ : ∀ k, HasPhiB X k) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (hw : (window X (-(j : ℤ)) (-1)).orders = []) : A0B X n 0 := by
  have hP : PreB X (-(j : ℤ) - 1) := by
    obtain ⟨c, hc⟩ := burger_of_noOrd (by omega) hw
    exact ⟨c, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring]; exact hc⟩
  have happ : AppB X 0 (-(j : ℤ) - 1) :=
    ⟨hP, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]; exact hw⟩
  exact ⟨KinB_ne_of (by omega) (by omega) happ, hφ _⟩

/-- `{∀ j ∈ [a, n−1], X(−j,−1)` contains an order`}`. -/
def NoNO (a n : ℕ) : Set Seq :=
  {X | ∀ j : ℕ, a ≤ j → j + 1 ≤ n → (window X (-(j : ℤ)) (-1)).orders ≠ []}

lemma measurableSet_NoNO (a n : ℕ) : MeasurableSet (NoNO a n) := by
  have : NoNO a n = ⋂ j : ℕ, ⋂ (_ : a ≤ j ∧ j + 1 ≤ n),
      {X : Seq | (window X (-(j : ℤ)) (-1)).orders ≠ []} := by
    ext X; simp [NoNO]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    ((depOn_window (a := -(j : ℤ)) (b := -1) (fun r => r.orders = [])).measurableSet).compl

lemma tendsto_NoNO {p : unitInterval}
    (hno : ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ j > n, (window X (-(j : ℤ)) (-1)).orders = []) (a : ℕ) :
    Tendsto (fun n => mu p (NoNO a n)) atTop (𝓝 0) := by
  have hanti : Antitone (NoNO a) := fun n n' h X hX j hj1 hj2 => hX j hj1 (hj2.trans h)
  have h := tendsto_measure_iInter_atTop (μ := mu p) (fun n => (measurableSet_NoNO a n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have h0 : mu p (⋂ n, NoNO a n) = 0 := by
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 hno)
    simp only [Set.mem_iInter] at hX
    simp only [Set.mem_ofPred_eq, not_forall, not_exists]
    exact ⟨a, fun j ⟨hj, hw⟩ => hX (j + 2) j (by omega) (by omega) hw⟩
  rwa [h0] at h

lemma ShB_imp {X : Seq} {n L : ℕ} (h : ShB X n L 0) : X ∈ NoNO L n := by
  intro j hj1 hj2 hw
  obtain ⟨hA, hlt⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0B_facts hA
  have hj0 : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    subst this
    rw [PS.window_empty X (by norm_num)] at hw
    -- `X(0, −1)` is empty: no constraint; but `L ≤ 0` then `hlt` is impossible
    have : (L : ℤ) = 0 := by omega
    omega
  have hP : PreB X (-(j : ℤ) - 1) := by
    obtain ⟨c, hc⟩ := burger_of_noOrd (by omega) hw
    exact ⟨c, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring]; exact hc⟩
  have happ : AppB X 0 (-(j : ℤ) - 1) :=
    ⟨hP, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]; exact hw⟩
  have := (KinB_spec hA.1).2.2.2 _ (by omega) (by omega) happ
  omega

lemma tendsto_A0B {p : unitInterval} (hφ : ∀ᵐ X ∂(mu p), ∀ k, HasPhiB X k)
    (hno : ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ j > n, (window X (-(j : ℤ)) (-1)).orders = []) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, 1 - η ≤ (mu p {X | A0B X n 0}).toReal := by
  intro η hη
  have h := tendsto_NoNO hno 1
  have h' : ∀ᶠ n : ℕ in atTop, (mu p (NoNO 1 n)).toReal < η := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [h'] with n hn
  have hm := measurableSet_NoNO 1 n
  have hsub : (NoNO 1 n)ᶜ ≤ᵐ[mu p] {X | A0B X n 0} := by
    filter_upwards [hφ] with X hX hc
    simp only [Set.mem_compl_iff, NoNO, Set.mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨j, hj1, hj2, hw⟩ := hc
    exact A0B_of_noOrd hX hj1 hj2 hw
  have h1 := measure_mono_ae hsub
  rw [prob_compl_eq_one_sub hm] at h1
  have h2 : (1 - mu p (NoNO 1 n)).toReal ≤ (mu p {X | A0B X n 0}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  linarith

lemma tendsto_ShB {p : unitInterval}
    (hno : ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ j > n, (window X (-(j : ℤ)) (-1)).orders = []) (L : ℕ) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, (mu p {X | ShB X n L 0}).toReal ≤ η := by
  intro η hη
  have h := tendsto_NoNO hno L
  have h' : ∀ᶠ n : ℕ in atTop, (mu p (NoNO L n)).toReal < η := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [h'] with n hn
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ShB_imp hX))
    hn.le

/-! ### The expectation inequality -/

lemma main_ineqB (p : unitInterval) {n : ℕ} (hn : 12 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) :
    (mu p {X | A0B X n 0}).toReal - (1 - (mu p (GaB n)).toReal) -
        (mu p {X | ShB X n L 0}).toReal - (3 * (2 * ε + 1 / L) + 3 / n) ≤
      (mu p {X | AεB X n ε 0}).toReal := by
  classical
  set M : ℕ := Mh n
  have hMn : M ≤ n := by simp only [M, Mh]; omega
  set R := Finset.Icc (-(M : ℤ)) (-1)
  have hRcard : (R.card : ℝ) = M := by
    simp only [R, Int.card_Icc]
    rw [show (-1 + 1 - -(M : ℤ)) = (M : ℤ) by ring]; simp
  set SA : ℤ → Set Seq := fun i => {X | A0B X n i}
  set SE : ℤ → Set Seq := fun i => {X | AεB X n ε i}
  set SS : ℤ → Set Seq := fun i => {X | ShB X n L i}
  have hSA : ∀ i, SA i = {X | tr i X ∈ {X | A0B X n 0}} := fun i => by
    ext X; simp only [SA, Set.mem_ofPred_eq]; exact A0B_tr X n i
  have hSE : ∀ i, SE i = {X | tr i X ∈ {X | AεB X n ε 0}} := fun i => by
    ext X; simp only [SE, Set.mem_ofPred_eq]; exact AεB_tr X n ε i
  have hSS : ∀ i, SS i = {X | tr i X ∈ {X | ShB X n L 0}} := fun i => by
    ext X; simp only [SS, Set.mem_ofPred_eq]; exact ShB_tr X n L i
  have mA : ∀ i, MeasurableSet (SA i) := fun i => by
    rw [hSA]; exact measurable_tr i (measurableSet_A0B n)
  have mE : ∀ i, MeasurableSet (SE i) := fun i => by
    rw [hSE]; exact measurable_tr i (measurableSet_AεB n ε)
  have mS : ∀ i, MeasurableSet (SS i) := fun i => by
    rw [hSS]; exact measurable_tr i (measurableSet_ShB n L)
  have pA : ∀ i, mu p (SA i) = mu p {X | A0B X n 0} := fun i => by
    rw [hSA]; exact measure_tr_eq p i (measurableSet_A0B n)
  have pE : ∀ i, mu p (SE i) = mu p {X | AεB X n ε 0} := fun i => by
    rw [hSE]; exact measure_tr_eq p i (measurableSet_AεB n ε)
  have pS : ∀ i, mu p (SS i) = mu p {X | ShB X n L 0} := fun i => by
    rw [hSS]; exact measure_tr_eq p i (measurableSet_ShB n L)
  have mG := measurableSet_GaB n
  set C : ℝ := (2 * ε + 1 / L) * n + 1
  have hpt : ∀ X, (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) - M * (GaB n)ᶜ.indicator 1 X -
      (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) - C ≤ ∑ i ∈ R, (SE i).indicator 1 X := by
    intro X
    rw [sum_indicator_eq_card, sum_indicator_eq_card, sum_indicator_eq_card]
    have hC0 : 0 ≤ C := by positivity
    by_cases hX : X ∈ GaB n
    · rw [Set.indicator_of_notMem (by simpa using hX), mul_zero, sub_zero]
      have := count_badB (X := X) (n := n) (M := M) hMn hε0 hε1 hL hX
      have e1 : (R.filter (fun i => X ∈ SA i)) = R.filter (A0B X n) := rfl
      have e2 : (R.filter (fun i => X ∈ SE i)) = R.filter (AεB X n ε) := rfl
      have e3 : (R.filter (fun i => X ∈ SS i)) = R.filter (ShB X n L) := rfl
      rw [e1, e2, e3]
      linarith
    · rw [Set.indicator_of_mem (by simpa using hX), Pi.one_apply, mul_one]
      have hle : ((R.filter (fun i => X ∈ SA i)).card : ℝ) ≤ M := by
        rw [← hRcard]; exact_mod_cast Finset.card_filter_le _ _
      have h0 : (0 : ℝ) ≤ (R.filter (fun i => X ∈ SS i)).card := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (R.filter (fun i => X ∈ SE i)).card := Nat.cast_nonneg _
      linarith
  have iA : Integrable (fun X => ∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mA i)
  have iE : Integrable (fun X => ∑ i ∈ R, (SE i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mE i)
  have iS : Integrable (fun X => ∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mS i)
  have iG : Integrable (fun X => (M : ℝ) * (GaB n)ᶜ.indicator 1 X) (mu p) :=
    (integrable_ind p mG.compl).const_mul _
  have iL : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (GaB n)ᶜ.indicator 1 X - (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) - C) (mu p) :=
    ((iA.sub iG).sub iS).sub (integrable_const C)
  have hint := integral_mono iL iE hpt
  have iAG : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (GaB n)ᶜ.indicator 1 X) (mu p) := iA.sub iG
  have iAGS : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (GaB n)ᶜ.indicator 1 X - (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X)) (mu p) :=
    iAG.sub iS
  rw [integral_sub iAGS (integrable_const C), integral_sub iAG iS, integral_sub iA iG,
    integral_const_mul, integral_finsetSum _ (fun i _ => integrable_ind p (mA i)),
    integral_finsetSum _ (fun i _ => integrable_ind p (mS i)),
    integral_finsetSum _ (fun i _ => integrable_ind p (mE i)), integral_indicator_one mG.compl,
    integral_const] at hint
  simp only [integral_indicator_one (mA _), integral_indicator_one (mE _),
    integral_indicator_one (mS _), measureReal_def, pA, pE, pS, Finset.sum_const, nsmul_eq_mul,
    hRcard, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  rw [prob_compl_eq_one_sub mG, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one] at hint
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM3 : (n : ℝ) ≤ 3 * M := by
    have : n ≤ 3 * M := by simp only [M, Mh]; omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by linarith
  have hCM : C ≤ M * (3 * (2 * ε + 1 / L) + 3 / n) := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h2 : 0 ≤ 2 * ε + 1 / (L : ℝ) := by positivity
    have : M * (3 * (2 * ε + 1 / L) + 3 / n) = 3 * M * (2 * ε + 1 / L) + 3 * M / n := by ring
    rw [this]
    have h3 : (1 : ℝ) ≤ 3 * M / n := by rw [le_div_iff₀ hn0]; linarith
    have h4 : (2 * ε + 1 / L) * n ≤ 3 * M * (2 * ε + 1 / L) := by nlinarith
    simp only [C]; linarith
  set a := (mu p {X | A0B X n 0}).toReal
  set e := (mu p {X | AεB X n ε 0}).toReal
  set g := (mu p (GaB n)).toReal
  set sh := (mu p {X | ShB X n L 0}).toReal
  have key : (M : ℝ) * (a - (1 - g) - sh - (3 * (2 * ε + 1 / L) + 3 / n)) ≤ M * e := by
    have : (M : ℝ) * a - M * (1 - g) - M * sh - C ≤ M * e := by linarith
    nlinarith
  exact le_of_mul_le_mul_left key hM0

/-! ### Lemma `prop-ancestor-symmetry` -/

/-- **Lemma `prop-ancestor-symmetry`** (conditional on Shimura's results and the support
theorem). -/
theorem ancestor_symmetry (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 / 3 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ n0 : ℕ, ∀ ε, 0 < ε → ε ≤ ε0 →
      ∀ n, n0 ≤ n → 3 * q0 ≤ (mu p {X | AεB X n ε 0}).toReal := by
  set I := ∫ ω, PsiR (Zlimit B p 2 ω) ∂P'
  have hI0 : 0 < I := integral_PsiR_pos Sup B hB hind p hp
  set q := I / 2 with hq
  have hq0 : 0 < q := by positivity
  have hφ := ae_hasPhiB (XA.infinite_flex_of_shimura Shi Shi2 B hB hind p hp0 hp)
  have hno := XA.infinite_noOrder_of_shimura Shi Shi2 B hB hind p hp0 hp
  obtain ⟨L, hL⟩ := exists_nat_gt (48 / q)
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLq : 3 / (L : ℝ) ≤ q / 16 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    rw [div_lt_iff₀ hq0] at hL
    nlinarith
  set ε0 := min 1 (q / 96)
  have hε0 : 0 < ε0 := lt_min one_pos (by positivity)
  have hev := (eventually_GaB p B hB hind rfl hI0).and ((tendsto_A0B hφ hno (q / 8)
    (by positivity)).and ((tendsto_ShB hno L (q / 8) (by positivity)).and
      (eventually_ge_atTop (max 12 ⌈24 / q⌉₊))))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  refine ⟨q / 6, by positivity, by linarith [integral_PsiR_le_one (P' := P') B p], ε0, hε0, n0,
    fun ε hε hεε n hn => ?_⟩
  obtain ⟨hG, hA, hS, hN⟩ := hn0 n hn
  have hn3 : 12 ≤ n := (le_max_left _ _).trans hN
  have hn24 : (24 / q : ℝ) ≤ n := by
    have := (Nat.le_ceil (24 / q)).trans (by exact_mod_cast (le_max_right _ _).trans hN :
      (⌈24 / q⌉₊ : ℝ) ≤ n)
    exact this
  have hn0' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3n : 3 / (n : ℝ) ≤ q / 8 := by
    rw [div_le_div_iff₀ hn0' (by norm_num)]
    rw [div_le_iff₀ hq0] at hn24
    linarith
  have hε1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have hεq : 6 * ε ≤ q / 16 := by have := hεε.trans (min_le_right _ _); linarith
  have hmain := main_ineqB p hn3 hε.le hε1 hL1
  have hG' : q ≤ (mu p (GaB n)).toReal := by rw [hq]; exact hG
  have : 3 * (2 * ε + 1 / (L : ℝ)) + 3 / n ≤ q / 16 + q / 16 + q / 8 := by
    have : 3 * (2 * ε + 1 / (L : ℝ)) = 6 * ε + 3 / L := by ring
    rw [this]; linarith
  linarith

end AO
end GMS
