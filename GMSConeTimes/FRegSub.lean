import GMSConeTimes.KReg

/-!
# Lemma `prop-F-regularity-subsequence`

Notation of §4: `J > m` iff `X(−m,−1)` has no burgers; `E_m(ε) = {J > m}` ∩ {`X(−m,−1)` has at
least `ε√m` orders of each type}; `a_m(ε) = P(E_m(ε) | J > m)`.

**Lemma `prop-F-regularity-subsequence`.** There are `ε₀ > 0` and `q₀ ∈ (0,1)` such that for
`ε ∈ (0, ε₀]` there are arbitrarily large `m` with `a_m(ε) ≥ q₀`. We state it as
`∀ j, ∃ m ≥ j, q₀ P(J > m) ≤ P(E_m(ε))`.

Proof as in the paper: `{K_n = m+1}` is the intersection of `{X(1,m)` has no burgers`}` and an
event `Rest_m` depending on `X_{m+1} … X_n` (`Kin_eq_iff`); on it `X(1,K_n)` has the same orders
as `X(1,m)` plus one `F`. With Lemma `prop-K-regularity`, some `m ≥ j` has
`P(G_n(ε) | K_n = m+1) ≥ q₀`. Then translation invariance turns `X(1,m)` into `X(−m,−1)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace KR

open XA FS Sheffield.Proved.IS
open scoped Classical

/-- `E_m(ε)` read forward: `X(1,m)` has no burgers and `≥ ε√m` orders of each type. -/
def Ef (m : ℕ) (ε : ℝ) (r : Reduced) : Prop :=
  r.burgers = [] ∧ ∀ b, ε * √(m : ℝ) ≤ cO r b

/-- The future part of `{K_n = m+1}`. -/
def Rest (n m : ℕ) : Set Seq :=
  {X | X ((m : ℤ) + 1) = .flex ∧ ∀ j : ℤ, (m : ℤ) + 2 ≤ j → j ≤ n → ¬ AppF X m j}

lemma appF_shift {X : Seq} {m : ℕ} (h0 : (window X 1 m).burgers = []) {j : ℤ}
    (hj : (m : ℤ) + 1 ≤ j) : AppF X 0 j ↔ AppF X m j := by
  unfold AppF
  rw [show (0 : ℤ) + 1 = 1 by ring]
  have hw : (window X 1 (j - 1)).burgers = (window X ((m : ℤ) + 1) (j - 1)).burgers := by
    unfold window
    rw [Sheffield.Proved.segment_append X 1 m (j - 1) (by omega) (by omega)]
    exact reduce_append_noBurgers h0 _
  rw [hw]

lemma Kin_eq_iff {X : Seq} {n m : ℕ} (hmn : m + 1 ≤ n) :
    Kin X 0 n = (m : ℤ) + 1 ↔ (window X 1 m).burgers = [] ∧ X ∈ Rest n m := by
  constructor
  · intro hK
    have hne : Kin X 0 n ≠ 0 := by omega
    obtain ⟨-, -, happ, hmax⟩ := Kin_spec hne
    rw [hK] at happ
    obtain ⟨hF, hb⟩ := happ
    rw [show (m : ℤ) + 1 - 1 = m by ring] at hb
    refine ⟨hb, hF, fun j hj1 hj2 happ' => ?_⟩
    have := hmax j (by omega) (by omega) ((appF_shift hb (by omega)).2 happ')
    omega
  · rintro ⟨hb, hF, hrest⟩
    have happ : AppF X 0 ((m : ℤ) + 1) := ⟨hF, by rw [show (m : ℤ) + 1 - 1 = m by ring]; exact hb⟩
    have hle : (m : ℤ) + 1 ≤ Kin X 0 n := by
      unfold Kin
      have hmem : (m : ℤ) + 1 ∈ (Finset.Icc ((0 : ℤ) + 1) (0 + n)).filter (AppF X 0) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, happ⟩
      rw [dif_pos ⟨_, hmem⟩]
      exact Finset.le_max' _ _ hmem
    have hne : Kin X 0 n ≠ 0 := by omega
    obtain ⟨-, h2, h3, -⟩ := Kin_spec hne
    by_contra hcon
    exact hrest (Kin X 0 n) (by omega) (by omega) ((appF_shift hb (by omega)).1 h3)

lemma cO_appended {X : Seq} {m : ℕ} (h0 : (window X 1 m).burgers = [])
    (hF : X ((m : ℤ) + 1) = .flex) (b : Burger) :
    cO (window X 1 ((m : ℤ) + 1)) b = cO (window X 1 m) b := by
  have hw : window X 1 ((m : ℤ) + 1) = (window X 1 m).step (X ((m : ℤ) + 1)) := by
    unfold window
    rw [segment_snoc X (by omega), show (m : ℤ) + 1 - 1 = m by ring, Sheffield.Proved.reduce_snoc]
  rw [hw, hF]
  simp only [Reduced.step, Reduced.fill, h0, extractLast]
  simp [cO]

lemma depOn_Rest (n m : ℕ) : DepOn (Finset.Icc ((m : ℤ) + 1) (max ((m : ℤ) + 1) n)) (Rest n m) := by
  intro X X' h
  have hXm : X ((m : ℤ) + 1) = X' ((m : ℤ) + 1) := h _ (by simp)
  have happ : ∀ j : ℤ, (m : ℤ) + 2 ≤ j → j ≤ n → (AppF X m j ↔ AppF X' m j) := by
    intro j hj1 hj2
    have hw : window X ((m : ℤ) + 1) (j - 1) = window X' ((m : ℤ) + 1) (j - 1) :=
      window_eq_of_agree fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    have hXj : X j = X' j := h j (by simp only [Finset.mem_Icc]; omega)
    simp only [AppF, hXj, hw]
  simp only [Rest, Set.mem_ofPred_eq, hXm]
  refine and_congr Iff.rfl (forall_congr' fun j => imp_congr_right fun hj1 =>
    imp_congr_right fun hj2 => not_congr (happ j hj1 hj2))

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-F-regularity-subsequence`** (conditional on the imported results). -/
theorem F_regularity_subsequence (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ j : ℕ, ∃ m ≥ j,
      q0 * (mu p {X | (window X (-(m : ℤ)) (-1)).burgers = []}).toReal ≤
        (mu p {X | Ef m ε (window X (-(m : ℤ)) (-1))}).toReal := by
  obtain ⟨q0, hq0, hq03, ε0, hε0, n0, hKR⟩ := K_regularity Shi Shi2 Sup NotMin B hB hind p hp0 hp
  refine ⟨q0, hq0, by linarith, ε0, hε0, fun ε hε hεε j => ?_⟩
  have hinf := XA.infinite_flex_of_shimura Shi Shi2 B hB hind p hp0 hp
  have hdecay := FS.tendsto_cF_le hinf (j + 1)
  have hdecay' : ∀ᶠ n : ℕ in atTop, (mu p {X | cF (window X 1 n) ≤ j + 1}).toReal ≤ q0 / 2 := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdecay
    rw [ENNReal.toReal_zero] at this
    exact (this.eventually (gt_mem_nhds (by positivity))).mono fun n hn => hn.le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hdecay'.and (eventually_ge_atTop (max n0 (j + 2))))
  obtain ⟨hsmall, hn1⟩ := hn n le_rfl
  have hG := hKR ε hε hεε n ((le_max_left _ _).trans hn1)
  -- events by the value of `K_n`
  set V := Finset.Icc (j : ℤ) (n - 1)
  set A : ℤ → Set Seq := fun m => G n ε ∩ {X | Kin X 0 n = m + 1}
  set Kset : ℤ → Set Seq := fun m => {X | Kin X 0 n = m + 1}
  have hcov : G n ε ⊆ {X | cF (window X 1 n) ≤ j + 1} ∪ ⋃ m ∈ V, A m := by
    intro X hX
    by_cases hK : Kin X 0 n ≤ j
    · left; exact cF_le_of_Kin_lt hX.1 (by omega)
    · right
      obtain ⟨-, h2, -⟩ := Kin_spec hX.1
      refine Set.mem_biUnion (x := Kin X 0 n - 1) ?_ ⟨hX, by simp⟩
      simp only [V, Finset.coe_Icc, Set.mem_Icc]; omega
  have hmeasK : ∀ m : ℤ, MeasurableSet (Kset m) := fun m =>
    (depOn_Kin 0 n (fun k => k = m + 1)).measurableSet
  have hmeasG : MeasurableSet (G n ε) := by
    have h := measurableSet_byK n (fun k X => ∀ b, ε * √(k : ℝ) ≤ cO (window X 1 k) b)
      fun k => (depOn_window (a := 1) (b := k)
        (fun r => ∀ b, ε * √(k : ℝ) ≤ cO r b)).measurableSet
    exact h
  -- `Σ_m P(A m) ≥ 3q₀/2`
  have hsumA : 3 * q0 / 2 ≤ ∑ m ∈ V, (mu p (A m)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top (mu p) _) (measure_mono (μ := mu p) hcov)
    have h2 : (mu p ({X | cF (window X 1 n) ≤ j + 1} ∪ ⋃ m ∈ V, A m)).toReal ≤
        (mu p {X | cF (window X 1 n) ≤ j + 1}).toReal + ∑ m ∈ V, (mu p (A m)).toReal := by
      refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
      have := measureReal_biUnion_finset_le (μ := mu p) V A
      simpa only [measureReal_def] using this
    linarith
  have hsumK : ∑ m ∈ V, (mu p (Kset m)).toReal ≤ 1 := by
    have := measureReal_biUnion_finset (μ := mu p) (s := V) (f := Kset)
      (fun k _ k' _ hkk => by
        simp only [Function.onFun]
        rw [Set.disjoint_left]; intro X h1 h2
        simp only [Kset, Set.mem_ofPred_eq] at h1 h2
        exact hkk (by omega))
      (fun k _ => hmeasK k)
    simp only [measureReal_def] at this
    rw [← this]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- pick `m` with `q₀ P(K = m+1) ≤ P(A m)` and `P(A m) > 0`
  obtain ⟨m, hmV, hApos, hmA⟩ : ∃ m ∈ V, 0 < (mu p (A m)).toReal ∧
      q0 * (mu p (Kset m)).toReal ≤ (mu p (A m)).toReal := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ m ∈ V, (mu p (A m)).toReal ≤ q0 * (mu p (Kset m)).toReal := by
      intro m hm
      rcases (show 0 ≤ (mu p (A m)).toReal from ENNReal.toReal_nonneg).lt_or_eq with hpos | h0
      · exact (hcon m hm hpos).le
      · rw [← h0]; exact mul_nonneg hq0.le ENNReal.toReal_nonneg
    have := Finset.sum_le_sum hle
    rw [← Finset.mul_sum] at this
    nlinarith
  have hm0 : 0 ≤ m := by simp only [V, Finset.mem_Icc] at hmV; omega
  have hmn : m + 1 ≤ n := by simp only [V, Finset.mem_Icc] at hmV; omega
  set mN := m.toNat
  have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg hm0
  -- the decomposition
  set Ef' : Set Seq := {X | (window X 1 mN).burgers = [] ∧
    ∀ b, ε * √((mN : ℝ) + 1) ≤ cO (window X 1 mN) b}
  set Jf : Set Seq := {X | (window X 1 mN).burgers = []}
  have hA : A m = Ef' ∩ Rest n mN := by
    ext X
    simp only [A, G, Set.mem_inter_iff, Set.mem_ofPred_eq, Ef']
    rw [← hmN, Kin_eq_iff (by omega)]
    constructor
    · rintro ⟨⟨-, hcO⟩, hb, hR⟩
      refine ⟨⟨hb, fun b => ?_⟩, hR⟩
      have := hcO b
      have hK : Kin X 0 n = (mN : ℤ) + 1 := (Kin_eq_iff (by omega)).2 ⟨hb, hR⟩
      rw [hK, cO_appended hb hR.1] at this
      push_cast at this
      exact this
    · rintro ⟨⟨hb, hcO⟩, hR⟩
      have hK : Kin X 0 n = (mN : ℤ) + 1 := (Kin_eq_iff (by omega)).2 ⟨hb, hR⟩
      refine ⟨⟨by omega, fun b => ?_⟩, hb, hR⟩
      rw [hK, cO_appended hb hR.1]
      push_cast
      exact hcO b
  have hKs : Kset m = Jf ∩ Rest n mN := by
    ext X
    simp only [Kset, Set.mem_inter_iff, Set.mem_ofPred_eq, Jf]
    rw [← hmN]; exact Kin_eq_iff (by omega)
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) mN) (Finset.Icc ((mN : ℤ) + 1) (max ((mN : ℤ) + 1) n)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  have hpA : mu p (A m) = mu p Ef' * mu p (Rest n mN) := by
    rw [hA]
    exact indep_inter p hdisj (depOn_window (a := 1) (b := (mN : ℤ))
      (fun r => r.burgers = [] ∧ ∀ b, ε * √((mN : ℝ) + 1) ≤ cO r b)) (depOn_Rest n mN)
  have hpK : mu p (Kset m) = mu p Jf * mu p (Rest n mN) := by
    rw [hKs]
    exact indep_inter p hdisj (depOn_window (a := 1) (b := (mN : ℤ)) (fun r => r.burgers = []))
      (depOn_Rest n mN)
  rw [hpA, ENNReal.toReal_mul] at hApos hmA
  rw [hpK, ENNReal.toReal_mul] at hmA
  have hR : 0 < (mu p (Rest n mN)).toReal := by
    rcases (show 0 ≤ (mu p (Rest n mN)).toReal from ENNReal.toReal_nonneg).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hApos; exact absurd hApos (lt_irrefl _)
  have hmain : q0 * (mu p Jf).toReal ≤ (mu p Ef').toReal := by
    have : q0 * (mu p Jf).toReal * (mu p (Rest n mN)).toReal ≤
        (mu p Ef').toReal * (mu p (Rest n mN)).toReal := by linarith
    exact le_of_mul_le_mul_right this hR
  have hjm : (j : ℤ) ≤ m := by simp only [V, Finset.mem_Icc] at hmV; omega
  refine ⟨mN, by omega, ?_⟩
  rw [measure_window_back p (fun r => r.burgers = []) mN,
    measure_window_back p (fun r => Ef mN ε r) mN]
  refine hmain.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
  refine ⟨hX.1, fun b => le_trans ?_ (hX.2 b)⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hε.le

end KR
end GMS
