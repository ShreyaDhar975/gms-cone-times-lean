import GMSConeTimes.AppKReg

/-!
# Appendix A: the analogue of Lemma `prop-F-regularity-subsequence`

`EfO m ε r`: `r` has no orders and at least `ε√m` burgers of each type (the event `E_m(ε)` of
Proposition `prop-ancestor-reg` for `r = X(1,m)`).

**`regSubB`.** There are `q₀ ∈ (0,1)` and `ε₀ > 0` such that for `ε ∈ (0, ε₀]` there are
arbitrarily large `m` with `q₀ P(I > m) ≤ P(E_m(ε))`.

Proof (mirror of `F_regularity_subsequence`): `{KinB X 0 n = −(m+1)}` is the intersection of
`{X(−m,−1)` has no orders`}` and an event `RestB n m` of `X_{−n} … X_{−m−1}` (`KinB_eq_iff`: an
order-free right part does not change the orders of `X(k+1, ·)`), and on it the window
`X(K+1, −1)` of `GB` is `X(−m, −1)`. With `K_regB`, some `m ≥ j` has
`P(GB | K = −(m+1)) ≥ q₀`; translation invariance moves `X(−m,−1)` to `X(1,m)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS
open scoped Classical

def EfO (m : ℕ) (ε : ℝ) (r : Reduced) : Prop := r.orders = [] ∧ ∀ b, ε * √(m : ℝ) ≤ cB r b

/-- The left part of `{KinB X 0 n = −(m+1)}`. -/
def RestB (n m : ℕ) : Set Seq :=
  {X | ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ -(m : ℤ) - 2 → ¬ AppB X (-(m : ℤ)) k}

lemma appB_shift {X : Seq} {m : ℕ} (h0 : (window X (-(m : ℤ)) (-1)).orders = []) {k : ℤ}
    (hk : k ≤ -(m : ℤ) - 2) : AppB X 0 k ↔ AppB X (-(m : ℤ)) k := by
  unfold AppB
  rw [show (0 : ℤ) - 1 = -1 by ring]
  have hw : (window X (k + 1) (-1)).orders = (window X (k + 1) (-(m : ℤ) - 1)).orders := by
    unfold window
    rw [Sheffield.Proved.segment_append X (k + 1) (-(m : ℤ) - 1) (-1) (by omega) (by omega),
      reduce_uv]
    simp only
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
    unfold window at h0
    rw [h0]
    rfl
  rw [hw]

lemma KinB_eq_iff {X : Seq} {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    KinB X 0 n = -(m : ℤ) - 1 ↔ (window X (-(m : ℤ)) (-1)).orders = [] ∧ X ∈ RestB n m := by
  constructor
  · intro hK
    have hne : KinB X 0 n ≠ 0 := by omega
    obtain ⟨-, -, happ, hmin⟩ := KinB_spec hne
    rw [hK] at happ
    obtain ⟨-, hb⟩ := happ
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring] at hb
    refine ⟨hb, fun k hk1 hk2 happ' => ?_⟩
    have := hmin k (by omega) (by omega) ((appB_shift hb hk2).2 happ')
    omega
  · rintro ⟨hb, hrest⟩
    have hP : PreB X (-(m : ℤ) - 1) := by
      obtain ⟨c, hc⟩ := burger_of_noOrd (by omega) hb
      exact ⟨c, by rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]; exact hc⟩
    have happ : AppB X 0 (-(m : ℤ) - 1) :=
      ⟨hP, by rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]; exact hb⟩
    have hne : KinB X 0 n ≠ 0 := KinB_ne_of (by omega) (by omega) happ
    obtain ⟨h1, h2, h3, h4⟩ := KinB_spec hne
    have hle := h4 _ (by omega) (by omega) happ
    by_contra hcon
    have hlt : KinB X 0 n < -(m : ℤ) - 1 := lt_of_le_of_ne hle hcon
    exact hrest (KinB X 0 n) (by omega) (by omega) ((appB_shift hb (by omega)).1 h3)

lemma depOn_RestB (n m : ℕ) :
    DepOn (Finset.Icc (-(n : ℤ)) (-(m : ℤ) - 1)) (RestB n m) := by
  intro X X' h
  have happ : ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ -(m : ℤ) - 2 →
      (AppB X (-(m : ℤ)) k ↔ AppB X' (-(m : ℤ)) k) := by
    intro k hk1 hk2
    have hw : window X (k + 1) (-(m : ℤ) - 1) = window X' (k + 1) (-(m : ℤ) - 1) :=
      window_eq_of_agree fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
    have hx : X (k + 1) = X' (k + 1) := h _ (by simp only [Finset.mem_Icc]; omega)
    unfold AppB PreB
    rw [hw, hx]
  simp only [RestB, Set.mem_ofPred_eq]
  exact forall_congr' fun k => imp_congr_right fun hk1 => imp_congr_right fun hk2 =>
    not_congr (happ k hk1 hk2)

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The analogue of Lemma `prop-F-regularity-subsequence`.** -/
theorem regSubB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ j : ℕ, ∃ m ≥ j,
      q0 * (mu p {X | (window X 1 m).orders = []}).toReal ≤
        (mu p {X | EfO m ε (window X 1 m)}).toReal := by
  obtain ⟨q0, hq0, hq03, ε0, hε0, n0, hKR⟩ := K_regB Shi Shi2 Sup MC B hB hind p hp0 hp
  refine ⟨q0, hq0, by linarith, ε0, hε0, fun ε hε hεε j => ?_⟩
  have hno := XA.infinite_noOrder_of_shimura Shi Shi2 B hB hind p hp0 hp
  have hdecay' : ∀ᶠ n : ℕ in atTop, (mu p (NoNO (j + 2) n)).toReal ≤ q0 / 2 := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_NoNO hno (j + 2))
    rw [ENNReal.toReal_zero] at this
    exact (this.eventually (gt_mem_nhds (by positivity))).mono fun n hn => hn.le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hdecay'.and (eventually_ge_atTop (max n0 (j + 3))))
  obtain ⟨hsmall, hn1⟩ := hn n le_rfl
  have hG := hKR ε hε hεε n ((le_max_left _ _).trans hn1)
  set V := Finset.Icc ((j : ℤ) + 1) (n - 1)
  set A : ℤ → Set Seq := fun m => GB n ε ∩ {X | KinB X 0 n = -m - 1}
  set Kset : ℤ → Set Seq := fun m => {X | KinB X 0 n = -m - 1}
  have hcov : GB n ε ⊆ NoNO (j + 2) n ∪ ⋃ m ∈ V, A m := by
    intro X hX
    by_cases hK : -KinB X 0 n < j + 2
    · left; exact noNO_of_KinB_small hX.1 (by exact_mod_cast hK)
    · right
      obtain ⟨h1, h2, -⟩ := KinB_spec hX.1
      refine Set.mem_biUnion (x := -KinB X 0 n - 1) ?_ ⟨hX, by simp⟩
      simp only [V, Finset.coe_Icc, Set.mem_Icc]; omega
  have hmeasK : ∀ m : ℤ, MeasurableSet (Kset m) := fun m =>
    (depOn_KinB 0 n (fun k => k = -m - 1)).measurableSet
  have hmeasG : MeasurableSet (GB n ε) := by
    have h := measurableSet_byKB n
      (fun k X => ∀ b, ε * √(-(k : ℝ)) ≤ cB (window X (k + 1) (-1)) b)
      fun k => (depOn_window (a := k + 1) (b := -1)
        (fun r => ∀ b, ε * √(-(k : ℝ)) ≤ cB r b)).measurableSet
    exact h
  have hsumA : 3 * q0 / 2 ≤ ∑ m ∈ V, (mu p (A m)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top (mu p) _) (measure_mono (μ := mu p) hcov)
    have h2 : (mu p (NoNO (j + 2) n ∪ ⋃ m ∈ V, A m)).toReal ≤
        (mu p (NoNO (j + 2) n)).toReal + ∑ m ∈ V, (mu p (A m)).toReal := by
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
  have hm1 : 1 ≤ m := by simp only [V, Finset.mem_Icc] at hmV; omega
  have hmn : m + 1 ≤ n := by simp only [V, Finset.mem_Icc] at hmV; omega
  set mN := m.toNat
  have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hmN1 : 1 ≤ mN := by omega
  set Ef' : Set Seq := {X | (window X (-(mN : ℤ)) (-1)).orders = [] ∧
    ∀ b, ε * √((mN : ℝ) + 1) ≤ cB (window X (-(mN : ℤ)) (-1)) b}
  set Jf : Set Seq := {X | (window X (-(mN : ℤ)) (-1)).orders = []}
  have hKeq : ∀ X, KinB X 0 n = -m - 1 ↔ KinB X 0 n = -(mN : ℤ) - 1 := fun X => by rw [hmN]
  have hA : A m = Ef' ∩ RestB n mN := by
    ext X
    simp only [A, GB, Set.mem_inter_iff, Set.mem_ofPred_eq, Ef']
    rw [hKeq, KinB_eq_iff hmN1 (by omega)]
    constructor
    · rintro ⟨⟨-, hcB⟩, hb, hR⟩
      refine ⟨⟨hb, fun b => ?_⟩, hR⟩
      have hK : KinB X 0 n = -(mN : ℤ) - 1 := (KinB_eq_iff hmN1 (by omega)).2 ⟨hb, hR⟩
      have := hcB b
      rw [hK, show -(mN : ℤ) - 1 + 1 = -(mN : ℤ) by ring] at this
      push_cast at this
      rwa [show -(-(mN : ℝ) - 1) = (mN : ℝ) + 1 by ring] at this
    · rintro ⟨⟨hb, hcB⟩, hR⟩
      have hK : KinB X 0 n = -(mN : ℤ) - 1 := (KinB_eq_iff hmN1 (by omega)).2 ⟨hb, hR⟩
      refine ⟨⟨by omega, fun b => ?_⟩, hb, hR⟩
      rw [hK, show -(mN : ℤ) - 1 + 1 = -(mN : ℤ) by ring]
      push_cast
      rw [show -(-(mN : ℝ) - 1) = (mN : ℝ) + 1 by ring]
      exact hcB b
  have hKs : Kset m = Jf ∩ RestB n mN := by
    ext X
    simp only [Kset, Set.mem_inter_iff, Set.mem_ofPred_eq, Jf]
    rw [hKeq]; exact KinB_eq_iff hmN1 (by omega)
  have hdisj : Disjoint (Finset.Icc (-(mN : ℤ)) (-1)) (Finset.Icc (-(n : ℤ)) (-(mN : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  have hpA : mu p (A m) = mu p Ef' * mu p (RestB n mN) := by
    rw [hA]
    exact indep_inter p hdisj (depOn_window (a := -(mN : ℤ)) (b := -1)
      (fun r => r.orders = [] ∧ ∀ b, ε * √((mN : ℝ) + 1) ≤ cB r b)) (depOn_RestB n mN)
  have hpK : mu p (Kset m) = mu p Jf * mu p (RestB n mN) := by
    rw [hKs]
    exact indep_inter p hdisj (depOn_window (a := -(mN : ℤ)) (b := -1) (fun r => r.orders = []))
      (depOn_RestB n mN)
  rw [hpA, ENNReal.toReal_mul] at hApos hmA
  rw [hpK, ENNReal.toReal_mul] at hmA
  have hR : 0 < (mu p (RestB n mN)).toReal := by
    rcases (show 0 ≤ (mu p (RestB n mN)).toReal from ENNReal.toReal_nonneg).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hApos; exact absurd hApos (lt_irrefl _)
  have hmain : q0 * (mu p Jf).toReal ≤ (mu p Ef').toReal := by
    have : q0 * (mu p Jf).toReal * (mu p (RestB n mN)).toReal ≤
        (mu p Ef').toReal * (mu p (RestB n mN)).toReal := by linarith
    exact le_of_mul_le_mul_right this hR
  have hjm : (j : ℤ) + 1 ≤ m := by simp only [V, Finset.mem_Icc] at hmV; omega
  refine ⟨mN, by omega, ?_⟩
  rw [← measure_window_back p (fun r => r.orders = []) mN,
    ← measure_window_back p (fun r => EfO mN ε r) mN]
  refine hmain.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
  refine ⟨hX.1, fun b => le_trans ?_ (hX.2 b)⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hε.le

end AO
end GMS
