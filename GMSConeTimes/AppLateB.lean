import GMSConeTimes.AppRVMain
import GMSConeTimes.LateF

/-!
# Appendix A: macroscopic order-free windows before time `0` (the analogue of `prop-late-F`)

For `δ > 0`, `EsetB n δ` is the event that some `i ∈ [⌊δn⌋, n]` has `X(−(i−1), −1)` order-free
and `X_{−i}` a burger (so that `−i−1` is a pre-burger time whose excursion contains `[−i, −1]`).
**`late_B`:** for every `η > 0` there is `δ₀ > 0` such that for `δ ∈ (0, δ₀]`,
`P(EsetB n δ) ≥ 1 − η` for all large `n`.

Proof as for `late_F`, reading backward: `k ≥ 0` is a `B`-index (`Bt k`) if `X(−k,−1)` is
order-free and `X_{−k−1}` is a burger; after a `B`-index `k` the window `X(−k−1,−1)` is
order-free, so later `B`-indices are those of the shifted word `τ_{−(k+1)} X`
(`Bt_shift_iff`, from `reduce_uv`: an order-free suffix does not change the orders). With
`u_k = P(Bt k) = κ P(I > k)` (`κ = P(X_1` is a burger`)`), the renewal inequalities and
Proposition `prop-I-reg-var` (`μ < 1`) give the claim through the generic lemmas on
`Wsum` of `LateF`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-! ### `B`-indices -/

/-- `k` is a `B`-index: `X(−k,−1)` has no orders and `X_{−k−1}` is a burger. -/
def Bt (k : ℕ) : Set Seq :=
  {X | (window X (-(k : ℤ)) (-1)).orders = [] ∧ (X (-(k : ℤ) - 1)).isBurger = true}

/-- No `B`-index `k ≤ N`. -/
def BadNB (N : ℕ) : Set Seq :=
  {X | ∀ k ≤ N, (window X (-(k : ℤ)) (-1)).orders = [] → (X (-(k : ℤ) - 1)).isBurger = false}

lemma mem_BadNB_iff {X : Seq} {N : ℕ} : X ∈ BadNB N ↔ ∀ k ≤ N, X ∉ Bt k := by
  simp only [BadNB, Bt, Set.mem_ofPred_eq, not_and, Bool.not_eq_true]

lemma BadNB_anti : Antitone BadNB := fun N N' hN X hX k hk => hX k (hk.trans hN)

lemma depOn_Bt (k : ℕ) : DepOn (Finset.Icc (-(k : ℤ) - 1) (-1)) (Bt k) := by
  intro X X' h
  simp only [Bt, Set.mem_ofPred_eq]
  rw [window_congr (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)),
    h (-(k : ℤ) - 1) (by simp only [Finset.mem_Icc]; omega)]

lemma depOn_BadNB (N : ℕ) : DepOn (Finset.Icc (-(N : ℤ) - 1) (-1)) (BadNB N) := by
  intro X X' h
  simp only [BadNB, Set.mem_ofPred_eq]
  refine forall₂_congr fun k hk => ?_
  rw [window_congr (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)),
    h (-(k : ℤ) - 1) (by simp only [Finset.mem_Icc]; omega)]

lemma measurableSet_BadNB (N : ℕ) : MeasurableSet (BadNB N) := (depOn_BadNB N).measurableSet

/-- An order-free suffix does not change the orders. -/
lemma orders_append_noOrd (u v : List Sym) (hv : (reduce v).orders = []) :
    (reduce (u ++ v)).orders = (reduce u).orders := by
  rw [reduce_uv, hv]; rfl

lemma window_split_back (X : Seq) {a c : ℤ} (hac : a ≤ c) (hc : c ≤ -1) :
    window X a (-1) = reduce (Sheffield.segment X a (c - 1) ++ Sheffield.segment X c (-1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X a (c - 1) (-1) (by omega) (by omega)]
  ring_nf

lemma reduce_burger_orders (b : Burger) : (reduce [Sym.burger b]).orders = [] := rfl

lemma window_Bt {X : Seq} {k : ℕ} (hX : X ∈ Bt k) :
    (window X (-((k : ℤ) + 1)) (-1)).orders = [] := by
  have hseg : Sheffield.segment X (-((k : ℤ) + 1)) (-1) =
      Sheffield.segment X (-((k : ℤ) + 1)) (-((k : ℤ) + 1)) ++
        Sheffield.segment X (-(k : ℤ)) (-1) := by
    rw [Sheffield.Proved.segment_append X (-((k : ℤ) + 1)) (-((k : ℤ) + 1)) (-1) (by omega)
      (by omega)]
    ring_nf
  have e1 : Sheffield.segment X (-((k : ℤ) + 1)) (-((k : ℤ) + 1)) = [X (-(k : ℤ) - 1)] := by
    rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring]
    simp [Sheffield.segment]
  unfold window
  rw [hseg, e1]
  have hv : (reduce (Sheffield.segment X (-(k : ℤ)) (-1))).orders = [] := hX.1
  rw [orders_append_noOrd _ _ hv]
  have hb := hX.2
  rcases h : X (-(k : ℤ) - 1) with b | b | _
  · exact reduce_burger_orders b
  · exact absurd hb (by simp [h, Sym.isBurger])
  · exact absurd hb (by simp [h, Sym.isBurger])

lemma Bt_window_shift {X : Seq} {k : ℕ} (hX : X ∈ Bt k) (j : ℕ) :
    (window X (-((k + 1 + j : ℕ) : ℤ)) (-1)).orders =
      (window (tr (-((k + 1 : ℕ) : ℤ)) X) (-(j : ℤ)) (-1)).orders := by
  rw [window_split_back X (show -((k + 1 + j : ℕ) : ℤ) ≤ -((k : ℤ) + 1) by push_cast; omega)
    (by omega), orders_append_noOrd _ _ (window_Bt hX), window_tr]
  unfold window
  congr 2 <;> push_cast <;> ring

lemma Bt_shift_iff {X : Seq} {k : ℕ} (hX : X ∈ Bt k) (j : ℕ) :
    X ∈ Bt (k + 1 + j) ↔ tr (-((k + 1 : ℕ) : ℤ)) X ∈ Bt j := by
  simp only [Bt, Set.mem_ofPred_eq]
  rw [Bt_window_shift hX j]
  have e : tr (-((k + 1 : ℕ) : ℤ)) X (-(j : ℤ) - 1) = X (-((k + 1 + j : ℕ) : ℤ) - 1) := by
    simp only [tr]; congr 1; push_cast; ring
  rw [e]

lemma depOn_shb_BadNB (k M : ℕ) :
    DepOn (Finset.Icc (-(k : ℤ) - M - 2) (-(k : ℤ) - 2))
      ((tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB M) := by
  intro X X' h
  exact depOn_BadNB M _ _ fun i hi => h _ (by
    simp only [Finset.mem_Icc] at hi ⊢; push_cast; omega)

variable (p : unitInterval)

lemma measure_Bt_inter (k M : ℕ) :
    mu p (Bt k ∩ (tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB M) = mu p (Bt k) * mu p (BadNB M) := by
  rw [indep_inter p ?_ (depOn_Bt k) (depOn_shb_BadNB k M)]
  · congr 1
    exact measure_tr_eq p _ (measurableSet_BadNB M)
  · refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy; omega

lemma measurableSet_isBurger (i : ℤ) : MeasurableSet {X : Seq | (X i).isBurger = true} := by
  have : {X : Seq | (X i).isBurger = true} = (fun X : Seq => X i) ⁻¹' {s | s.isBurger = true} := rfl
  rw [this]
  exact measurable_pi_apply i MeasurableSet.of_discrete

/-- `P(Bt k) = κ P(I > k)` with `κ = P(X_1` is a burger`)`. -/
lemma measure_Bt (k : ℕ) :
    (mu p (Bt k)).toReal = (mu p {X : Seq | (X 1).isBurger = true}).toReal *
      (mu p (JnO k)).toReal := by
  have hA : DepOn (Finset.Icc (-(k : ℤ)) (-1)) {X : Seq | (window X (-(k : ℤ)) (-1)).orders = []} :=
    depOn_window (fun r => r.orders = [])
  have hB : DepOn {-(k : ℤ) - 1} {X : Seq | (X (-(k : ℤ) - 1)).isBurger = true} := fun X X' h => by
    simp only [Set.mem_ofPred_eq]; rw [h _ (Finset.mem_singleton_self _)]
  have hi := indep_inter p (Finset.disjoint_left.2 fun x hx hy => by
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega) hA hB
  have e1 : Bt k = {X : Seq | (window X (-(k : ℤ)) (-1)).orders = []} ∩
      {X | (X (-(k : ℤ) - 1)).isBurger = true} := rfl
  have e2 : mu p {X : Seq | (X (-(k : ℤ) - 1)).isBurger = true} =
      mu p {X : Seq | (X 1).isBurger = true} := by
    have := measure_tr_eq p (-(k : ℤ) - 2) (measurableSet_isBurger 1)
    rw [← this]
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, tr]
    rw [show (1 : ℤ) + (-(k : ℤ) - 2) = -(k : ℤ) - 1 by ring]
  have e3 : mu p {X : Seq | (window X (-(k : ℤ)) (-1)).orders = []} = mu p (JnO k) :=
    measure_window_back p (fun r => r.orders = []) k
  rw [e1, hi, e2, e3, ENNReal.toReal_mul, mul_comm]

lemma kappaB_pos : 0 < (mu p {X : Seq | (X 1).isBurger = true}).toReal := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℤ => symLaw p) 1
  have hsub : {X : Seq | X 1 = .burger .H} ⊆ {X : Seq | (X 1).isBurger = true} := by
    intro X hX; simp only [Set.mem_ofPred_eq] at hX ⊢; rw [hX]; rfl
  have hpos : 0 < mu p {X : Seq | X 1 = .burger .H} := by
    have e : {X : Seq | X 1 = .burger .H} = (fun X : Seq => X 1) ⁻¹' {Sym.burger .H} := rfl
    rw [e, ← Measure.map_apply (measurable_pi_apply 1) MeasurableSet.of_discrete]
    unfold mu
    rw [hmap]
    simp [symLaw]
  exact ENNReal.toReal_pos (ne_of_gt (hpos.trans_le (measure_mono hsub))) (measure_ne_top _ _)

/-! ### The two renewal inequalities -/

/-- No `B`-index in `[b, n−1]`. -/
def GnoB (n b : ℕ) : Set Seq := {X | ∀ k, b ≤ k → k + 1 ≤ n → X ∉ Bt k}

lemma GnoB_subset {n b : ℕ} (hb : b + 1 ≤ n) :
    GnoB n b ⊆ BadNB (n - 1) ∪ ⋃ k ∈ Finset.range b,
      (Bt k ∩ (tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB (n - k - 2)) := by
  classical
  intro X hX
  by_cases hB : X ∈ BadNB (n - 1)
  · exact Or.inl hB
  right
  rw [mem_BadNB_iff] at hB
  push Not at hB
  obtain ⟨k0, hk0, hXk0⟩ := hB
  set K := Nat.findGreatest (fun k => X ∈ Bt k) (n - 1)
  have hK : X ∈ Bt K := Nat.findGreatest_spec (P := fun k => X ∈ Bt k) hk0 hXk0
  have hKle : K ≤ n - 1 := Nat.findGreatest_le _
  have hKb : K < b := by
    by_contra h
    exact hX K (by omega) (by omega) hK
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨K, hKb, hK, ?_⟩
  show tr (-((K + 1 : ℕ) : ℤ)) X ∈ BadNB (n - K - 2)
  rw [mem_BadNB_iff]
  intro j hj hj'
  rw [← Bt_shift_iff hK] at hj'
  exact Nat.findGreatest_is_greatest (P := fun k => X ∈ Bt k) (n := n - 1) (by omega) (by omega) hj'

lemma measure_GnoB_le {n b : ℕ} (hb : b + 1 ≤ n) :
    (mu p (GnoB n b)).toReal ≤ (mu p (BadNB (n - 1))).toReal +
      ∑ k ∈ Finset.range b, (mu p (Bt k)).toReal * (mu p (BadNB (n - k - 2))).toReal := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (GnoB_subset hb))).trans ?_
  have h1 := measureReal_union_le (μ := mu p) (BadNB (n - 1))
    (⋃ k ∈ Finset.range b, (Bt k ∩ (tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB (n - k - 2)))
  have h2 := measureReal_biUnion_finset_le (μ := mu p) (Finset.range b)
    (fun k => Bt k ∩ (tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB (n - k - 2))
  simp only [measureReal_def] at h1 h2
  refine h1.trans (add_le_add_right (h2.trans_eq (Finset.sum_congr rfl fun k _ => ?_)) _)
  rw [measure_Bt_inter, ENNReal.toReal_mul]

lemma renewal_le_oneB (M : ℕ) :
    (mu p (BadNB M)).toReal * ∑ k ∈ Finset.range (M + 1), (mu p (Bt k)).toReal ≤ 1 := by
  set A : ℕ → Set Seq := fun k => Bt k ∩ (tr (-((k + 1 : ℕ) : ℤ))) ⁻¹' BadNB (M - k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1))) A := by
    intro k hk k' hk' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have hB := (mem_BadNB_iff.1 hX.2) (k' - k - 1) (by omega)
      rw [← Bt_shift_iff hX.1, show k + 1 + (k' - k - 1) = k' by omega] at hB
      exact hB hX'.1
    · have hB := (mem_BadNB_iff.1 hX'.2) (k - k' - 1) (by omega)
      rw [← Bt_shift_iff hX'.1, show k' + 1 + (k - k' - 1) = k by omega] at hB
      exact hB hX.1
  have hmeas : ∀ k ∈ Finset.range (M + 1), MeasurableSet (A k) := fun k _ =>
    (depOn_Bt k).measurableSet.inter (depOn_shb_BadNB k _).measurableSet
  have hU := measureReal_biUnion_finset (μ := mu p) hdisj hmeas
  have h1 : (mu p).real (⋃ k ∈ Finset.range (M + 1), A k) ≤ 1 := measureReal_le_one
  rw [hU] at h1
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h1
  simp only [A, measureReal_def]
  rw [measure_Bt_inter, ENNReal.toReal_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (BadNB_anti (Nat.sub_le M k)))

/-! ### `late_B` -/

/-- Some `i ∈ [⌊δn⌋, n]` has `X(−(i−1), −1)` order-free and `X_{−i}` a burger. -/
def EsetB (n : ℕ) (δ : ℝ) : Set Seq :=
  {X | ∃ i : ℕ, ⌊δ * n⌋₊ ≤ i ∧ i ≤ n ∧ 1 ≤ i ∧
    (window X (-((i : ℤ) - 1)) (-1)).orders = [] ∧ (X (-(i : ℤ))).isBurger = true}

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
variable {p}

set_option maxHeartbeats 1000000 in
/-- **The analogue of Proposition `prop-late-F`** (conditional on the imported results). -/
theorem late_B (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∀ η : ℝ, 0 < η → ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∀ᶠ n : ℕ in atTop, 1 - η ≤ (mu p (EsetB n δ)).toReal := by
  intro η hη
  set μ := coneMu p
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  have hμ0 : 0 ≤ μ := coneMu_nonneg
  set w : ℕ → ℝ := fun k => (mu p (JnO k)).toReal
  have hw : Antitone w := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (JnO_sub hab))
  have hpos1 : ∀ k, 1 ≤ k → 0 < w k := fun k hk => hposO Shi Shi2 B hB hind p hp0 hp k hk
  have hpos : ∀ k, 0 < w k := fun k => by
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · rw [h0]; exact (hpos1 1 le_rfl).trans_le (hw (Nat.zero_le 1))
    · exact hpos1 k hk
  set cs : ℝ := 2 ^ (2 / (1 + μ))
  have hcs2 : 2 < cs := by
    have : 1 < 2 / (1 + μ) := by rw [lt_div_iff₀ (by linarith)]; linarith
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
      _ < 2 ^ (2 / (1 + μ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this
  have hcsμ : cs ^ μ < 2 := by
    simp only [cs]
    rw [← Real.rpow_mul (by norm_num)]
    have : 2 / (1 + μ) * μ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
    calc (2 : ℝ) ^ (2 / (1 + μ) * μ) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this
      _ = 2 := by simp
  have hcs0 : 0 < cs ^ μ := by positivity
  set ρ := (cs ^ μ + 2) / 2
  have hρ2 : ρ < 2 := by simp only [ρ]; linarith
  have hρc : ρ⁻¹ < cs ^ (-μ) := by
    rw [Real.rpow_neg (by linarith), inv_lt_inv₀ (by simp only [ρ]; positivity) hcs0]
    simp only [ρ]; linarith
  have hRV := I_reg_var Shi Shi2 Sup MU MC ML B hB hind p hp0 hp cs (by linarith)
  have hRVn := (hRV.comp tendsto_natCast_atTop_atTop).eventually (lt_mem_nhds hρc)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 hRVn
  set M0 := max M1 (max 1 ⌈1 / (cs - 2)⌉₊)
  have hM0 : 1 ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have hρw : ∀ m, M0 ≤ m → w m ≤ ρ * w (2 * m + 1) := by
    intro m hm
    have hm1 : M1 ≤ m := (le_max_left _ _).trans hm
    have h1 := hM1 m hm1
    simp only [Function.comp_apply, Nat.floor_natCast] at h1
    have hm0 : (0 : ℝ) < m := by have : 1 ≤ m := hM0.trans hm
                                 exact_mod_cast this
    have h2 : 2 * m + 1 ≤ ⌊cs * m⌋₊ := by
      have hm' : (1 / (cs - 2)) ≤ m := (Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
      have : ((2 * m + 1 : ℕ) : ℝ) ≤ cs * m := by
        push_cast
        rw [div_le_iff₀ (by linarith)] at hm'
        nlinarith
      exact Nat.le_floor this
    have h3 : w ⌊cs * m⌋₊ ≤ w (2 * m + 1) := hw h2
    have hρ0 : 0 < ρ := by simp only [ρ]; positivity
    rw [lt_div_iff₀ (hpos m)] at h1
    have := mul_le_mul_of_nonneg_left (h1.le.trans h3) hρ0.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul] at this
    exact this
  have hκ := kappaB_pos p
  set κ := (mu p {X : Seq | (X 1).isBurger = true}).toReal
  obtain ⟨δ0, hδ0, hratio⟩ := Wsum_ratio hw hpos hρ2 hM0 hρw (ε := η / 2) (by positivity)
  have hWt := Wsum_tendsto hw hpos hρ2 hM0 hρw
  refine ⟨min δ0 (1 / 4), lt_min hδ0 (by norm_num), fun δ hδ hδδ => ?_⟩
  have hδ4 : δ ≤ 1 / 4 := hδδ.trans (min_le_right _ _)
  have hu : ∀ k, (mu p (Bt k)).toReal = κ * w k := fun k => measure_Bt p k
  have hUsum : ∀ m, ∑ k ∈ Finset.range (m + 1), (mu p (Bt k)).toReal = κ * Wsum w m := fun m => by
    simp only [hu, Wsum, Finset.mul_sum]
  have hv : ∀ M, (mu p (BadNB M)).toReal ≤ 1 / (κ * Wsum w M) := fun M => by
    have h := renewal_le_oneB p M
    rw [hUsum] at h
    have hW : 0 < κ * Wsum w M := mul_pos hκ (Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩)
    rw [le_div_iff₀ hW]; linarith
  have hbig := hWt.eventually_ge_atTop (2 / (η * κ))
  filter_upwards [hratio δ hδ (hδδ.trans (min_le_left _ _)),
    (tendsto_sub_atTop_nat 1).eventually hbig, eventually_ge_atTop 8] with n hn hW1 hn8
  set b := ⌊δ * n⌋₊
  have hn0 : (0 : ℝ) < n := by have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                               linarith
  have hb4 : (b : ℝ) ≤ n / 4 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hbn : b + 1 ≤ n := by
    have : (b : ℝ) + 1 ≤ n := by have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                                 linarith
    exact_mod_cast this
  have hcomp : (EsetB n δ)ᶜ ⊆ GnoB n b := by
    intro X hX k hbk hkn hXk
    refine hX ⟨k + 1, by omega, hkn, by omega, ?_, ?_⟩
    · have := hXk.1
      convert this using 3; push_cast; ring
    · have := hXk.2
      convert this using 3; push_cast; ring
  have hEm : MeasurableSet (EsetB n δ) := by
    have hdep : DepOn (Finset.Icc (-(n : ℤ)) (-1)) (EsetB n δ) := fun X X' h => by
      simp only [EsetB, Set.mem_ofPred_eq]
      refine exists_congr fun i => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => (h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)).symm)]
        · rwa [← h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega))]
        · rwa [h (-(i : ℤ)) (by simp only [Finset.mem_Icc]; omega)]
    exact hdep.measurableSet
  have hG := measure_GnoB_le p hbn
  have hsum : ∑ k ∈ Finset.range b, (mu p (Bt k)).toReal * (mu p (BadNB (n - k - 2))).toReal ≤
      κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) := by
    have hv2 : ∀ k ∈ Finset.range b, (mu p (BadNB (n - k - 2))).toReal ≤
        1 / (κ * Wsum w (n / 2)) := fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (BadNB_anti ?_))).trans (hv _)
      have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      have : (b : ℝ) + 2 + n / 2 ≤ n := by linarith
      have h2 : b + 2 + n / 2 ≤ n := by
        have h3 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
        have : ((b + 2 + n / 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
        exact_mod_cast this
      omega
    calc ∑ k ∈ Finset.range b, (mu p (Bt k)).toReal * (mu p (BadNB (n - k - 2))).toReal
        ≤ ∑ k ∈ Finset.range b, (mu p (Bt k)).toReal * (1 / (κ * Wsum w (n / 2))) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hv2 k hk) ENNReal.toReal_nonneg
      _ ≤ ∑ k ∈ Finset.range (b + 1), (mu p (Bt k)).toReal * (1 / (κ * Wsum w (n / 2))) := by
          rw [Finset.sum_range_succ]
          have : 0 ≤ (mu p (Bt b)).toReal * (1 / (κ * Wsum w (n / 2))) := by
            have : 0 < Wsum w (n / 2) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
            positivity
          linarith
      _ = κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) := by rw [← Finset.sum_mul, hUsum]
  have hWn2 : 0 < Wsum w (n / 2) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
  have hterm2 : κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) ≤ η / 2 := by
    rw [mul_one_div, mul_div_mul_left _ _ hκ.ne', div_le_iff₀ hWn2]
    linarith
  have hterm1 : (mu p (BadNB (n - 1))).toReal ≤ η / 2 := by
    refine (hv (n - 1)).trans ?_
    try simp only [Function.comp_apply] at hW1
    have hW : 0 < Wsum w (n - 1) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
    rw [div_le_iff₀ (mul_pos hκ hW)]
    rw [div_le_iff₀ (mul_pos hη hκ)] at hW1
    nlinarith
  have hc : (mu p (EsetB n δ)ᶜ).toReal ≤ η := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcomp)).trans ?_
    linarith
  rw [measure_compl hEm (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
  linarith

end AO
end GMS
