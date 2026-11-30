import GMSConeTimes.AppFConvB1

/-!
# Appendix A: few unmatched `F`s in all windows of a macroscopic range

`FewGe n K φ`: every window `X(j+1, k)` with `−Kn ≤ j` and `k ≤ Kn` has at most `φ` unmatched
flexible orders. **`fewG`:** there is `ν ∈ [0, 1/2)` such that `P(FewGe n K n^ν) → 1` for every
`K > 0`. Proof: a union bound over the `O(n²)` windows; a window of length `m ≤ n^ν` has at most
`m` letters, and for longer windows Proposition `prop-few-F` (`few_F_of_shimura`, with an exponent
`ν' ∈ (μ', ν)` and polynomial decay of order `⌈3/ν⌉ + 1`) bounds each probability by `C n^{−3}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-- All windows `X(j+1,k)` with `−Kn ≤ j`, `k ≤ Kn` have at most `φ` flexible orders. -/
def FewGe (n : ℕ) (K φ : ℝ) : Set Seq :=
  {X | ∀ j k : ℤ, -(K * n) ≤ (j : ℝ) → (k : ℝ) ≤ K * n → (cF (window X (j + 1) k) : ℝ) ≤ φ}

lemma measurableSet_FewGe (n : ℕ) (K φ : ℝ) : MeasurableSet (FewGe n K φ) := by
  have : FewGe n K φ = ⋂ j : ℤ, ⋂ k : ℤ, {X : Seq | -(K * n) ≤ (j : ℝ) → (k : ℝ) ≤ K * n →
      (cF (window X (j + 1) k) : ℝ) ≤ φ} := by
    ext X; simp [FewGe]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    (depOn_window (a := j + 1) (b := k) (fun r => -(K * n) ≤ (j : ℝ) → (k : ℝ) ≤ K * n →
      (cF r : ℝ) ≤ φ)).measurableSet

lemma cF_window_le_len (X : Seq) (j : ℤ) (m : ℕ) :
    cF (window X (j + 1) (j + m)) ≤ m := by
  have h1 : cF (window X (j + 1) (j + m)) ≤ (window X (j + 1) (j + m)).length := by
    have := cB_add_cO_add_cF_le (window X (j + 1) (j + m)) .H; omega
  have h2 : (window X (j + 1) (j + m)).length ≤ (Sheffield.segment X (j + 1) (j + m)).length :=
    Sheffield.Proved.Frac.reduce_length_le _
  have h3 : (Sheffield.segment X (j + 1) (j + m)).length = m := by
    simp [Sheffield.segment]
  omega

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 1000000 in
theorem fewG (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 / 2 ∧ ∀ K : ℝ, 0 < K →
      Tendsto (fun n : ℕ => (mu p (FewGe n K ((n : ℝ) ^ ν))ᶜ).toReal) atTop (𝓝 0) := by
  have hμ' := coneMu'_lt_half hp0 hp
  have hμ0 : 0 ≤ coneMu' (p : ℝ) := coneMu'_nonneg
  set ν' := (coneMu' p + 1 / 2) / 2
  set ν := (ν' + 1 / 2) / 2
  have hν'μ : coneMu' p < ν' := by simp only [ν']; linarith
  have hν'ν : ν' < ν := by simp only [ν, ν']; linarith
  have hν0 : 0 < ν := by simp only [ν, ν']; linarith
  have hν' : 0 < ν' := by simp only [ν']; linarith
  have hν : ν < 1 / 2 := by simp only [ν, ν']; linarith
  refine ⟨ν, hν0, hν, fun K hK => ?_⟩
  set kk : ℕ := ⌈3 / ν⌉₊ + 1
  have hkk : 3 ≤ ν * kk := by
    have := Nat.le_ceil (3 / ν)
    have h1 : 3 / ν ≤ (kk : ℝ) := by simp only [kk]; push_cast; linarith
    rwa [div_le_iff₀ hν0, mul_comm] at h1
  obtain ⟨C, hC⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν' hν'μ kk
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  -- asymptotic facts
  have ev1 : ∀ᶠ n : ℕ in atTop, (3 * K * n + 3 : ℝ) ^ ν' ≤ (n : ℝ) ^ ν := by
    have h := (tendsto_rpow_atTop (show 0 < ν - ν' by linarith)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (ν - ν')) / (6 * K + 3) ^ ν') atTop atTop :=
      h.atTop_div_const (by positivity)
    filter_upwards [h2.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h3 : (3 * K * n + 3 : ℝ) ≤ (6 * K + 3) * n := by nlinarith
    have h4 : (3 * K * n + 3 : ℝ) ^ ν' ≤ ((6 * K + 3) * n) ^ ν' :=
      Real.rpow_le_rpow (by positivity) h3 hν'.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at h4
    rw [le_div_iff₀ (by positivity)] at hn
    have h5 : (n : ℝ) ^ ν = (n : ℝ) ^ (ν - ν') * (n : ℝ) ^ ν' := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    rw [h5]
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ n by positivity) ν']
  have ev2 : Tendsto (fun n : ℕ => C' * (3 * K * n + 3) ^ 2 * (n : ℝ) ^ (-(3 : ℝ))) atTop (𝓝 0) := by
    have e : ∀ᶠ n : ℕ in atTop, C' * (3 * K * n + 3) ^ 2 * (n : ℝ) ^ (-(3 : ℝ)) =
        C' * ((3 * K + 3 / n) ^ 2 * (n : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.rpow_neg hn0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    refine Tendsto.congr' (EventuallyEq.symm e) ?_
    have t1 : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t2 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := ((t1.const_add (3 * K)).pow 2).mul t2
    simpa using this.const_mul C'
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_ ev2
  filter_upwards [ev1, eventually_ge_atTop 1] with n hn1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℤ := ⌈K * n⌉
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  have hNr : (N : ℝ) < K * n + 1 := Int.ceil_lt_add_one _
  set S := Finset.Icc (-N) N
  -- the bad event is a finite union
  have hsub : (FewGe n K ((n : ℝ) ^ ν))ᶜ ⊆ ⋃ j ∈ S, ⋃ k ∈ S,
      {X : Seq | (n : ℝ) ^ ν < (cF (window X (j + 1) k) : ℝ)} := by
    intro X hX
    simp only [FewGe, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨j, k, hj, hk, hlt⟩ := hX
    have hjk : j < k := by
      by_contra hc
      push Not at hc
      have hw : window X (j + 1) k = Reduced.empty := PS.window_empty X (by omega)
      rw [hw] at hlt
      simp only [cF, Reduced.empty, List.count_nil, Nat.cast_zero] at hlt
      linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ n by positivity) ν]
    have hjN : -N ≤ j := by
      have : -(K * n) ≤ (j : ℝ) := hj
      have h2 := Int.le_ceil (K * n)
      have : (-(N : ℝ)) ≤ j := by linarith
      exact_mod_cast this
    have hkN : k ≤ N := by
      have : (k : ℝ) ≤ N := hk.trans (Int.le_ceil _)
      exact_mod_cast this
    simp only [Set.mem_iUnion, S, Finset.mem_Icc]
    exact ⟨j, ⟨hjN, by omega⟩, k, ⟨by omega, hkN⟩, hlt⟩
  -- each term
  have hterm : ∀ j ∈ S, ∀ k ∈ S,
      (mu p {X : Seq | (n : ℝ) ^ ν < (cF (window X (j + 1) k) : ℝ)}).toReal ≤
        C' * (n : ℝ) ^ (-(3 : ℝ)) := by
    intro j hj k hk
    simp only [S, Finset.mem_Icc] at hj hk
    by_cases hjk : j < k
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = j + m := ⟨(k - j).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmN : (m : ℝ) ≤ 3 * K * n + 3 := by
        have : (m : ℤ) ≤ 2 * N := by omega
        have : (m : ℝ) ≤ 2 * N := by exact_mod_cast this
        linarith
      have e := measure_window_shift (p := p) (fun r => (n : ℝ) ^ ν < (cF r : ℝ)) 1 m j
      rw [show (1 : ℤ) + j = j + 1 by ring, show (m : ℤ) + j = k by omega] at e
      rw [e]
      by_cases hmν : (m : ℝ) ≤ (n : ℝ) ^ ν
      · have : {X : Seq | (n : ℝ) ^ ν < (cF (window X 1 (m : ℤ)) : ℝ)} = ∅ := by
          ext X
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have := cF_window_le_len X 0 m
          simp only [zero_add] at this
          have : (cF (window X 1 (m : ℤ)) : ℝ) ≤ m := by exact_mod_cast this
          linarith
        rw [this, measure_empty, ENNReal.toReal_zero]; positivity
      · push Not at hmν
        have hsub2 : {X : Seq | (n : ℝ) ^ ν < (cF (window X 1 (m : ℤ)) : ℝ)} ⊆
            {X | ∃ i ≥ m, (i : ℝ) ^ ν' ≤ (window X 1 i).orders.count .flex} := by
          intro X hX
          refine ⟨m, le_rfl, ?_⟩
          have h1 : (m : ℝ) ^ ν' ≤ (n : ℝ) ^ ν :=
            (Real.rpow_le_rpow (by positivity) hmN hν'.le).trans hn1
          exact h1.trans (le_of_lt hX)
        have h2 := (measure_mono hsub2).trans (hC m hm1)
        have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
        rw [ENNReal.toReal_ofReal'] at h3
        refine h3.trans (max_le ?_ (by positivity))
        have h4 : (m : ℝ) ^ (-(kk : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
          have h5 : (m : ℝ) ^ (-(kk : ℝ)) ≤ ((n : ℝ) ^ ν) ^ (-(kk : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hmν.le (by
              have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
              linarith)
          rw [← Real.rpow_mul (by positivity)] at h5
          refine h5.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
          nlinarith
        calc C * (m : ℝ) ^ (-(kk : ℝ)) ≤ |C| * (m : ℝ) ^ (-(kk : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ C' * (n : ℝ) ^ (-(3 : ℝ)) :=
              mul_le_mul (by simp only [C']; linarith) h4 (by positivity) hC'.le
    · have : {X : Seq | (n : ℝ) ^ ν < (cF (window X (j + 1) k) : ℝ)} = ∅ := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [PS.window_empty X (by omega)]
        simp only [cF, Reduced.empty, List.count_nil, Nat.cast_zero]
        positivity
      rw [this, measure_empty, ENNReal.toReal_zero]; positivity
  have hcard : ((S.card : ℕ) : ℝ) ≤ 3 * K * n + 3 := by
    have : S.card = (2 * N + 1).toNat := by simp only [S, Int.card_Icc]; congr 1; ring
    rw [this]
    have : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * N + 1 := by
      rw [show (((2 * N + 1).toNat : ℕ) : ℝ) = (((2 * N + 1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have hKn : 0 ≤ K * n := by positivity
    rw [this]; linarith
  calc (mu p (FewGe n K ((n : ℝ) ^ ν))ᶜ).toReal
      ≤ (mu p (⋃ j ∈ S, ⋃ k ∈ S, {X : Seq | (n : ℝ) ^ ν < (cF (window X (j + 1) k) : ℝ)})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (mu p {X : Seq | (n : ℝ) ^ ν < (cF (window X (j + 1) k) : ℝ)}).toReal := by
        rw [← measureReal_def]
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, C' * (n : ℝ) ^ (-(3 : ℝ)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hterm j hj k hk
    _ = (S.card : ℝ) * ((S.card : ℝ) * (C' * (n : ℝ) ^ (-(3 : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C' * (3 * K * n + 3) ^ 2 * (n : ℝ) ^ (-(3 : ℝ)) := by
        have h0 : 0 ≤ C' * (n : ℝ) ^ (-(3 : ℝ)) := by positivity
        have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        have := mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard h0) (by positivity) (by positivity)
        nlinarith

end AO
end GMS
