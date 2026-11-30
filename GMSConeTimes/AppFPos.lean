import GMSConeTimes.AppICompare
import GMSConeTimes.FPos

/-!
# Appendix A: the analogue of Lemma `prop-F-pos`

**`F_posB`.** There are `b > 0` and `N₀` such that for `N ≥ N₀` and every `n`,
`P(∃ i ∈ [n, Nn] with X(−i,−1)` free of orders`) ≥ b`.

Proof: that of `F_pos`, with the backward no-order events `EvO i = {X(−i,−1)` order-free`}`
(`P(EvO i) = P(I > i)`, renewal identity `renewal_EvO`: an order-free right part does not change
the orders of the left part) and `I_compare` in place of `J_compare`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {p : unitInterval}

def EvO (i : ℕ) : Set Seq := {X | (window X (-(i : ℤ)) (-1)).orders = []}

lemma measurableSet_EvO (i : ℕ) : MeasurableSet (EvO i) :=
  (depOn_window (a := -(i : ℤ)) (b := -1) (fun r => r.orders = [])).measurableSet

lemma prob_EvO (i : ℕ) : (mu p (EvO i)).toReal = (mu p (JnO i)).toReal := by
  simp only [EvO, JnO]
  rw [measure_window_back p (fun r => r.orders = []) i]

lemma renewal_EvO {i j : ℕ} (hij : i < j) :
    mu p (EvO i ∩ EvO j) = mu p (EvO i) * mu p (EvO (j - i)) := by
  have e : EvO i ∩ EvO j = EvO i ∩ {X | (window X (-(j : ℤ)) (-(i : ℤ) - 1)).orders = []} := by
    ext X
    simp only [EvO, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hw : (window X (-(j : ℤ)) (-1)).orders = (window X (-(j : ℤ)) (-(i : ℤ) - 1)).orders ∨
        (window X (-(i : ℤ)) (-1)).orders ≠ [] := by
      by_cases h0 : (window X (-(i : ℤ)) (-1)).orders = []
      · left
        unfold window
        rw [Sheffield.Proved.segment_append X (-(j : ℤ)) (-(i : ℤ) - 1) (-1) (by omega) (by omega),
          reduce_uv]
        simp only
        rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring]
        unfold window at h0
        rw [h0]; rfl
      · right; exact h0
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases hw with hw | hw
      · rwa [hw] at h2
      · exact absurd h1 hw
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases hw with hw | hw
      · rwa [hw]
      · exact absurd h1 hw
  have hdisj : Disjoint (Finset.Icc (-(i : ℤ)) (-1)) (Finset.Icc (-(j : ℤ)) (-(i : ℤ) - 1)) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy
    omega
  have hind := indep_inter p hdisj (depOn_window (a := -(i : ℤ)) (b := -1) (fun r => r.orders = []))
    (depOn_window (a := -(j : ℤ)) (b := -(i : ℤ) - 1) (fun r => r.orders = []))
  rw [e]
  refine hind.trans ?_
  congr 1
  have := measure_window_shift (p := p) (fun r => r.orders = []) (-((j - i : ℕ) : ℤ)) (-1)
    (-(i : ℤ))
  rw [show -((j - i : ℕ) : ℤ) + -(i : ℤ) = -(j : ℤ) by push_cast [Nat.cast_sub hij.le]; ring,
    show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by ring] at this
  exact this

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-F-pos`** (conditional on the imported results). -/
theorem F_posB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ b : ℝ, 0 < b ∧ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ n : ℕ,
      b ≤ (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X (-(i : ℤ)) (-1)).orders = []}).toReal := by
  set e : ℕ → ℝ := fun i => (mu p (JnO i)).toReal
  have he0 : ∀ i, 0 ≤ e i := fun i => ENNReal.toReal_nonneg
  have he1 : ∀ i, e i ≤ 1 := fun i => by
    simp only [e]; rw [← measureReal_def]; exact measureReal_le_one
  have hanti : ∀ i j, i ≤ j → e j ≤ e i := fun i j hij =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (JnO_sub hij))
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  obtain ⟨c, hc, hJC⟩ := I_compare B hB hind p hp Shi Shi2 Sup MU MC hp0
  -- choose `N₀`: `(2/c) N^{μ−1} ≤ 1/2`
  have hpow : Tendsto (fun N : ℕ => (2 / c) * (N : ℝ) ^ (μ - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 - μ) (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub] using this.const_mul (2 / c)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hpow.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N := max N1 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1' := hN1 N (le_max_left _ _)
  -- the comparison at ratio `N`
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hJC N hN2 (c * (N : ℝ) ^ (-μ) / 2) (by positivity))
  have hcmp : ∀ i, e i ≤ (if i < i0 then 1 else 0) + (2 / c) * (N : ℝ) ^ μ * e (N * i) := by
    intro i
    by_cases hi : i < i0
    · simp only [hi, ite_true]
      have : 0 ≤ (2 / c) * (N : ℝ) ^ μ * e (N * i) := by have := he0 (N * i); positivity
      linarith [he1 i]
    · simp only [hi, ite_false, zero_add]
      have h := hi0 i (by omega)
      have e1 : c * (N : ℝ) ^ (-μ) - c * (N : ℝ) ^ (-μ) / 2 = c * (N : ℝ) ^ (-μ) / 2 := by ring
      rw [e1] at h
      have hNp : 0 < (N : ℝ) ^ μ := by positivity
      have e2 : (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2) = 1 := by
        rw [Real.rpow_neg (by positivity)]; field_simp
      calc e i = (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2) * e i := by rw [e2, one_mul]
        _ = (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2 * e i) := by ring
        _ ≤ (2 / c) * (N : ℝ) ^ μ * e (N * i) :=
            mul_le_mul_of_nonneg_left h (by positivity)
  set K := 16 / c * (N : ℝ) ^ μ
  have hK : 0 < K := by positivity
  -- lower bound for `S₁ = E B_n`, which tends to infinity
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp ((1 - μ) / 2)
    (by linarith)
  -- main estimate for large `n`
  have hS1big : ∀ᶠ n : ℕ in atTop, 1 + 4 * (i0 : ℝ) ≤ Sm e n (N * n - n) := by
    have hlim : Tendsto (fun n : ℕ => cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2))
        atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop (1 + 4 * (i0 : ℝ)), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hNn : 1 ≤ N * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    -- `S₁ ≥ (N − 1) n e(Nn) ≥ n e(Nn)`
    have h1 : (n : ℝ) * e (N * n) ≤ Sm e n (N * n - n) := by
      have hlen : n ≤ N * n - n := by
        have : 2 * n ≤ N * n := Nat.mul_le_mul_right n hN2
        omega
      have : ∀ l ∈ Finset.range (N * n - n), e (N * n) ≤ e (n + 1 + l) := fun l hl => by
        have := Finset.mem_range.1 hl; exact hanti _ _ (by omega)
      have h := Finset.sum_le_sum this
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      have : (n : ℝ) * e (N * n) ≤ ((N * n - n : ℕ) : ℝ) * e (N * n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (he0 _)
      exact this.trans h
    have h2 := hX (N * n) hNn
    have h3 : ((N * n : ℕ) : ℝ) ^ (-μ - (1 - μ) / 2) = (N : ℝ) ^ (-μ - (1 - μ) / 2) *
        (n : ℝ) ^ (-μ - (1 - μ) / 2) := by
      push_cast; exact Real.mul_rpow (by positivity) hn0.le
    have h4 : (n : ℝ) * (n : ℝ) ^ (-μ - (1 - μ) / 2) = (n : ℝ) ^ ((1 - μ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; congr 1; ring
    have : cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2) ≤ (n : ℝ) * e (N * n) := by
      calc cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2)
          = (n : ℝ) * (cX * ((N * n : ℕ) : ℝ) ^ (-μ - (1 - μ) / 2)) := by
            rw [h3, ← h4]; push_cast; ring
        _ ≤ (n : ℝ) * e (N * n) := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 (hS1big.and (eventually_ge_atTop 1))
  set b1 := 1 / (1 + K)
  have hb1 : 0 < b1 := by positivity
  have he_pos : 0 < e n2 := by
    have := hX n2 (hn2 n2 le_rfl).2
    have hn2pos : (0 : ℝ) < n2 := by exact_mod_cast (hn2 n2 le_rfl).2
    exact lt_of_lt_of_le (mul_pos hcX (Real.rpow_pos_of_pos hn2pos _)) this
  refine ⟨min b1 (e n2), lt_min hb1 he_pos, N, fun N' hN' n => ?_⟩
  -- monotonicity in `N`
  have hmonoN : (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X (-(i : ℤ)) (-1)).orders = []}).toReal ≤
      (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N' * n ∧ (window X (-(i : ℤ)) (-1)).orders = []}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨i, h1, h2, h3⟩ =>
      ⟨i, h1, h2.trans (Nat.mul_le_mul_right n hN'), h3⟩)
  refine le_trans ?_ hmonoN
  by_cases hsmall : n < n2
  · -- small `n`: the event contains `E_n`
    have h1 : e n2 ≤ e n := hanti _ _ hsmall.le
    have h2 : (mu p (EvO n)).toReal ≤
        (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X (-(i : ℤ)) (-1)).orders = []}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        ⟨n, le_rfl, Nat.le_mul_of_pos_left n (by omega), hX⟩)
    rw [prob_EvO] at h2
    exact (min_le_right _ _).trans (h1.trans h2)
  · push Not at hsmall
    obtain ⟨hS1, hn1⟩ := hn2 n hsmall
    refine (min_le_left _ _).trans ?_
    set I := Finset.Icc (n + 1) (N * n)
    have hNn : n ≤ N * n := Nat.le_mul_of_pos_left n (by omega)
    set S1 := ∑ i ∈ I, (mu p).real (EvO i)
    have hS1e : S1 = Sm e n (N * n - n) := by
      rw [← Icc_sum_eq n (N * n) hNn]
      exact Finset.sum_congr rfl fun i _ => by rw [measureReal_def, prob_EvO]
    set T := Sm e 0 (N * n)
    -- the second moment
    have hpair : ∀ i ∈ I, ∀ j ∈ I, (mu p).real (EvO i ∩ EvO j) ≤
        (if i = j then e i else 0) + (if i < j then e i * e (j - i) else 0) +
          (if j < i then e j * e (i - j) else 0) := by
      intro i _ j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp only [h, ite_true, h.ne, ite_false, not_lt.2 h.le, zero_add, add_zero]
        rw [measureReal_def, renewal_EvO h, ENNReal.toReal_mul, prob_EvO, prob_EvO]
      · simp only [ite_true, lt_irrefl, ite_false, add_zero, Set.inter_self]
        rw [measureReal_def, prob_EvO]
      · simp only [h, ite_true, h.ne', ite_false, not_lt.2 h.le, zero_add]
        rw [Set.inter_comm, measureReal_def, renewal_EvO h, ENNReal.toReal_mul, prob_EvO, prob_EvO]
    have hinner : ∀ i ∈ I, ∑ j ∈ I, (if i < j then e i * e (j - i) else 0) ≤ e i * T := by
      intro i hi
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (he0 i)
      have hinj : Set.InjOn (fun j => j - i) (I.filter (fun j => i < j) : Set ℕ) := by
        intro j1 h1 j2 h2 h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
        simp only at h; omega
      rw [← Finset.sum_image (f := e) hinj]
      have hsub : (I.filter (fun j => i < j)).image (fun j => j - i) ⊆ Finset.Icc 1 (N * n) := by
        intro k hk
        simp only [Finset.mem_image, Finset.mem_filter, I, Finset.mem_Icc] at hk ⊢
        obtain ⟨j, ⟨⟨_, hj2⟩, hij⟩, rfl⟩ := hk
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => he0 k).trans (le_of_eq ?_)
      rw [show Finset.Icc 1 (N * n) = Finset.Icc (0 + 1) (N * n) from rfl, Icc_sum_eq 0 (N * n)
        (Nat.zero_le _), Nat.sub_zero]
    have hS2 : ∑ i ∈ I, ∑ j ∈ I, (mu p).real (EvO i ∩ EvO j) ≤ S1 + 2 * S1 * T := by
      have h1 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)
      simp only [Finset.sum_add_distrib] at h1
      have hA : ∑ i ∈ I, ∑ j ∈ I, (if i = j then e i else 0) = S1 := by
        rw [hS1e, ← Icc_sum_eq n (N * n) hNn]
        exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, if_pos hi]
      have hB' : ∑ i ∈ I, ∑ j ∈ I, (if i < j then e i * e (j - i) else 0) ≤ S1 * T := by
        refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, hS1e, ← Icc_sum_eq n (N * n) hNn]
      have hC' : ∑ i ∈ I, ∑ j ∈ I, (if j < i then e j * e (i - j) else 0) ≤ S1 * T := by
        rw [Finset.sum_comm]; exact hB'
      linarith
    -- the bound on `T`
    have hT : T ≤ 2 * i0 + 8 / c * (N : ℝ) ^ μ * S1 := by
      have hb : T ≤ i0 + (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) := by
        have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N * n)) => hcmp (k + 1)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
        have hcnt : ∑ k ∈ Finset.range (N * n), (if k + 1 < i0 then (1 : ℝ) else 0) ≤ i0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ((Finset.range (N * n)).filter (fun k => k + 1 < i0)) ⊆ Finset.range i0 :=
            fun k hk => by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
          have := Finset.card_le_card this
          rw [Finset.card_range] at this
          exact_mod_cast this
        simp only [T, Sm, zero_add, add_comm 1] at this ⊢
        linarith
      have hc' := Sm_blocks_ge hanti N (N * n)
      have hd : Sm e 0 (N * (N * n)) ≤ T + (N + 1) * S1 := by
        have hsplit : N * (N * n) = n + (N + 1) * (N * n - n) := by
          have h2n : n ≤ N * n := hNn
          zify [h2n, Nat.mul_le_mul_left N h2n]
          ring
        rw [hsplit, Sm_add, zero_add]
        have h1 := Sm_mul_le hanti n (N * n - n) (N + 1)
        have h2 : Sm e 0 n ≤ T := by
          simp only [T]
          rw [show N * n = n + (N * n - n) by omega, Sm_add]
          linarith [Sm_nonneg he0 (0 + n) (N * n - n)]
        rw [← hS1e] at h1
        push_cast at h1
        linarith
      have hN0 : (0 : ℝ) < N := by linarith
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) :=
        Finset.sum_nonneg fun _ _ => he0 _
      have hsumb : ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) ≤ (T + (N + 1) * S1) / N := by
        rw [le_div_iff₀ hN0, mul_comm]; exact hc'.trans hd
      have hNμ : (N : ℝ) ^ μ = N * (N : ℝ) ^ (μ - 1) := by
        rw [Real.rpow_sub hN0, Real.rpow_one]; field_simp
      have hk1 : (2 / c) * (N : ℝ) ^ (μ - 1) ≤ 1 / 2 := hN1'
      have hS10 : 0 ≤ S1 := by rw [hS1e]; exact Sm_nonneg he0 _ _
      have hT0 : 0 ≤ T := Sm_nonneg he0 _ _
      have key : (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) ≤
          (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) := by
        calc (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1))
            ≤ (2 / c) * (N : ℝ) ^ μ * ((T + (N + 1) * S1) / N) :=
              mul_le_mul_of_nonneg_left hsumb (by positivity)
          _ = (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) := by
              rw [hNμ]; field_simp
      have hk2 : (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1) ≤ 4 / c * (N : ℝ) ^ μ * S1 := by
        rw [hNμ]
        have : (N + 1 : ℝ) ≤ 2 * N := by linarith
        have hpos : 0 ≤ (2 / c) * (N : ℝ) ^ (μ - 1) := by positivity
        calc (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1)
            ≤ (2 / c) * (N : ℝ) ^ (μ - 1) * ((2 * N) * S1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hS10) hpos
          _ = 4 / c * (N * (N : ℝ) ^ (μ - 1)) * S1 := by ring
      have hk3 : (2 / c) * (N : ℝ) ^ (μ - 1) * T ≤ T / 2 := by nlinarith
      have hk4 : 0 ≤ 4 / c * (N : ℝ) ^ μ * S1 := by positivity
      have hsplit2 : (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) =
          (2 / c) * (N : ℝ) ^ (μ - 1) * T + (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1) := by ring
      have h88 : 8 / c * (N : ℝ) ^ μ * S1 = 2 * (4 / c * (N : ℝ) ^ μ * S1) := by ring
      linarith
    -- Paley–Zygmund
    have hPZ := second_moment (mu p) I EvO measurableSet_EvO
    have hsubA : (⋃ i ∈ I, EvO i) ⊆ {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X (-(i : ℤ)) (-1)).orders = []} := by
      intro X hX
      simp only [Set.mem_iUnion, I, Finset.mem_Icc] at hX
      obtain ⟨i, ⟨h1, h2⟩, h3⟩ := hX
      exact ⟨i, by omega, h2, h3⟩
    have hPA : (mu p).real (⋃ i ∈ I, EvO i) ≤
        (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X (-(i : ℤ)) (-1)).orders = []}).toReal := by
      rw [measureReal_def]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubA)
    set PA := (mu p).real (⋃ i ∈ I, EvO i)
    have hPA0 : 0 ≤ PA := measureReal_nonneg
    have hS1pos : 0 < S1 := by rw [hS1e]; linarith [(Nat.cast_nonneg i0 : (0 : ℝ) ≤ i0)]
    -- `S₁² ≤ PA (S₁ + 2 S₁ T) ≤ PA S₁ (1 + 4 i₀ + K S₁)` and `1 + 4 i₀ ≤ S₁`
    have h1 : S1 ^ 2 ≤ PA * (S1 + 2 * S1 * T) :=
      hPZ.trans (mul_le_mul_of_nonneg_left hS2 hPA0)
    have h2 : S1 + 2 * S1 * T ≤ S1 * ((1 + 4 * i0) + K * S1) := by
      have : 2 * S1 * T ≤ 2 * S1 * (2 * i0 + 8 / c * (N : ℝ) ^ μ * S1) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have r1 : 2 * S1 * (2 * i0 + 8 / c * (N : ℝ) ^ μ * S1) = 4 * i0 * S1 + K * S1 * S1 := by
        simp only [K]; ring
      have r2 : S1 * ((1 + 4 * i0) + K * S1) = S1 + 4 * i0 * S1 + K * S1 * S1 := by ring
      linarith
    have h3 : S1 * ((1 + 4 * i0) + K * S1) ≤ S1 * (S1 * (1 + K)) := by
      rw [← hS1e] at hS1
      have : (1 + 4 * i0) + K * S1 ≤ S1 * (1 + K) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hS1pos.le
    have h4 : S1 ^ 2 ≤ PA * (S1 ^ 2 * (1 + K)) := by
      have := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hPA0)
      nlinarith
    have h5 : b1 ≤ PA := by
      simp only [b1]
      rw [div_le_iff₀ (by positivity)]
      have hs2 : 0 < S1 ^ 2 := by positivity
      nlinarith
    exact h5.trans hPA

end AO
end GMS
