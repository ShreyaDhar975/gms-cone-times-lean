import GMSConeTimes.RenewalFew
import GMSConeTimes.FewFOpt

/-!
# Lemma `prop-renewal-moment` (both hypotheses of Lemma `prop-few-renewal`)

Setting of `Renewal.lean` / `RenewalFew.lean`: `(Y_j)` i.i.d., `Y_j ≥ 1`, `S_m = Y_0 + ⋯ + Y_{m-1}`,
`E_i = {∃ m, S_m = i}` (`seq Y ⁻¹' Hits i`), `M_n = #{i ∈ [1,n] : E_i}` (`M n (seq Y ω)`).

**Lemma `prop-renewal-moment`.** Under either (`eqn-few-renewal-upper`) `P(E_i) ≤ i^{−α+o(1)}` or
(`eqn-few-renewal-lower`) `P(Y_1 ≥ n) ≥ n^{−(1−α)+o(1)}`, `E(M_n^k) ≤ n^{k(1−α)+o(1)}` for each `k`.

ROUTE (differs from the paper; the statement is the paper's). The paper inducts on `k` via
Lemma `prop-renewal-relation`. Here:
* `P(S_{a+b} ≤ n) ≤ P(S_a ≤ n) P(S_b ≤ n)` (independence of the prefix and the shifted sequence),
  so if `P(S_r ≤ n) ≤ 1/2` then `P(M_n ≥ jr) ≤ P(S_{jr} ≤ n) ≤ 2^{−j}` and
  `E(M_n^k) ≤ C_k r^k` (`gmsm_moment_le`);
* under the upper hypothesis, `r = ⌈2 E M_n⌉ + 1` works (Markov), and `E M_n = Σ_{i ≤ n} P(E_i)`;
* under the lower hypothesis, `r = ⌈1/P(Y_1 > n)⌉` works (`P(M_n ≥ r) ≤ P(Y_1 ≤ n)^r`).

FAITHFULNESS NOTES.
* `o(1)` exponents are written with constants: `∀ ε > 0, ∃ C > 0, ∀ i ≥ 1, … ≤ C i^{…+ε}` (and
  `≥ c n^{…−ε}`), which is equivalent since only finitely many indices are below any threshold.
* All `α > 0` are covered. For `α > 1` both hypotheses are unsatisfiable, and this is proved
  (`Σ_i P(E_i) = ∞` under the upper one; `P(Y_1 ≥ n) → ∞` under the lower one).
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology

noncomputable section

namespace GMS.Renewal

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℕ}

lemma gmsm_M_eq_sum (n : ℕ) (y : ℕ → ℕ) :
    M n y = ∑ i ∈ Finset.Icc 1 n, if y ∈ Hits i then 1 else 0 := by
  unfold M; rw [Finset.card_filter]

lemma gmsm_measurable_M (n : ℕ) : Measurable (M n) := by
  have : M n = fun y => ∑ i ∈ Finset.Icc 1 n, if y ∈ Hits i then 1 else 0 := by
    funext y; exact gmsm_M_eq_sum n y
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_hits i) measurable_const measurable_const

lemma gmsm_M_le (n : ℕ) (y : ℕ → ℕ) : M n y ≤ n := by
  unfold M
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If `S_r ≤ n` then at least `r` renewals occur in `[1, n]`. -/
lemma gmsm_le_M_of_S_le {y : ℕ → ℕ} (hy : ∀ j, 1 ≤ y j) {n r : ℕ} (h : S y r ≤ n) :
    r ≤ M n y := by
  unfold M
  have h0 : S y 0 = 0 := by simp [S]
  have hsub : (Finset.Icc 1 r).image (S y) ⊆ (Finset.Icc 1 n).filter fun i => y ∈ Hits i := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_Icc] at hl
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, l, rfl⟩
    · have := (S_strictMono hy) (show 0 < l by omega); omega
    · exact ((S_strictMono hy).monotone hl.2).trans h
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ (S_strictMono hy).injective, Nat.card_Icc,
    Nat.add_sub_cancel] at this

lemma gmsm_measurableSet_S_le (hY : ∀ j, Measurable (Y j)) (m n : ℕ) :
    MeasurableSet {ω | S (seq Y ω) m ≤ n} :=
  ((measurable_S m).comp (measurable_seq hY)) measurableSet_Iic

/-- Submultiplicativity: `P(S_{a+b} ≤ n) ≤ P(S_a ≤ n) P(S_b ≤ n)`. -/
lemma gmsm_S_add_le (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (n a b : ℕ) :
    P {ω | S (seq Y ω) (a + b) ≤ n} ≤
      P {ω | S (seq Y ω) a ≤ n} * P {ω | S (seq Y ω) b ≤ n} := by
  have hsub : {ω | S (seq Y ω) (a + b) ≤ n} ⊆ (fun ω => S (seq Y ω) a) ⁻¹' Iic n ∩
      (fun ω => shift a (seq Y ω)) ⁻¹' {y | S y b ≤ n} := by
    intro ω h
    simp only [mem_ofPred_eq] at h
    rw [S_add] at h
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
    omega
  have hG : MeasurableSet {y : ℕ → ℕ | S y b ≤ n} := (measurable_S b) measurableSet_Iic
  calc _ ≤ _ := measure_mono hsub
    _ = P ((fun ω => S (seq Y ω) a) ⁻¹' Iic n) *
          P ((fun ω => shift a (seq Y ω)) ⁻¹' {y | S y b ≤ n}) :=
        (indep_prefix_shift hY hind a).measure_inter_preimage_eq_mul _ _ measurableSet_Iic hG
    _ = _ := by
        congr 1
        calc P ((fun ω => shift a (seq Y ω)) ⁻¹' {y | S y b ≤ n})
            = P.map (fun ω => shift a (seq Y ω)) {y | S y b ≤ n} :=
              (Measure.map_apply ((measurable_shift a).comp (measurable_seq hY)) hG).symm
          _ = P.map (seq Y) {y | S y b ≤ n} := by rw [map_shift_seq hY hind hid a]
          _ = P (seq Y ⁻¹' {y | S y b ≤ n}) := Measure.map_apply (measurable_seq hY) hG

lemma gmsm_S_mul_le (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (n r : ℕ) :
    ∀ j : ℕ, P {ω | S (seq Y ω) (j * r) ≤ n} ≤ P {ω | S (seq Y ω) r ≤ n} ^ j
  | 0 => by simp [prob_le_one]
  | j + 1 => by
    rw [Nat.succ_mul, pow_succ]
    exact (gmsm_S_add_le hY hind hid n (j * r) r).trans
      (mul_le_mul_left (gmsm_S_mul_le hY hind hid n r j) _)

/-- The constant `C_k = Σ_j (j+1)^k 2^{−j}`. -/
def gmsm_Ck (k : ℕ) : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ j

lemma gmsm_summable_Ck (k : ℕ) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (r := 1 / 2) (by norm_num [Real.norm_eq_abs, abs_of_pos])
  have h1 := ((summable_nat_add_iff 1).mpr h).mul_left 2
  refine h1.congr fun j => ?_
  push_cast
  rw [pow_succ]; ring

/-- The core moment bound: if `P(S_r ≤ n) ≤ 1/2` with `r ≥ 1`, then `E(M_n^k) ≤ C_k r^k`. -/
lemma gmsm_moment_le (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (n r k : ℕ)
    (hr : 1 ≤ r) (hq : P {ω | S (seq Y ω) r ≤ n} ≤ 1 / 2) :
    ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ gmsm_Ck k * (r : ℝ) ^ k := by
  have hmM : Measurable fun ω => M n (seq Y ω) := (gmsm_measurable_M n).comp (measurable_seq hY)
  set A : ℕ → Set Ω := fun j => {ω | j * r ≤ M n (seq Y ω)}
  have hA : ∀ j, MeasurableSet (A j) := fun j => hmM measurableSet_Ici
  set f : ℕ → Ω → ℝ := fun j => (A j).indicator fun _ => (((j : ℝ) + 1) * r) ^ k
  -- pointwise bound
  have hpt : ∀ ω, (M n (seq Y ω) : ℝ) ^ k ≤ ∑ j ∈ Finset.range (n + 1), f j ω := by
    intro ω
    set m := M n (seq Y ω)
    set j0 := m / r
    have hj0 : j0 ∈ Finset.range (n + 1) := by
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self m r).trans ?_))
      exact gmsm_M_le n _
    have hmem : ω ∈ A j0 := by
      show j0 * r ≤ m
      exact Nat.div_mul_le_self m r
    have hlt : m < (j0 + 1) * r := by
      have := Nat.lt_mul_div_succ m (show 0 < r by omega)
      rw [mul_comm]; exact this
    have hlt' : (m : ℝ) ≤ ((j0 : ℝ) + 1) * r := by exact_mod_cast hlt.le
    calc (m : ℝ) ^ k ≤ (((j0 : ℝ) + 1) * r) ^ k := pow_le_pow_left₀ (by positivity) hlt' k
      _ = f j0 ω := by simp only [f, indicator_of_mem hmem]
      _ ≤ _ := Finset.single_le_sum (f := fun j => f j ω)
          (fun j _ => indicator_nonneg (fun _ _ => by positivity) _) hj0
  have hint : ∀ j, Integrable (f j) P := fun j =>
    (integrable_const _).indicator (hA j)
  have hAj : ∀ j, P.real (A j) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have h1 : P (A j) ≤ (1 / 2 : ENNReal) ^ j := by
      calc P (A j) ≤ P {ω | S (seq Y ω) (j * r) ≤ n} := measure_mono fun ω hω =>
            S_le_of_le_M (fun i => hpos i ω) hω
        _ ≤ P {ω | S (seq Y ω) r ≤ n} ^ j := gmsm_S_mul_le hY hind hid n r j
        _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (zero_le) hq j
    have h2 := ENNReal.toReal_mono (by simp) h1
    rw [ENNReal.toReal_pow] at h2
    simpa [measureReal_def] using h2
  calc ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ ∫ ω, ∑ j ∈ Finset.range (n + 1), f j ω ∂P := by
        refine integral_mono ?_ (integrable_finsetSum _ fun j _ => hint j) hpt
        refine Integrable.of_bound (C := (n : ℝ) ^ k) ?_ (Eventually.of_forall fun ω => ?_)
        · exact ((continuous_pow k).measurable.comp
            (measurable_from_nat.comp hmM)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast gmsm_M_le n _) k
    _ = ∑ j ∈ Finset.range (n + 1), ∫ ω, f j ω ∂P := integral_finsetSum _ fun j _ => hint j
    _ = ∑ j ∈ Finset.range (n + 1), P.real (A j) * (((j : ℝ) + 1) * r) ^ k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [f]
        rw [integral_indicator_const _ (hA j), smul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (n + 1), (r : ℝ) ^ k * (((j : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow]
        nlinarith [hAj j, show (0 : ℝ) ≤ ((j : ℝ) + 1) ^ k * (r : ℝ) ^ k by positivity]
    _ = (r : ℝ) ^ k * ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ (r : ℝ) ^ k * gmsm_Ck k := by
        gcongr
        exact (gmsm_summable_Ck k).sum_le_tsum _ fun j _ => by positivity
    _ = gmsm_Ck k * (r : ℝ) ^ k := mul_comm _ _

lemma gmsm_Ck_nonneg (k : ℕ) : 0 ≤ gmsm_Ck k :=
  tsum_nonneg fun j => by positivity

/-- From a choice of `r ≤ D n^s` with `P(S_r ≤ n) ≤ 1/2` to the moment bound. -/
lemma gmsm_moment_of_r (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (k : ℕ) (s D : ℝ)
    (hD : 0 ≤ D)
    (hr : ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, 1 ≤ r ∧ P {ω | S (seq Y ω) r ≤ n} ≤ 1 / 2 ∧
      (r : ℝ) ≤ D * (n : ℝ) ^ s) (e : ℝ) (he : s * k ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ C * (n : ℝ) ^ e := by
  refine ⟨gmsm_Ck k * D ^ k + 1, by positivity [gmsm_Ck_nonneg k], fun n hn => ?_⟩
  obtain ⟨r, hr1, hq, hrD⟩ := hr n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  calc _ ≤ gmsm_Ck k * (r : ℝ) ^ k := gmsm_moment_le hY hind hid hpos n r k hr1 hq
    _ ≤ gmsm_Ck k * (D * (n : ℝ) ^ s) ^ k := by
        gcongr
        exact gmsm_Ck_nonneg k
    _ = gmsm_Ck k * D ^ k * (n : ℝ) ^ (s * k) := by
        rw [mul_pow, Real.rpow_mul_natCast hn0]; ring
    _ ≤ (gmsm_Ck k * D ^ k + 1) * (n : ℝ) ^ e := by
        have h1 : (n : ℝ) ^ (s * k) ≤ (n : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hn1 he
        have h2 : (0 : ℝ) ≤ (n : ℝ) ^ e := by positivity
        have h3 : 0 ≤ gmsm_Ck k * D ^ k := by positivity [gmsm_Ck_nonneg k]
        nlinarith

/-- `E M_n = Σ_{i ∈ [1,n]} P(E_i)`. -/
lemma gmsm_integral_M (hY : ∀ j, Measurable (Y j)) (n : ℕ) :
    ∫ ω, (M n (seq Y ω) : ℝ) ∂P = ∑ i ∈ Finset.Icc 1 n, P.real (seq Y ⁻¹' Hits i) := by
  have hm : ∀ i, MeasurableSet (seq Y ⁻¹' Hits i) := fun i =>
    (measurable_seq hY) (measurableSet_hits i)
  have : (fun ω => (M n (seq Y ω) : ℝ)) =
      fun ω => ∑ i ∈ Finset.Icc 1 n, (seq Y ⁻¹' Hits i).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    rw [gmsm_M_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : seq Y ω ∈ Hits i
    · simp [h]
    · simp [h]
  rw [this, integral_finsetSum _ fun i _ => (integrable_const _).indicator (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hm i), smul_eq_mul, mul_one]

lemma gmsm_sum_Icc_eq_range (g : ℕ → ℝ) :
    ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, g i = ∑ j ∈ Finset.range n, g (j + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← gmsm_sum_Icc_eq_range g n, Finset.sum_Icc_succ_top (by omega)]

/-- Markov: `P(S_r ≤ n) ≤ E M_n / r`. -/
lemma gmsm_S_le_markov (hY : ∀ j, Measurable (Y j)) (hpos : ∀ j ω, 1 ≤ Y j ω) (n r : ℕ) :
    (r : ℝ) * P.real {ω | S (seq Y ω) r ≤ n} ≤ ∫ ω, (M n (seq Y ω) : ℝ) ∂P := by
  have hmM : Measurable fun ω => M n (seq Y ω) := (gmsm_measurable_M n).comp (measurable_seq hY)
  have hint : Integrable (fun ω => (M n (seq Y ω) : ℝ)) P := by
    refine Integrable.of_bound (C := (n : ℝ)) (measurable_from_nat.comp hmM).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact_mod_cast gmsm_M_le n _
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => by positivity) hint
    (r : ℝ)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => ?_)
    (measure_ne_top _ _)) (Nat.cast_nonneg r)) h
  show (r : ℝ) ≤ _
  exact_mod_cast gmsm_le_M_of_S_le (fun j => hpos j ω) hω

lemma gmsm_ofReal_half {x : ℝ} (h : x ≤ 1 / 2) : ENNReal.ofReal x ≤ 1 / 2 := by
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- Under the upper hypothesis, `α ≤ 1` (the hypothesis is unsatisfiable for `α > 1`). -/
lemma gmsm_upper_alpha_le (hY : ∀ j, Measurable (Y j)) (hpos : ∀ j ω, 1 ≤ Y j ω) (α : ℝ)
    (hup : ∀ ε > 0, ∃ C > 0, ∀ i : ℕ, 1 ≤ i →
      P (seq Y ⁻¹' Hits i) ≤ ENNReal.ofReal (C * (i : ℝ) ^ (-α + ε))) : α ≤ 1 := by
  by_contra hα
  push Not at hα
  obtain ⟨C, hC, hCP⟩ := hup ((α - 1) / 2) (by linarith)
  set γ := -α + (α - 1) / 2
  have hγ : γ < -1 := by simp only [γ]; linarith
  have hsum : Summable fun i : ℕ => (i : ℝ) ^ γ := Real.summable_nat_rpow.mpr hγ
  set B := C * ∑' i : ℕ, (i : ℝ) ^ γ
  have hE : ∀ n : ℕ, ∫ ω, (M n (seq Y ω) : ℝ) ∂P ≤ B := by
    intro n
    rw [gmsm_integral_M hY n]
    calc ∑ i ∈ Finset.Icc 1 n, P.real (seq Y ⁻¹' Hits i)
        ≤ ∑ i ∈ Finset.Icc 1 n, C * (i : ℝ) ^ γ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := hCP i (Finset.mem_Icc.mp hi).1
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      _ = C * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ γ := by rw [Finset.mul_sum]
      _ ≤ B := mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun i _ => by positivity) hC.le
  -- `P(S_m ≤ n) → 1`
  set m := ⌈2 * B⌉₊ + 1
  have hmono : Monotone fun n : ℕ => {ω | S (seq Y ω) m ≤ n} := fun a b hab ω h =>
    le_trans (show S (seq Y ω) m ≤ a from h) hab
  have hU : (⋃ n : ℕ, {ω | S (seq Y ω) m ≤ n}) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨S (seq Y ω) m, show S (seq Y ω) m ≤ S (seq Y ω) m from le_rfl⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU, measure_univ] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (show (1 / 2 : ENNReal) < 1 by norm_num))).exists
  have hn' : (1 / 2 : ℝ) < P.real {ω | S (seq Y ω) m ≤ n} := by
    have := ENNReal.toReal_strict_mono (measure_ne_top _ _) hn
    simpa [measureReal_def] using this
  have h1 := gmsm_S_le_markov (P := P) hY hpos n m
  have h2 := hE n
  have hm : 2 * B < m := by
    have := Nat.le_ceil (2 * B)
    simp only [m]; push_cast; linarith
  have hB : 0 ≤ B := mul_nonneg hC.le (tsum_nonneg fun i => Real.rpow_nonneg (Nat.cast_nonneg i) _)
  have : (m : ℝ) / 2 < (m : ℝ) * P.real {ω | S (seq Y ω) m ≤ n} := by
    have : (0 : ℝ) < m := by positivity
    nlinarith
  linarith

open scoped Classical in
/-- **Lemma `prop-renewal-moment`**, under hypothesis (`eqn-few-renewal-upper`)
`P(E_i) ≤ i^{−α+o(1)}`: for each `k ∈ ℕ`, `E(M_n^k) ≤ n^{k(1−α)+o(1)}`. -/
theorem renewal_moment_upper (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (α : ℝ) (hα : 0 < α)
    (hup : ∀ ε > 0, ∃ C > 0, ∀ i : ℕ, 1 ≤ i →
      P (seq Y ⁻¹' Hits i) ≤ ENNReal.ofReal (C * (i : ℝ) ^ (-α + ε)))
    (k : ℕ) : ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ C * (n : ℝ) ^ (k * (1 - α) + ε) := by
  intro ε hε
  have hα1 := gmsm_upper_alpha_le hY hpos α hup
  set ε' := min (ε / (k + 1)) α
  have hε'0 : 0 < ε' := lt_min (by positivity) hα
  obtain ⟨C, hC, hCP⟩ := hup ε' hε'0
  set s := 1 - α + ε'
  have hs0 : 0 < s := by simp only [s]; linarith
  have hs1 : s ≤ 1 := by simp only [s]; linarith [min_le_right (ε / (k + 1)) α]
  refine gmsm_moment_of_r hY hind hid hpos k s (2 * C / s + 2) (by positivity) ?_ _ ?_
  · intro n hn
    set E := ∫ ω, (M n (seq Y ω) : ℝ) ∂P
    have hE0 : 0 ≤ E := integral_nonneg fun ω => by positivity
    have hEle : E ≤ C * ((n : ℝ) ^ s / s) := by
      simp only [E]
      rw [gmsm_integral_M hY n]
      calc ∑ i ∈ Finset.Icc 1 n, P.real (seq Y ⁻¹' Hits i)
          ≤ ∑ i ∈ Finset.Icc 1 n, C * (i : ℝ) ^ (s - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := hCP i (Finset.mem_Icc.mp hi).1
            have : s - 1 = -α + ε' := by simp only [s]; ring
            rw [this]
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
        _ = C * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1) := by
            rw [Finset.mul_sum, gmsm_sum_Icc_eq_range]
            push_cast; rfl
        _ ≤ C * ((n : ℝ) ^ s / s) := by gcongr; exact sum_rpow_le hs0 hs1 n
    set r := ⌈2 * E⌉₊ + 1
    have hr1 : 1 ≤ r := by omega
    have hr2 : 2 * E < r := by
      have := Nat.le_ceil (2 * E); simp only [r]; push_cast; linarith
    have hr3 : (r : ℝ) ≤ 2 * E + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * E by linarith); simp only [r]; push_cast; linarith
    refine ⟨r, hr1, ?_, ?_⟩
    · have hM := gmsm_S_le_markov (P := P) hY hpos n r
      have hr0 : (0 : ℝ) < r := by positivity
      have : P.real {ω | S (seq Y ω) r ≤ n} ≤ 1 / 2 := by
        by_contra h; push Not at h; nlinarith
      rw [← ofReal_measureReal]
      exact gmsm_ofReal_half this
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow (by exact_mod_cast hn) hs0.le
      calc (r : ℝ) ≤ 2 * E + 2 := hr3
        _ ≤ 2 * (C * ((n : ℝ) ^ s / s)) + 2 * (n : ℝ) ^ s := by linarith
        _ = (2 * C / s + 2) * (n : ℝ) ^ s := by field_simp
  · have h1 : ε' * k ≤ ε := by
      have h2 : ε' ≤ ε / (k + 1) := min_le_left _ _
      have h3 : ε / (k + 1) * k ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      calc ε' * k ≤ ε / (k + 1) * k := by gcongr
        _ ≤ ε := h3
    simp only [s]; nlinarith

open scoped Classical in
/-- **Lemma `prop-renewal-moment`**, under hypothesis (`eqn-few-renewal-lower`)
`P(Y_1 ≥ n) ≥ n^{−(1−α)+o(1)}`: for each `k ∈ ℕ`, `E(M_n^k) ≤ n^{k(1−α)+o(1)}`. -/
theorem renewal_moment_lower (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (α : ℝ) (hα : 0 < α)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(1 - α) - ε)) ≤ P (Y 0 ⁻¹' Ici n))
    (k : ℕ) : ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ C * (n : ℝ) ^ (k * (1 - α) + ε) := by
  intro ε hε
  -- `α ≤ 1`
  have hα1 : α ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨c, hc, hcP⟩ := hlow ((α - 1) / 2) (by linarith)
    have hδ : (0 : ℝ) < (α - 1) / 2 := by linarith
    obtain ⟨n, hn2, hn1⟩ := ((((tendsto_rpow_atTop hδ).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (1 / c)).and
      (eventually_ge_atTop 1)).exists
    have h1 := (hcP n hn1).trans prob_le_one
    rw [ENNReal.ofReal_le_one] at h1
    have e : -(1 - α) - (α - 1) / 2 = (α - 1) / 2 := by ring
    rw [e] at h1
    simp only [Function.comp] at hn2
    have := (div_lt_iff₀' hc).mp hn2
    linarith
  set ε' := ε / (k + 1)
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨c, hc, hcP⟩ := hlow ε' hε'0
  set s := 1 - α + ε'
  have hs0 : 0 < s := by simp only [s]; linarith
  refine gmsm_moment_of_r hY hind hid hpos k s ((2 : ℝ) ^ s / c + 1) (by positivity) ?_ _ ?_
  · intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcompl : P (Y 0 ⁻¹' Iic n) = 1 - P (Y 0 ⁻¹' Ici (n + 1)) := by
      have : Y 0 ⁻¹' Iic n = (Y 0 ⁻¹' Ici (n + 1))ᶜ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Ici, not_le]; omega
      rw [this, prob_compl_eq_one_sub ((hY 0) measurableSet_Ici)]
    set q := (P (Y 0 ⁻¹' Ici (n + 1))).toReal
    have hq1 : q ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hcq : c * ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ q := by
      have h := hcP (n + 1) (by omega)
      have e : -(1 - α) - ε' = -s := by simp only [s]; ring
      rw [e] at h
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h
    have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hcq
    have hPle : P (Y 0 ⁻¹' Iic n) = ENNReal.ofReal (1 - q) := by
      rw [hcompl, ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one, ENNReal.ofReal_toReal
        (measure_ne_top _ _)]
    set r := ⌈1 / q⌉₊
    have hr : 1 / q ≤ r := Nat.le_ceil _
    have hr1 : 1 ≤ r := by
      have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
      exact_mod_cast this
    have hrq : 1 ≤ (r : ℝ) * q := by rwa [div_le_iff₀ hqpos] at hr
    refine ⟨r, hr1, ?_, ?_⟩
    · calc P {ω | S (seq Y ω) r ≤ n} ≤ P {ω | r ≤ M n (seq Y ω)} :=
            measure_mono fun ω hω => gmsm_le_M_of_S_le (fun j => hpos j ω) hω
        _ ≤ P (Y 0 ⁻¹' Iic n) ^ r := measure_le_M hY hind hid hpos n r
        _ = ENNReal.ofReal ((1 - q) ^ r) := by rw [hPle, ENNReal.ofReal_pow (by linarith)]
        _ ≤ 1 / 2 := by
            refine gmsm_ofReal_half ((one_sub_pow_le_exp hq0 hq1 r).trans ?_)
            have h2 : Real.exp (-(r * q)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
            have h3 : Real.exp (-1) ≤ 1 / 2 := by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
              have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
            linarith
    · have hr2 : (r : ℝ) ≤ 1 / q + 1 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ 1 / q by positivity); linarith
      have hpow : ((n + 1 : ℕ) : ℝ) ^ s ≤ (2 : ℝ) ^ s * (n : ℝ) ^ s := by
        rw [← Real.mul_rpow (by norm_num) hn0.le]
        exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hs0.le
      have hq' : 1 / q ≤ ((n + 1 : ℕ) : ℝ) ^ s / c := by
        rw [div_le_div_iff₀ hqpos hc, one_mul]
        have : c * ((n + 1 : ℕ) : ℝ) ^ (-s) * ((n + 1 : ℕ) : ℝ) ^ s = c := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; simp
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity) s]
      have hns : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow hn1 hs0.le
      calc (r : ℝ) ≤ 1 / q + 1 := hr2
        _ ≤ (2 : ℝ) ^ s * (n : ℝ) ^ s / c + (n : ℝ) ^ s := by
            have := div_le_div_of_nonneg_right hpow hc.le; linarith
        _ = ((2 : ℝ) ^ s / c + 1) * (n : ℝ) ^ s := by ring
  · have h3 : ε / (k + 1) * k ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    simp only [s, ε'] at h3 ⊢; nlinarith

open scoped Classical in
/-- **Lemma `prop-renewal-moment`** (as stated): in the setting of Lemma `prop-few-renewal`, if
`α > 0` and either `P(E_i) ≤ i^{−α+o(1)}` or `P(Y_1 ≥ n) ≥ n^{−(1−α)+o(1)}`, then for each
`k ∈ ℕ`, `E(M_n^k) ≤ n^{k(1−α)+o(1)}`, i.e. for every `ε > 0` there is `C` with
`E(M_n^k) ≤ C n^{k(1−α)+ε}` for all `n ≥ 1`. -/
theorem renewal_moment (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (α : ℝ) (hα : 0 < α)
    (hyp : (∀ ε > 0, ∃ C > 0, ∀ i : ℕ, 1 ≤ i →
        P (seq Y ⁻¹' Hits i) ≤ ENNReal.ofReal (C * (i : ℝ) ^ (-α + ε))) ∨
      (∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (c * (n : ℝ) ^ (-(1 - α) - ε)) ≤ P (Y 0 ⁻¹' Ici n)))
    (k : ℕ) : ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (M n (seq Y ω) : ℝ) ^ k ∂P ≤ C * (n : ℝ) ^ (k * (1 - α) + ε) := by
  rcases hyp with h | h
  · exact renewal_moment_upper hY hind hid hpos α hα h k
  · exact renewal_moment_lower hY hind hid hpos α hα h k

end GMS.Renewal
