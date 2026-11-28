import GMSConeTimes.Renewal

/-!
# Lemma `prop-few-renewal` (tail-hypothesis form) and its ingredients

`M_n` = the number of renewal times `S_m ∈ [1, n]` (the paper's `M_n = sup{m : S_m ≤ n}`).
-/

open MeasureTheory ProbabilityTheory Filter Set Real

noncomputable section

namespace GMS.Renewal

open scoped Classical in
/-- `M_n`: the number of `i ∈ [1, n]` with `i = S_m` for some `m`. -/
def M (n : ℕ) (y : ℕ → ℕ) : ℕ := ((Finset.Icc 1 n).filter fun i => y ∈ Hits i).card

open scoped Classical in
/-- If at least `m` renewals occur in `[1, n]`, then `S_m ≤ n`. -/
lemma S_le_of_le_M {y : ℕ → ℕ} (hy : ∀ j, 1 ≤ y j) {n m : ℕ} (h : m ≤ M n y) : S y m ≤ n := by
  by_contra hlt
  push Not at hlt
  have hsub : ((Finset.Icc 1 n).filter fun i => y ∈ Hits i) ⊆ (Finset.Ico 1 m).image (S y) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hi1, hin⟩, l, hl⟩ := hi
    refine Finset.mem_image.mpr ⟨l, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hl⟩
    · rcases Nat.eq_zero_or_pos l with rfl | h
      · simp [S] at hl; omega
      · exact h
    · by_contra hml
      have := (S_strictMono hy).monotone (not_lt.mp hml)
      omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Nat.card_Ico] at this
  unfold M at h
  have hm : 1 ≤ m := by
    by_contra h0; push Not at h0
    interval_cases m; simp [S] at hlt
  omega

lemma le_S {y : ℕ → ℕ} {j m : ℕ} (hj : j < m) : y j ≤ S y m :=
  Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℕ}

open scoped Classical in
/-- `P(M_n ≥ m) ≤ P(Y ≤ n)^m`. -/
lemma measure_le_M (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (n m : ℕ) :
    P {ω | m ≤ M n (seq Y ω)} ≤ P (Y 0 ⁻¹' Iic n) ^ m := by
  calc P {ω | m ≤ M n (seq Y ω)} ≤ P (⋂ j ∈ Finset.range m, Y j ⁻¹' Iic n) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_iInter, mem_preimage, mem_Iic, Finset.mem_range]
        intro j hj
        have h1 := S_le_of_le_M (fun j => hpos j ω) hω
        exact (le_S (y := seq Y ω) hj).trans h1
    _ = ∏ j ∈ Finset.range m, P (Y j ⁻¹' Iic n) :=
        hind.meas_biInter fun j _ => ⟨Iic n, measurableSet_Iic, rfl⟩
    _ = P (Y 0 ⁻¹' Iic n) ^ m := by
        rw [Finset.prod_congr rfl fun j _ => (hid j).measure_mem_eq measurableSet_Iic]
        simp

/-- `∑_{i ≥ n} exp(−a i^δ) ≤ C n^{−k}` (with the sum written as a `tsum` of an indicator). -/
lemma tsum_exp_rpow_le (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℕ => if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0) ∧
      ∑' i : ℕ, (if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0) ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ((k : ℝ) + 2) ≤ δ * K := by
    obtain ⟨K, hK⟩ := exists_nat_ge (((k : ℝ) + 2) / δ)
    exact ⟨K, by rw [div_le_iff₀ hδ] at hK; linarith⟩
  set D : ℝ := (K.factorial : ℝ) / a ^ K
  have hD : 0 ≤ D := by positivity
  have hsum2 : Summable (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  refine ⟨D * ∑' i : ℕ, ((i : ℝ) ^ 2)⁻¹, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- pointwise bound `f i ≤ D n^{-k} i^{-2}`
  have hpt : ∀ i : ℕ, (if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0) ≤
      D * (n : ℝ) ^ (-(k : ℝ)) * ((i : ℝ) ^ 2)⁻¹ := by
    intro i
    split_ifs with hi
    · have hi0 : (0 : ℝ) < i := by exact_mod_cast (lt_of_lt_of_le (by omega) hi)
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (le_trans hn hi)
      have hx : 0 ≤ a * (i : ℝ) ^ δ := by positivity
      -- exp(-x) ≤ K!/x^K
      have he : exp (-(a * (i : ℝ) ^ δ)) ≤ (K.factorial : ℝ) / (a * (i : ℝ) ^ δ) ^ K := by
        have h1 := Real.pow_div_factorial_le_exp _ hx K
        have hxK : 0 < (a * (i : ℝ) ^ δ) ^ K := by positivity
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < K.factorial)] at h1
        calc (1 : ℝ) = (a * (i : ℝ) ^ δ) ^ K / (a * (i : ℝ) ^ δ) ^ K := (div_self hxK.ne').symm
          _ ≤ exp (a * (i : ℝ) ^ δ) * K.factorial / (a * (i : ℝ) ^ δ) ^ K := by gcongr
          _ = (K.factorial : ℝ) / (a * (i : ℝ) ^ δ) ^ K * exp (a * (i : ℝ) ^ δ) := by ring
      -- (i^δ)^K = i^{δK} ≥ i^{k+2}
      have hpow : (i : ℝ) ^ ((k : ℝ) + 2) ≤ ((i : ℝ) ^ δ) ^ K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le]
        exact Real.rpow_le_rpow_of_exponent_le hi1 hK
      have hik : (i : ℝ) ^ ((k : ℝ) + 2) = (i : ℝ) ^ (k : ℝ) * (i : ℝ) ^ 2 := by
        rw [Real.rpow_add hi0, Real.rpow_two]
      have hnk : (n : ℝ) ^ (k : ℝ) ≤ (i : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow hn0.le (by exact_mod_cast hi) (by positivity)
      calc exp (-(a * (i : ℝ) ^ δ)) ≤ (K.factorial : ℝ) / (a * (i : ℝ) ^ δ) ^ K := he
        _ = D / ((i : ℝ) ^ δ) ^ K := by rw [mul_pow]; simp only [D]; field_simp
        _ ≤ D / ((n : ℝ) ^ (k : ℝ) * (i : ℝ) ^ 2) := by
            have hle : (n : ℝ) ^ (k : ℝ) * (i : ℝ) ^ 2 ≤ ((i : ℝ) ^ δ) ^ K :=
              calc (n : ℝ) ^ (k : ℝ) * (i : ℝ) ^ 2 ≤ (i : ℝ) ^ (k : ℝ) * (i : ℝ) ^ 2 := by gcongr
                _ = (i : ℝ) ^ ((k : ℝ) + 2) := hik.symm
                _ ≤ ((i : ℝ) ^ δ) ^ K := hpow
            exact div_le_div_of_nonneg_left hD (by positivity) hle
        _ = D * (n : ℝ) ^ (-(k : ℝ)) * ((i : ℝ) ^ 2)⁻¹ := by
            rw [Real.rpow_neg hn0.le]; field_simp
    · positivity
  have hnn : ∀ i : ℕ, 0 ≤ (if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0) := fun i => by
    split_ifs <;> positivity
  have hsumg : Summable (fun i : ℕ => D * (n : ℝ) ^ (-(k : ℝ)) * ((i : ℝ) ^ 2)⁻¹) :=
    hsum2.mul_left _
  have hsumf := Summable.of_nonneg_of_le hnn hpt hsumg
  refine ⟨hsumf, ?_⟩
  calc ∑' i : ℕ, (if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0)
      ≤ ∑' i : ℕ, D * (n : ℝ) ^ (-(k : ℝ)) * ((i : ℝ) ^ 2)⁻¹ := hsumf.tsum_le_tsum hpt hsumg
    _ = D * (∑' i : ℕ, ((i : ℝ) ^ 2)⁻¹) * (n : ℝ) ^ (-(k : ℝ)) := by
        rw [tsum_mul_left]; ring


lemma one_sub_pow_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ exp (-(m * x)) := by
  calc (1 - x) ^ m ≤ exp (-x) ^ m := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) m
    _ = exp (-(m * x)) := by rw [← Real.exp_nat_mul]; ring_nf

open scoped Classical in
/-- **Lemma `prop-few-renewal`** (under hypothesis (`eqn-few-renewal-lower`)): if
`P(Y_1 ≥ n) ≥ n^{−(1−α)+o(1)}`, then for each `ν > 1 − α`,
`P(∃ i ≥ n with M_i ≥ i^ν) = o_n^∞(n)`, i.e. it is `O(n^{−k})` for every `k`.

FAITHFULNESS NOTES:
* `n^{−(1−α)+o(1)} ≤ P(Y_1 ≥ n)` is stated as: for every `ε > 0` there is `c > 0` with
  `c n^{−(1−α)−ε} ≤ P(Y_1 ≥ n)` for all `n ≥ 1` (equivalent, since `n ↦ P(Y_1 ≥ n)` is
  nonincreasing and, under the hypothesis, positive).
* We assume `α ≤ 1`: for `α > 1` the hypothesis is unsatisfiable (it would force
  `P(Y_1 ≥ n) → ∞`), so nothing is lost.
* The alternative hypothesis (`eqn-few-renewal-upper`), `P(E_i) ≤ i^{−α+o(1)}`, is not covered here.
  The paper's lemma is false in that form when `α > 1` and `ν ≤ 0` (then `M_i ≥ i^ν` just says
  `M_i ≥ 1`, which has probability bounded below). -/
theorem few_renewal (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (α ν : ℝ)
    (hα : α ≤ 1) (hν : 1 - α < ν)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(1 - α) - ε)) ≤ P (Y 0 ⁻¹' Ici n))
    (k : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      P {ω | ∃ i ≥ n, (i : ℝ) ^ ν ≤ M i (seq Y ω)} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  set ε := (ν - (1 - α)) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β := 1 - α + ε with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hδ0 : 0 < ν - β := by rw [hβ, hε]; linarith
  obtain ⟨c, hc, hcP⟩ := hlow ε hε0
  set a := c * (2 : ℝ) ^ (-β)
  have ha : 0 < a := by positivity
  obtain ⟨C, -, hC⟩ := tsum_exp_rpow_le a (ν - β) ha hδ0 k
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨hsum, hbound⟩ := hC n hn
  -- per-`i` bound
  have hEi : ∀ i : ℕ, 1 ≤ i →
      P {ω | ⌈(i : ℝ) ^ ν⌉₊ ≤ M i (seq Y ω)} ≤ ENNReal.ofReal (exp (-(a * (i : ℝ) ^ (ν - β)))) := by
    intro i hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    -- P(Y ≤ i) = 1 − P(Y ≥ i+1)
    have hcompl : P (Y 0 ⁻¹' Iic i) = 1 - P (Y 0 ⁻¹' Ici (i + 1)) := by
      have : Y 0 ⁻¹' Iic i = (Y 0 ⁻¹' Ici (i + 1))ᶜ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Ici, not_le]; omega
      rw [this, prob_compl_eq_one_sub ((hY 0) measurableSet_Ici)]
    set q := (P (Y 0 ⁻¹' Ici (i + 1))).toReal
    have hq1 : q ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hcq : c * ((i + 1 : ℕ) : ℝ) ^ (-(1 - α) - ε) ≤ q := by
      have h := hcP (i + 1) (by omega)
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h
    have hPle : P (Y 0 ⁻¹' Iic i) = ENNReal.ofReal (1 - q) := by
      rw [hcompl, ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one, ENNReal.ofReal_toReal
        (measure_ne_top _ _)]
    -- (i+1)^{-β} ≥ 2^{-β} i^{-β}
    have hi2 : ((i + 1 : ℕ) : ℝ) ≤ 2 * i := by push_cast; linarith
    have hpowβ : (2 : ℝ) ^ (-β) * (i : ℝ) ^ (-β) ≤ ((i + 1 : ℕ) : ℝ) ^ (-β) := by
      rw [← Real.mul_rpow (by norm_num) hi0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hi2 (by linarith)
    have hexp : (-(1 - α) - ε) = -β := by rw [hβ]; ring
    rw [hexp] at hcq
    set m := ⌈(i : ℝ) ^ ν⌉₊
    have hm : (i : ℝ) ^ ν ≤ m := Nat.le_ceil _
    calc P {ω | m ≤ M i (seq Y ω)} ≤ P (Y 0 ⁻¹' Iic i) ^ m := measure_le_M hY hind hid hpos i m
      _ = ENNReal.ofReal ((1 - q) ^ m) := by
          rw [hPle, ENNReal.ofReal_pow (by linarith)]
      _ ≤ ENNReal.ofReal (exp (-(m * q))) := ENNReal.ofReal_le_ofReal (one_sub_pow_le_exp hq0 hq1 m)
      _ ≤ ENNReal.ofReal (exp (-(a * (i : ℝ) ^ (ν - β)))) := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
          calc a * (i : ℝ) ^ (ν - β) = c * ((2 : ℝ) ^ (-β) * (i : ℝ) ^ (-β)) * (i : ℝ) ^ ν := by
                simp only [a]; rw [Real.rpow_sub hi0, Real.rpow_neg hi0.le]; field_simp
            _ ≤ c * ((i + 1 : ℕ) : ℝ) ^ (-β) * (i : ℝ) ^ ν := by gcongr
            _ ≤ q * m := by
                gcongr
            _ = m * q := by ring
  -- union bound
  have hsub : {ω | ∃ i ≥ n, (i : ℝ) ^ ν ≤ M i (seq Y ω)} ⊆
      ⋃ i : ℕ, (if n ≤ i then {ω | ⌈(i : ℝ) ^ ν⌉₊ ≤ M i (seq Y ω)} else ∅) := by
    rintro ω ⟨i, hi, h⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [if_pos hi]
    exact Nat.ceil_le.mpr h
  calc P {ω | ∃ i ≥ n, (i : ℝ) ^ ν ≤ M i (seq Y ω)}
      ≤ ∑' i : ℕ, P (if n ≤ i then {ω | ⌈(i : ℝ) ^ ν⌉₊ ≤ M i (seq Y ω)} else ∅) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (if n ≤ i then exp (-(a * (i : ℝ) ^ (ν - β))) else 0) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        split_ifs with hi
        · exact hEi i (le_trans hn hi)
        · simp
    _ = ENNReal.ofReal (∑' i : ℕ, if n ≤ i then exp (-(a * (i : ℝ) ^ (ν - β))) else 0) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by split_ifs <;> positivity) hsum).symm
    _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hbound

end GMS.Renewal
