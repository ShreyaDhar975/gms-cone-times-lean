import GMSConeTimes.XAsymp

/-!
# Lemma `prop-few-F`, conditional form

The second sentence of Lemma `prop-few-F`: fix `C ≥ 1` and let `n' ∈ [n, Cn]`. Conditionally on
`{X(1,n') has no burgers}`, `P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν) = o^∞(n)`. The constant depends on `C`
but not on the choice of `n'`.

The proof is the paper's: "combine the unconditional version with Lemma `prop-X-asymp`". We have
`P(A | B) ≤ P(A) / P(B)`, with `P(A) = o^∞(n)` (`few_F_of_shimura`) and `P(B) ≥ c n'^{−μ−1}`
(`X_asymp_noBurger` with `ε = 1`, after translating to the window `X(1, n')`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace GMS
namespace XA

/-- Real arithmetic: `C⁻² n⁻² ≤ n'^{−μ−1}` for `1 ≤ n ≤ n' ≤ C n` and `μ ≤ 1`. -/
lemma rpow_cond_aux {μ C x y : ℝ} (hμ : μ ≤ 1) (_hC : 1 ≤ C) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ C * x) : (C * x) ^ (-(2 : ℝ)) ≤ y ^ (-μ - 1) := by
  have hy1 : 1 ≤ y := hx.trans hxy
  calc (C * x) ^ (-(2 : ℝ)) ≤ y ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num)
    _ ≤ y ^ (-μ - 1) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)

/-- `n^{−(k+2)} = n^{−k} n^{−2}`. -/
lemma rpow_k2 {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ (-((k + 2 : ℕ) : ℝ)) = x ^ (-(k : ℝ)) * x ^ (-(2 : ℝ)) := by
  rw [← Real.rpow_add hx]; congr 1; push_cast; ring

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-few-F`, conditional form**, conditional only on Shimura's results: for
`C ≥ 1`, `ν > μ'` and `k ∈ ℕ` there is `D` such that for all `n ≥ 1` and `n' ∈ [n, Cn]`,
`P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν | X(1,n') has no burgers) ≤ D n^{−k}`. -/
theorem few_F_cond (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (ν : ℝ) (hν : coneMu' p < ν) (C : ℝ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ n' : ℕ, n ≤ n' → (n' : ℝ) ≤ C * n →
      (mu p)[{X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} |
          {X | (window X 1 n').burgers = []}] ≤
        ENNReal.ofReal (D * (n : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨C1, hC1⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hν (k + 2)
  obtain ⟨c, hc, hlow⟩ := X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp 1 one_pos
  have hμ1 : coneMu p ≤ 1 := (coneMu_lt_one hp0).le
  set C1' := max C1 0
  refine ⟨C1' * C ^ 2 / c, fun n hn n' hnn' hn'C => ?_⟩
  set A := {X : Seq | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex}
  set Bv := {X : Seq | (window X 1 n').burgers = []}
  have hn' : 1 ≤ n' := hn.trans hnn'
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  -- lower bound for `P(B)`
  have hPB : c * (n' : ℝ) ^ (-coneMu p - 1) ≤ (mu p Bv).toReal := by
    have := hlow n' hn'
    rwa [measure_window_back p (fun r => r.burgers = []) n'] at this
  have hPB' : c * (C * n) ^ (-(2 : ℝ)) ≤ (mu p Bv).toReal :=
    le_trans (mul_le_mul_of_nonneg_left (rpow_cond_aux hμ1 hC hx (by exact_mod_cast hnn') hn'C)
      hc.le) hPB
  have hpos : 0 < (mu p Bv).toReal := lt_of_lt_of_le (by positivity) hPB'
  have hB0 : mu p Bv ≠ 0 := fun h => by simp [h] at hpos
  have hBt : mu p Bv ≠ ∞ := measure_ne_top _ _
  -- the bound
  rw [cond_apply ((depOn_window (fun r : Reduced => r.burgers = [])).measurableSet)]
  have hA : mu p (Bv ∩ A) ≤ ENNReal.ofReal (C1' * (n : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) :=
    (measure_mono Set.inter_subset_right).trans ((hC1 n hn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  rw [mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul (hA.trans ?_)
  rw [← ENNReal.ofReal_toReal hBt, ← ENNReal.ofReal_mul (by
    have : 0 ≤ C1' := le_max_right _ _
    positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_k2 hx0 k]
  have hC0 : 0 < C := by linarith
  have hCn : (C * n) ^ (-(2 : ℝ)) = C ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) :=
    Real.mul_rpow hC0.le hx0.le
  have hC2 : C ^ 2 * C ^ (-(2 : ℝ)) = 1 := by
    rw [show C ^ 2 = C ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hC0]; simp
  have h1 : 0 ≤ C1' := le_max_right _ _
  have h2 : 0 ≤ (n : ℝ) ^ (-(k : ℝ)) := by positivity
  calc C1' * ((n : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)))
      = C1' * C ^ 2 / c * (n : ℝ) ^ (-(k : ℝ)) * (c * (C * n) ^ (-(2 : ℝ))) := by
        rw [hCn]; field_simp; rw [mul_assoc, hC2, mul_one]
    _ ≤ C1' * C ^ 2 / c * (n : ℝ) ^ (-(k : ℝ)) * (mu p Bv).toReal :=
        mul_le_mul_of_nonneg_left hPB' (by positivity)

end main

end XA
end GMS
