import GMSConeTimes.AppReg
import GMSConeTimes.JCompare

/-!
# Appendix A: the analogue of Lemma `prop-J-compare`

**`I_compare`.** There is `c > 0` such that for every `N ≥ 2` and `η > 0`,
`P(I > Nn) ≥ (c N^{−μ} − η) P(I > n)` for all large `n`.

Proof as for `J_compare`, reading forward: by `ancestor_reg`, `P(E_n(ε) | I > n) ≥ 1/2`; given
a past `X(1,n)` with `≥ ε√n` burgers of each type, `I > Nn` holds as soon as the future word
`X(n+1, Nn)` has `cO_b + cF ≤ ε√n` (`XA.compB`); by the forward transfer and Lemma
`prop-bm-cone-asymp` for `Bs B` this has probability `≳ (ε²/N)^μ`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

lemma LowWB_sub_zero (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : LowWB L a δ ⊆ LowWB L a 0 := fun X hX b => by
  refine ⟨(hX b).1, ?_⟩
  rw [zero_mul]
  have := (hX b).1
  have : (0 : ℝ) ≤ cB (window X 1 L) b := Nat.cast_nonneg _
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

section imports

variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

include hB hind hp

/-- Lower transfer for the order-count event (forward windows). -/
lemma T1_upB (g : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (nuZ P' (Bs B) p (K2 g)).toReal - η ≤
      (mu p (LowWB L (g + kk κ) 0)).toReal := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  filter_upwards [T1B' hp B hB hind g (-2 * κ) hκ hη] with L hL
  have h1 : (nuZ P' (Bs B) p (K2 g)).toReal ≤ (nuZ P' (Bs B) p (Klow g (-2 * κ) κ)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (K2_sub_Klow g))
  have h2 : (mu p (LowWB L (g + kk κ) (-2 * κ))).toReal ≤ (mu p (LowWB L (g + kk κ) 0)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (LowWB_sub_zero _ _ _))
  linarith

/-- **The analogue of Lemma `prop-J-compare`** (conditional on the imported results). -/
theorem I_compare (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (hp0 : 0 < (p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (c * (N : ℝ) ^ (-coneMu p) - η) * (mu p (JnO n)).toReal ≤ (mu p (JnO (N * n))).toReal := by
  obtain ⟨ε, hε, hreg⟩ := ancestor_reg Shi Shi2 Sup MU MC B hB hind p hp0 hp (q := 1 / 2)
    (by norm_num)
  have hreg' := hreg ε hε le_rfl
  obtain ⟨cu, hcu, a0, ha0, hu⟩ := u_lower (Bs B) (hB_s hB) (hind_s hind) p Shi hp0 hp
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  set e0 := min (ε / 2) (a0 / 2)
  have he0 : 0 < e0 := lt_min (by positivity) (by positivity)
  refine ⟨cu * e0 ^ (2 * μ) / 2, by positivity, fun N hN η hη => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set s := √((N : ℝ) - 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  set g0 := ε / (2 * s)
  have hg0 : 0 < g0 := by positivity
  have hu0 : cu * e0 ^ (2 * μ) * (N : ℝ) ^ (-μ) ≤ (nuZ P' (Bs B) p (K2 (kk g0))).toReal := by
    set a := min g0 (a0 / 2)
    have ha : 0 < a := lt_min hg0 (by positivity)
    have h1 := hu a ha (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h2 : (nuZ P' (Bs B) p (K2 (kk a))).toReal ≤ (nuZ P' (Bs B) p (K2 (kk g0))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (K2_mono fun b => by
        rw [crd_kk, crd_kk]; exact min_le_left _ _))
    have hsN : s ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsN0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
    have h3 : e0 / √(N : ℝ) ≤ a := by
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hsN0]
        calc e0 ≤ ε / 2 := min_le_left _ _
          _ = g0 * s := by simp only [g0]; field_simp
          _ ≤ g0 * √(N : ℝ) := mul_le_mul_of_nonneg_left hsN hg0.le
      · have : 1 ≤ √(N : ℝ) := by rw [Real.one_le_sqrt]; linarith
        calc e0 / √(N : ℝ) ≤ e0 := div_le_self he0.le this
          _ ≤ a0 / 2 := min_le_right _ _
    have h4 : (e0 / √(N : ℝ)) ^ (2 * μ) ≤ a ^ (2 * μ) :=
      Real.rpow_le_rpow (by positivity) h3 (by positivity)
    have h5 : (e0 / √(N : ℝ)) ^ (2 * μ) = e0 ^ (2 * μ) * (N : ℝ) ^ (-μ) := by
      rw [Real.div_rpow he0.le hsN0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      congr 2; ring
    rw [h5] at h4
    calc cu * e0 ^ (2 * μ) * (N : ℝ) ^ (-μ) = cu * (e0 ^ (2 * μ) * (N : ℝ) ^ (-μ)) := by ring
      _ ≤ cu * a ^ (2 * μ) := mul_le_mul_of_nonneg_left h4 hcu.le
      _ ≤ _ := h1.trans h2
  have hT := T1_upB B hB hind p hp (kk g0) (κ := g0) hg0 hη
  have hLtend : Tendsto (fun n : ℕ => (N - 1) * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega)
  have hT' := hLtend.eventually hT
  filter_upwards [hT', hreg', eventually_ge_atTop 1] with n hn hEn hn1
  set L := (N - 1) * n
  have hNn : n ≤ N * n := Nat.le_mul_of_pos_left n (by omega)
  have hL : N * n - n = L := by simp only [L]; rw [Nat.sub_mul, one_mul]
  have hLr : (L : ℝ) = ((N : ℝ) - 1) * n := by
    simp only [L]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hsL : √(L : ℝ) = s * √(n : ℝ) := by rw [hLr, Real.sqrt_mul (by linarith)]
  set S : Set Reduced := {r | r.orders = [] ∧ ∀ b, ε * √(n : ℝ) ≤ cB r b}
  have hsum : ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) * (mu p (Set.univ ∩ RSO n S)).toReal ≤
      1 * (mu p (JnO (N * n) ∩ RSO n S)).toReal := by
    by_cases hpos : 0 ≤ (nuZ P' (Bs B) p (K2 (kk g0))).toReal - η
    · refine sum_compareO n S (measurableSet_JnO _) MeasurableSet.univ hpos zero_le_one
        fun r ⟨hr0, hrB⟩ => ?_
      rw [Set.univ_inter, one_mul]
      have hRr : ∀ X ∈ RrO n r, window X 1 n = r := fun X hX => hX
      set a' := pt fun b => (cB r b : ℝ) / √(L : ℝ)
      have hsL0 : 0 < √(L : ℝ) := by rw [hsL]; positivity
      have ha' : ∀ b, crd b a' * √((N * n - n : ℕ) : ℝ) = cB r b := fun b => by
        rw [hL, crd_pt]; field_simp
      have hlow := lower_CO (p := p) hNn (depOn_RrO n r) hRr hr0 a' ha' (δ := 0) (δ' := 0)
        (by simp)
      rw [hL] at hlow
      have hsub : LowWB L (kk g0 + kk g0) 0 ⊆ LowWB L a' 0 := LowWB_mono fun b => by
        rw [crd_add_kk, crd_kk, crd_pt, le_div_iff₀ hsL0]
        have : (g0 + g0) * √(L : ℝ) = ε * √(n : ℝ) := by
          rw [hsL]; simp only [g0]; field_simp; ring
        rw [this]; exact hrB b
      have h1 : (mu p (LowWB L (kk g0 + kk g0) 0)).toReal ≤ (mu p (LowWB L a' 0)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      have h2 : (mu p (EnO (N * n) 0 ∩ RrO n r)).toReal ≤ (mu p (JnO (N * n) ∩ RrO n r)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.inter_subset_inter_left _ (EnO_sub_JnO _ 0)))
      have hC0 : 0 ≤ (mu p (RrO n r)).toReal := ENNReal.toReal_nonneg
      calc ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) * (mu p (RrO n r)).toReal
          ≤ (mu p (LowWB L (kk g0 + kk g0) 0)).toReal * (mu p (RrO n r)).toReal :=
            mul_le_mul_of_nonneg_right hn hC0
        _ ≤ (mu p (LowWB L a' 0)).toReal * (mu p (RrO n r)).toReal :=
            mul_le_mul_of_nonneg_right h1 hC0
        _ = (mu p (RrO n r)).toReal * (mu p (LowWB L a' 0)).toReal := by ring
        _ ≤ _ := hlow.trans h2
    · push Not at hpos
      have : 0 ≤ (mu p (JnO (N * n) ∩ RSO n S)).toReal := ENNReal.toReal_nonneg
      nlinarith [ENNReal.toReal_nonneg (a := mu p (Set.univ ∩ RSO n S))]
  have hRS : Set.univ ∩ RSO n S = EnO n ε := by
    ext X; simp [RSO, S, EnO, EfO]
  rw [hRS, one_mul] at hsum
  have hJ : (mu p (JnO (N * n) ∩ RSO n S)).toReal ≤ (mu p (JnO (N * n))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hEn' : 1 / 2 * (mu p (JnO n)).toReal ≤ (mu p (EnO n ε)).toReal := by
    have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [← this]; exact hEn
  have hJ0 : 0 ≤ (mu p (JnO n)).toReal := ENNReal.toReal_nonneg
  by_cases hneg : cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η ≤ 0
  · calc (cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η) * (mu p (JnO n)).toReal ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hJ0
      _ ≤ _ := ENNReal.toReal_nonneg
  · push Not at hneg
    have hk : cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η ≤
        1 / 2 * ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) := by linarith
    calc (cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η) * (mu p (JnO n)).toReal
        ≤ 1 / 2 * ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) * (mu p (JnO n)).toReal :=
          mul_le_mul_of_nonneg_right hk hJ0
      _ = ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) * (1 / 2 * (mu p (JnO n)).toReal) := by ring
      _ ≤ ((nuZ P' (Bs B) p (K2 (kk g0))).toReal - η) * (mu p (EnO n ε)).toReal :=
          mul_le_mul_of_nonneg_left hEn' (by linarith)
      _ ≤ _ := hsum.trans hJ

end imports

end AO
end GMS
