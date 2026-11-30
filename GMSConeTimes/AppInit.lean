import GMSConeTimes.AppUpper
import GMSConeTimes.AppICompare
import GMSConeTimes.InitialReg

/-!
# Appendix A: the analogue of Lemma `prop-initial-reg`

`GmO m ζ n`: `I > m` and `|X(1,j)| ≤ ζ√n` for every `j ∈ [1, m]`.

**`initial_regB`.** For `q ∈ (0,1)` and `ζ > 0` there are `0 < λ₀ ≤ λ₁ ≤ 1/2` and `n_*` such that
for every `n ≥ n_*` some `m ∈ [λ₀ n, λ₁ n]` has `P(GmO m ζ n | I > n) ≥ 1 − q`.

Proof as for `initial_reg`, reading forward: `upper_regB`, `ancestor_reg`, `lower_CO`, the forward
transfer `T1_upB` and Lemma `prop-bm-cone-asymp` for `Bs B` (`u_lower`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {p : unitInterval}

/-- `G_m(ζ)` at scale `n`. -/
def GmO (m : ℕ) (ζ : ℝ) (n : ℕ) : Set Seq :=
  {X | (window X 1 (m : ℤ)).orders = [] ∧
    ∀ j ∈ Finset.Icc 1 m, ((window X 1 (j : ℤ)).length : ℝ) ≤ ζ * √(n : ℝ)}

lemma depOn_GmO (m : ℕ) (ζ : ℝ) (n : ℕ) : DepOn (Finset.Icc 1 (m : ℤ)) (GmO m ζ n) := by
  intro X X' h
  simp only [GmO, Set.mem_ofPred_eq]
  have hw : ∀ j ∈ Finset.Icc 1 m, window X 1 (j : ℤ) = window X' 1 (j : ℤ) :=
    fun j hj => window_eq_of_agree fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi hj ⊢; omega)
  have hw0 : window X 1 (m : ℤ) = window X' 1 (m : ℤ) := window_eq_of_agree h
  rw [hw0]
  exact and_congr_right' ⟨fun H j hj => hw j hj ▸ H j hj, fun H j hj => (hw j hj).symm ▸ H j hj⟩

lemma measurableSet_GmO (m : ℕ) (ζ : ℝ) (n : ℕ) : MeasurableSet (GmO m ζ n) :=
  (depOn_GmO m ζ n).measurableSet

lemma PS.real_split (A B : Set Seq) (hB : MeasurableSet B) :
    (mu p A).toReal = (mu p (A ∩ B)).toReal + (mu p (A \ B)).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_inter_add_sdiff _ hB]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 800000 in
/-- **Lemma `prop-initial-reg`** (conditional on the imported results). -/
theorem initial_regB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ {q ζ : ℝ}, 0 < q → q < 1 → 0 < ζ →
    ∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧ lam1 ≤ 1 / 2 ∧ lam1 ≤ C0 * ζ ^ 2 ∧
      ∃ n0 : ℕ, ∀ n ≥ n0, ∃ m : ℕ,
      lam0 * n ≤ m ∧ (m : ℝ) ≤ lam1 * n ∧
        (1 - q) * (mu p (JnO n)).toReal ≤ (mu p (JnO n ∩ GmO m ζ n)).toReal := by
  obtain ⟨ε, hε, hreg⟩ := ancestor_reg Shi Shi2 Sup MU MC B hB hind p hp0 hp
    (q := 1 / 2) (by norm_num)
  obtain ⟨m1, hm1⟩ := eventually_atTop.1 (hreg ε hε le_rfl)
  obtain ⟨N0, hUR⟩ := upper_regB Shi Shi2 Sup MU MC B hB hind p hp0 hp
  set N := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨cs, hcs, hUR'⟩ := hUR N (le_max_left _ _)
  obtain ⟨cu, hcu, a0, ha0, hu⟩ := u_lower (Bs B) (hB_s hB) (hind_s hind) p Shi hp0 hp
  refine ⟨1 / cs ^ 2, by positivity, fun {q ζ} hq0 hq1 hζ => ?_⟩
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  set A := ⌈2 * μ⌉₊ + 1
  have hA : 2 * μ ≤ A := by have := Nat.le_ceil (2 * μ); simp only [A]; push_cast; linarith
  set K1 := ε * ζ / (4 * √(2 * N) * cs)
  have hK1 : 0 < K1 := by positivity
  set Kq := q * cu * K1 ^ (2 * μ) / 8
  have hKq : 0 < Kq := by positivity
  -- choose `x`
  have hx1 : ∀ᶠ x : ℝ in atTop, x ^ A * Real.exp (-x) ≤ Kq :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero A).eventually (ge_mem_nhds hKq)
  have hx2 : ∀ᶠ x : ℝ in atTop, Real.exp (-x) < 1 / 4 := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    exact this
  have hx3 : ∀ᶠ x : ℝ in atTop, ζ ^ 2 / (cs * x) ^ 2 ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (2 * ζ / cs)] with x hx
    have h1 : 2 * ζ ≤ cs * x := by rwa [div_le_iff₀' hcs] at hx
    have h2 : 0 < cs * x := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx4 : ∀ᶠ x : ℝ in atTop, K1 / x < a0 := by
    filter_upwards [eventually_gt_atTop (K1 / a0)] with x hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    rw [div_lt_iff₀ hx0]
    rw [div_lt_iff₀ ha0] at hx
    linarith
  obtain ⟨x, hxa, hxb, hxc, hxd, hxe⟩ :=
    (hx1.and (hx2.and (hx3.and (hx4.and (eventually_ge_atTop (1 : ℝ)))))).exists
  have hx0 : 0 < x := by linarith
  set α := Real.exp (-x)
  have hα0 : 0 < α := Real.exp_pos _
  have hlogα : Real.log α⁻¹ = x := by simp [α, Real.log_inv, Real.log_exp]
  set ρx := 1 / (cs * x)
  set lam1 := ρx ^ 2 * ζ ^ 2
  set lam0 := lam1 / (2 * N)
  set gx := K1 / x
  have hgx0 : 0 < gx := by positivity
  have hlam1 : lam1 = ζ ^ 2 / (cs * x) ^ 2 := by
    simp only [lam1, ρx]
    try field_simp
    try ring
  have hlam1pos : 0 < lam1 := by positivity
  have hlam0pos : 0 < lam0 := by positivity
  have hgx : gx = ε * √lam0 / 4 := by
    have h2N : √(2 * (N : ℝ)) ≠ 0 := by positivity
    have : √lam0 = ζ / (cs * x * √(2 * N)) := by
      simp only [lam0, lam1, ρx]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_sq hζ.le]
      field_simp
    rw [this]; simp only [gx, K1]
    try field_simp
    try ring
  -- `ρ̂ = u(kk gx)/2 ≥ (cu/2) gx^{2μ}` and `α ≤ q ρ̂ / 4`
  have hu0 := hu gx hgx0 hxd
  set ρh := (nuZ P' (Bs B) p (K2 (kk gx))).toReal / 2
  have hρh : cu * gx ^ (2 * μ) / 2 ≤ ρh := by simp only [ρh]; linarith
  have hαρ : α ≤ q * ρh / 4 := by
    have h1 : α ≤ Kq * x ^ (-(A : ℝ)) := by
      have := hxa
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith [mul_comm (x ^ A) α]
    have h2 : x ^ (-(A : ℝ)) ≤ x ^ (-(2 * μ)) :=
      Real.rpow_le_rpow_of_exponent_le hxe (by linarith)
    have h3 : gx ^ (2 * μ) = K1 ^ (2 * μ) * x ^ (-(2 * μ)) := by
      simp only [gx]; rw [Real.div_rpow hK1.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
    calc α ≤ Kq * x ^ (-(A : ℝ)) := h1
      _ ≤ Kq * x ^ (-(2 * μ)) := mul_le_mul_of_nonneg_left h2 hKq.le
      _ = q / 4 * (cu * gx ^ (2 * μ) / 2) := by rw [h3]; simp only [Kq]; ring
      _ ≤ q * ρh / 4 := by nlinarith
  have hρhpos : 0 < ρh := lt_of_lt_of_le (by positivity) hρh
  -- the transfer
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (T1_upB B hB hind p hp (kk gx) (κ := gx) hgx0
    (η := ρh) hρhpos)
  -- choose `n₀`
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ lam1 * n / (2 * N) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < lam1 / (2 * N) by positivity)
    filter_upwards [this.eventually_ge_atTop 1] with n hn
    exact hn.trans_eq (by ring)
  have hn2 : ∀ᶠ n : ℕ in atTop, (m1 : ℝ) + 1 ≤ lam1 * n / N := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < lam1 / N by positivity)
    filter_upwards [this.eventually_ge_atTop ((m1 : ℝ) + 1)] with n hn
    exact hn.trans_eq (by ring)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hn1.and (hn2.and (eventually_ge_atTop (2 * L0 + 2))))
  have hlamC : lam1 ≤ 1 / cs ^ 2 * ζ ^ 2 := by
    rw [hlam1, div_le_iff₀ (by positivity)]
    have : cs ^ 2 ≤ (cs * x) ^ 2 := by
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      rw [mul_pow]
      calc cs ^ 2 = cs ^ 2 * 1 := by ring
        _ ≤ cs ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
    have h2 : 1 / cs ^ 2 * ζ ^ 2 * (cs * x) ^ 2 = ζ ^ 2 * ((cs * x) ^ 2 / cs ^ 2) := by
      field_simp
    rw [h2]
    have : 1 ≤ (cs * x) ^ 2 / cs ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg ζ]
  refine ⟨lam0, lam1, hlam0pos, div_le_self hlam1pos.le (by linarith),
    by rw [hlam1]; exact hxc, hlamC, n0, fun n hn => ?_⟩
  obtain ⟨hn1', hn2', hn3'⟩ := hn0 n hn
  have hnr : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  set n' := ⌊lam1 * n / N⌋₊
  have hn'1 : 1 ≤ n' := by
    have : (1 : ℝ) ≤ lam1 * n / N := by
      calc (1 : ℝ) ≤ lam1 * n / (2 * N) := hn1'
        _ ≤ lam1 * n / N := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact Nat.le_floor (by exact_mod_cast this)
  have hn'r : lam1 * n / N - 1 < n' := Nat.sub_one_lt_floor _
  have hn'le : (n' : ℝ) ≤ lam1 * n / N := Nat.floor_le (by positivity)
  obtain ⟨m, hm1', hm2', hmgood⟩ := hUR' α hα0 (by linarith) n' hn'1
  rw [hlogα] at hmgood
  have hmr1 : lam0 * n ≤ m := by
    have h1 : (n' : ℝ) ≤ m := by exact_mod_cast hm1'
    have h2 : lam0 * n = lam1 * n / N - lam1 * n / (2 * N) := by simp only [lam0]; field_simp; ring
    linarith
  have hmr2 : (m : ℝ) ≤ lam1 * n := by
    have h1 : (m : ℝ) ≤ N * n' := by exact_mod_cast hm2'
    have h2 : (N : ℝ) * n' ≤ N * (lam1 * n / N) := mul_le_mul_of_nonneg_left hn'le (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  refine ⟨m, hmr1, hmr2, ?_⟩
  have hl12 : lam1 ≤ 1 / 2 := by rw [hlam1]; exact hxc
  have hl1n : lam1 * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hl12 hnr.le
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hmm1 : m1 ≤ m := by
    have : (m1 : ℝ) ≤ n' := by linarith
    have : m1 ≤ n' := by exact_mod_cast this
    omega
  -- `Ĝ_m(cs x) ∩ {J > m} ⊆ G_m(ζ)`
  have hsub : JnO m ∩ GhatO m (cs * x) ⊆ GmO m ζ n := by
    rintro X ⟨hJ, hG⟩
    refine ⟨hJ, fun j hj => (hG j hj).trans ?_⟩
    have h1 : √(m : ℝ) ≤ √(lam1 * n) := Real.sqrt_le_sqrt hmr2
    have h2 : √(lam1 * n) = ρx * ζ * √(n : ℝ) := by
      rw [Real.sqrt_mul hlam1pos.le, show lam1 = (ρx * ζ) ^ 2 by simp only [lam1]; ring,
        Real.sqrt_sq (by positivity)]
    calc cs * x * √(m : ℝ) ≤ cs * x * (ρx * ζ * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
      _ = ζ * √(n : ℝ) := by simp only [ρx]; field_simp
  -- `P(J > m \ G) ≤ α P(J > m)`
  have hbadG : (mu p (JnO m \ GmO m ζ n)).toReal ≤ α * (mu p (JnO m)).toReal := by
    have h1 := PS.real_split (p := p) (JnO m) (GmO m ζ n) (measurableSet_GmO m ζ n)
    have h2 : (mu p (JnO m ∩ GhatO m (cs * x))).toReal ≤ (mu p (JnO m ∩ GmO m ζ n)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ⟨hX.1, hsub hX⟩)
    linarith
  -- `P(G ∩ E_m(ε)) ≥ P(J > m)/4`
  have hEm := hm1 m hmm1
  have hGE : 1 / 4 * (mu p (JnO m)).toReal ≤ (mu p (GmO m ζ n ∩ EnO m ε)).toReal := by
    have h1 := PS.real_split (p := p) (EnO m ε) (GmO m ζ n) (measurableSet_GmO m ζ n)
    have h2 : (mu p (EnO m ε \ GmO m ζ n)).toReal ≤ (mu p (JnO m \ GmO m ζ n)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.sdiff_subset_sdiff_left (EnO_sub_JnO m ε)))
    have h3 : (mu p (EnO m ε ∩ GmO m ζ n)).toReal = (mu p (GmO m ζ n ∩ EnO m ε)).toReal := by
      rw [Set.inter_comm]
    have hJm0 : 0 ≤ (mu p (JnO m)).toReal := ENNReal.toReal_nonneg
    have hαJ : α * (mu p (JnO m)).toReal ≤ 1 / 4 * (mu p (JnO m)).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) hJm0
    have hEm' : 1 / 2 * (mu p (JnO m)).toReal ≤ (mu p (EnO m ε)).toReal := by
      have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [← e]; exact hEm
    linarith
  -- the lower bound `P(J > n ∩ G) ≥ ρ̂ P(G ∩ E_m(ε))`
  set L := n - m
  have hL2 : (n : ℝ) / 2 ≤ L := by
    simp only [L]; rw [Nat.cast_sub hmn]
    linarith
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by
      have : ((2 * L0 + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn3'
      push_cast at this; linarith
    exact_mod_cast this
  have hTn := hL0 L hLL0
  have hL0' : (0 : ℝ) < L := by linarith
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0'
  set S : Set Reduced := {r | EfO m ε r}
  have hsum : ρh * (mu p (GmO m ζ n ∩ RSO m S)).toReal ≤
      1 * (mu p ((JnO n ∩ GmO m ζ n) ∩ RSO m S)).toReal := by
    refine sum_compareO m S ((measurableSet_JnO n).inter (measurableSet_GmO m ζ n))
      (measurableSet_GmO m ζ n) hρhpos.le zero_le_one fun r hr => ?_
    obtain ⟨hr0, hrO⟩ := hr
    set C := GmO m ζ n ∩ RrO m r
    have hC : DepOn (Finset.Icc 1 (m : ℤ)) C := fun X X' h => by
      simp only [C, Set.mem_inter_iff]; rw [depOn_GmO m ζ n X X' h, depOn_RrO m r X X' h]
    have hCr : ∀ X ∈ C, window X 1 (m : ℤ) = r := fun X hX => hX.2
    set a' := pt fun b => (cB r b : ℝ) / √(L : ℝ)
    have ha' : ∀ b, crd b a' * √((n - m : ℕ) : ℝ) = cB r b := fun b => by
      rw [crd_pt]; exact div_mul_cancel₀ _ hsL.ne'
    have hlow := lower_CO (p := p) hmn hC hCr hr0 a' ha' (δ := 0) (δ' := 0) (by simp)
    have hsub2 : LowWB L (kk gx + kk gx) 0 ⊆ LowWB L a' 0 := LowWB_mono fun b => by
      rw [crd_add_kk, crd_kk, crd_pt, le_div_iff₀ hsL]
      have hk : (gx + gx) * √(L : ℝ) ≤ ε * √(m : ℝ) := by
        rw [hgx]
        have : √lam0 * √(L : ℝ) ≤ 2 * √(m : ℝ) := by
          rw [← Real.sqrt_mul hlam0pos.le]
          have h4 : lam0 * L ≤ 4 * m := by
            have : (L : ℝ) ≤ n := by simp only [L]; rw [Nat.cast_sub hmn]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            have := mul_le_mul_of_nonneg_left this hlam0pos.le
            linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          calc √(lam0 * L) ≤ √(4 * m) := Real.sqrt_le_sqrt h4
            _ = 2 * √(m : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (ε * √lam0 / 4 + ε * √lam0 / 4) * √(L : ℝ) = ε / 2 * (√lam0 * √(L : ℝ)) := by ring
          _ ≤ ε / 2 * (2 * √(m : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = ε * √(m : ℝ) := by ring
      exact hk.trans (hrO b)
    have h1 : (mu p (LowWB L (kk gx + kk gx) 0)).toReal ≤ (mu p (LowWB L a' 0)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub2)
    have h2 : (mu p (EnO n 0 ∩ C)).toReal ≤ (mu p ((JnO n ∩ GmO m ζ n) ∩ RrO m r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hE, hG, hR⟩ =>
        ⟨⟨hE.1, hG⟩, hR⟩)
    have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
    have hρu : ρh ≤ (mu p (LowWB L (kk gx + kk gx) 0)).toReal := by simp only [ρh] at hTn ⊢; linarith
    rw [one_mul]
    calc ρh * (mu p (GmO m ζ n ∩ RrO m r)).toReal ≤ (mu p (LowWB L a' 0)).toReal * (mu p C).toReal :=
          mul_le_mul_of_nonneg_right (hρu.trans h1) hC0
      _ = (mu p C).toReal * (mu p (LowWB L a' 0)).toReal := by ring
      _ ≤ _ := hlow.trans h2
  have hRS : GmO m ζ n ∩ RSO m S = GmO m ζ n ∩ EnO m ε := by
    ext X; simp [RSO, S, EnO]
  rw [hRS, one_mul] at hsum
  have hJG : (mu p ((JnO n ∩ GmO m ζ n) ∩ RSO m S)).toReal ≤ (mu p (JnO n ∩ GmO m ζ n)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  -- Bayes
  have hJnO := PS.real_split (p := p) (JnO n) (GmO m ζ n) (measurableSet_GmO m ζ n)
  have hbadn : (mu p (JnO n \ GmO m ζ n)).toReal ≤ (mu p (JnO m \ GmO m ζ n)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.sdiff_subset_sdiff_left (JnO_sub hmn)))
  have hJm0 : 0 ≤ (mu p (JnO m)).toReal := ENNReal.toReal_nonneg
  have hk1 : ρh / 4 * (mu p (JnO m)).toReal ≤ (mu p (JnO n ∩ GmO m ζ n)).toReal := by
    have := mul_le_mul_of_nonneg_left hGE hρhpos.le
    linarith
  have hk2 : (mu p (JnO n \ GmO m ζ n)).toReal ≤ q * (mu p (JnO n ∩ GmO m ζ n)).toReal := by
    have h1 : α * (mu p (JnO m)).toReal ≤ q * (ρh / 4 * (mu p (JnO m)).toReal) := by
      have := mul_le_mul_of_nonneg_right hαρ hJm0
      linarith
    have h2 : q * (ρh / 4 * (mu p (JnO m)).toReal) ≤ q * (mu p (JnO n ∩ GmO m ζ n)).toReal :=
      mul_le_mul_of_nonneg_left hk1 hq0.le
    linarith
  have hG0 : 0 ≤ (mu p (JnO n ∩ GmO m ζ n)).toReal := ENNReal.toReal_nonneg
  have : (1 - q) * (mu p (JnO n)).toReal ≤ (1 - q) * ((1 + q) * (mu p (JnO n ∩ GmO m ζ n)).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hq2 : 0 ≤ q ^ 2 * (mu p (JnO n ∩ GmO m ζ n)).toReal := by positivity
  have e : (1 - q) * ((1 + q) * (mu p (JnO n ∩ GmO m ζ n)).toReal) =
      (mu p (JnO n ∩ GmO m ζ n)).toReal - q ^ 2 * (mu p (JnO n ∩ GmO m ζ n)).toReal := by ring
  linarith

end AO
end GMS
