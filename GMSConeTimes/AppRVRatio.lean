import GMSConeTimes.AppRVPre
import GMSConeTimes.RVRatio

/-!
# Appendix A: the ratio estimate for the analogue of Proposition `prop-J-reg-var`

`ratio_keyB`: with `T_s(γ) = ν(K2(s·γ(−1)))` for `ν` the law of `Z(Bs B)` and `g(s) = ∫ T_s dM̂`,
for `0 < s₁ ≤ s₂` and `η > 0`, for all large `n` and every `L ≥ 1` with `s₁ ≤ √n/√L ≤ s₂`,
`(g(s₁) − η) P(I > n) ≤ P(I > n + L) ≤ (g(s₂) + η) P(I > n)`.

Proof as for `ratio_key`, reading forward: the near word `X(1,n)` (law given `I > n` from
`no_order_conv_cont`) and the independent far word `X(n+1, n+L)`; cells of
`a = (#burgers of X(1,n))/√L`; `lower_cellO`, `upper_cellO`; the transfers `T1_upB`, `T2B'`; and
the endpoint is exact (`endpointO`), so no few-`F` condition is needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 4000000 in
/-- **The ratio estimate.** -/
theorem ratio_keyB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (hG : ∀ b, Continuous (Gb (nuZ P' (Bs B) p) b))
    (Mhat : Measure PathT) [IsProbabilityMeasure Mhat]
    (hconv : ∀ F : PathT →ᵇ ℝ, Tendsto (fun n : ℕ => (∫ X in JnO n,
      F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)))
    {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → s1 ≤ √(n : ℝ) / √(L : ℝ) → √(n : ℝ) / √(L : ℝ) ≤ s2 →
      (∫ γ, Tfun (nuZ P' (Bs B) p) hG s1 γ ∂Mhat - η) * (mu p (JnO n)).toReal ≤
          (mu p (JnO (n + L))).toReal ∧
        (mu p (JnO (n + L))).toReal ≤
          (∫ γ, Tfun (nuZ P' (Bs B) p) hG s2 γ ∂Mhat + η) * (mu p (JnO n)).toReal := by
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  set T := Tfun ν hG
  have hs2 : 0 < s2 := hs1.trans_le hs12
  -- constants
  set ε1 := η / 8
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨δ1, hδ1, hsh⟩ := Hq_shift ν hG (ε := ε1) (by positivity)
  set τ := η / 16
  have hτ : 0 < τ := by positivity
  obtain ⟨A0, hA0, hGA0⟩ := Gb_tail ν hτ
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := tail_boundO (p := p)
  set A1 := max A0 (max 1 (Real.log (C₁ / τ) / C₂))
  have hA1 : 0 < A1 := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _))
  set h := δ1 / 3
  have hh : 0 < h := by positivity
  set d := δ1 / 3
  have hd : 0 < d := by positivity
  set K := ⌈A1 / h⌉₊
  set A := (K : ℝ) * h
  have hAA1 : A1 ≤ A := by
    have := Nat.le_ceil (A1 / h)
    have := (div_le_iff₀ hh).1 this
    simp only [A]; linarith
  have hA : 0 < A := hA1.trans_le hAA1
  have hGA : ∀ b, 1 - Gb ν b A ≤ τ := fun b => by
    have := Gb_mono ν b (show A0 ≤ A from (le_max_left _ _).trans hAA1)
    linarith [hGA0 b]
  have htailA : ∀ L : ℕ, 1 ≤ L → (mu p (TailEO L A)).toReal ≤ τ := fun L hL => by
    refine (htail A hA L hL).trans ?_
    have h1 : Real.log (C₁ / τ) / C₂ ≤ A :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hAA1
    have h2 : Real.log (C₁ / τ) ≤ C₂ * A := by rw [div_le_iff₀ hC₂] at h1; linarith
    have h3 : Real.exp (-C₂ * A) ≤ τ / C₁ := by
      rw [show -C₂ * A = -(C₂ * A) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
        (by positivity), inv_div]
      calc C₁ / τ = Real.exp (Real.log (C₁ / τ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (C₂ * A) := Real.exp_le_exp.2 h2
    calc C₁ * Real.exp (-C₂ * A) ≤ C₁ * (τ / C₁) := mul_le_mul_of_nonneg_left h3 hC₁.le
      _ = τ := by field_simp
  set σ := η / 16
  have hσ : 0 < σ := by positivity
  set cells := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  set gv : ℕ × ℕ → ℝ × ℝ := fun c => vecB fun b => (sel c b : ℝ) * h
  have crd_gv : ∀ c b, crd b (gv c) = (sel c b : ℝ) * h := fun c b => crd_vecB _ b
  -- transfers at the finitely many cell corners
  have E3 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells,
      Hq ν (gv c - kk d) - σ ≤ (mu p (LowWB L (gv c) 0)).toReal := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    filter_upwards [T1_upB B hB hind p hp (gv c - kk d) (κ := d) hd (η := σ) hσ] with L hL
    rwa [sub_add_cancel] at hL
  have E4 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells,
      (mu p (UpWB L (gv c + kk (h + d)))).toReal ≤ Hq ν (gv c + kk (h + d) + kk d) + σ := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    exact T2B' (p := p) hp B hB hind (gv c + kk (h + d)) hd hσ
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 (E3.and E4)
  have hc1 := (hconv (T s1)).eventually (lt_mem_nhds (show ∫ γ, T s1 γ ∂Mhat - η / 4 <
    ∫ γ, T s1 γ ∂Mhat by linarith))
  have hc2 := (hconv (T s2)).eventually (gt_mem_nhds (show ∫ γ, T s2 γ ∂Mhat <
    ∫ γ, T s2 γ ∂Mhat + η / 4 by linarith))
  have hbig : ∀ᶠ n : ℕ in atTop, s2 ^ 2 * (L1 + 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hc1, hc2, hbig, eventually_ge_atTop 1] with n hc1n hc2n hbn hn1
  intro L hL hsL1 hsL2
  -- basic quantities
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hLL1 : L1 ≤ L := by
    have h1 : √(n : ℝ) ≤ s2 * √(L : ℝ) := by rwa [div_le_iff₀ hsL] at hsL2
    have h2 : (n : ℝ) ≤ s2 ^ 2 * L := by
      have := pow_le_pow_left₀ hsn.le h1 2
      rwa [Real.sq_sqrt hn0.le, mul_pow, Real.sq_sqrt hL0.le] at this
    have h3 : s2 ^ 2 * (L1 + 1) ≤ s2 ^ 2 * L := hbn.trans h2
    have h4 : ((L1 : ℝ) + 1) ≤ L := le_of_mul_le_mul_left h3 (by positivity)
    have : (L1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨E3n, E4n⟩ := hL1 L hLL1
  have hP : 0 < (mu p (JnO n)).toReal := by
    obtain ⟨cX, hcX, hX⟩ := X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp 1 one_pos
    exact lt_of_lt_of_le (by positivity) (hX n hn1)
  set P := (mu p (JnO n)).toReal
  -- the integrals of `T` against the past
  have hT1 : (∫ γ, T s1 γ ∂Mhat - η / 4) * P ≤ ∫ X in JnO n, T s1 (negHalf (refl (ZnPath n X 1))) ∂(mu p) := by
    have := hc1n.le
    rwa [le_div_iff₀ hP] at this
  have hT2 : ∫ X in JnO n, T s2 (negHalf (refl (ZnPath n X 1))) ∂(mu p) ≤ (∫ γ, T s2 γ ∂Mhat + η / 4) * P := by
    have := hc2n.le
    rwa [div_le_iff₀ hP] at this
  -- the cell index
  set av : Seq → Burger → ℝ := fun X b => (cB (window X 1 (n : ℤ)) b : ℝ) / √(L : ℝ)
  have hav0 : ∀ X b, 0 ≤ av X b := fun X b => by positivity
  set ψ : Reduced → ℕ × ℕ := fun r => (cidx K h ((cB r .H : ℝ) / √(L : ℝ)),
    cidx K h ((cB r .C : ℝ) / √(L : ℝ)))
  set idx : Seq → ℕ × ℕ := fun X => ψ (window X 1 (n : ℤ))
  have hsel : ∀ X b, (sel (idx X) b) = cidx K h (av X b) := fun X b => by cases b <;> rfl
  have hidxm : ∀ c, MeasurableSet (idx ⁻¹' {c}) := fun c =>
    (depOn_window_funO ψ n {c}).measurableSet
  have hcov : ∀ X, idx X ∈ cells := fun X => Finset.mem_product.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (cidx_le _ _ _)),
      Finset.mem_range.2 (Nat.lt_succ_of_le (cidx_le _ _ _))⟩
  have hJdep : DepOn (Finset.Icc (1 : ℤ) n) (JnO n) :=
    depOn_window (a := 1) (b := (n : ℤ)) (fun r => r.orders = [])
  have hdep_inter : ∀ {A' B' : Set Seq}, DepOn (Finset.Icc (1 : ℤ) n) A' →
      DepOn (Finset.Icc (1 : ℤ) n) B' → DepOn (Finset.Icc (1 : ℤ) n) (A' ∩ B') :=
    fun hA' hB' X X' hXX => by
      simp only [Set.mem_inter_iff]; rw [hA' X X' hXX, hB' X X' hXX]
  -- the clipped point and cell facts
  set acl : Seq → ℝ × ℝ := fun X => vecB fun b => min (av X b) A
  set aX : Seq → ℝ × ℝ := fun X => vecB (av X)
  have crd_acl : ∀ X b, crd b (acl X) = min (av X b) A := fun X b => crd_vecB _ b
  have crd_aX : ∀ X b, crd b (aX X) = av X b := fun X b => crd_vecB _ b
  have hgv_le : ∀ X b, crd b (gv (idx X)) ≤ av X b := fun X b => by
    rw [crd_gv, hsel]; exact cidx_low hh (hav0 X b)
  have hgv_le_A : ∀ X b, crd b (gv (idx X)) ≤ A := fun X b => by
    rw [crd_gv, hsel]
    have : (cidx K h (av X b) : ℝ) ≤ K := by exact_mod_cast cidx_le _ _ _
    exact mul_le_mul_of_nonneg_right this hh.le
  have hcell_hi : ∀ X b, min (av X b) A ≤ crd b (gv (idx X)) + h := fun X b => by
    rw [crd_gv, hsel]
    rcases lt_or_eq_of_le (cidx_le K h (av X b)) with hlt | heq
    · have := cidx_high hh hlt
      exact (min_le_left _ _).trans (by linarith)
    · rw [heq]; exact (min_le_right _ _).trans (by simp only [A]; linarith)
  -- H at the clipped point
  have hHclip : ∀ X, Hq ν (aX X) ≤ Hq ν (acl X) + 2 * τ := fun X => by
    have := Hq_clip ν A (aX X) (acl X) (fun b => by rw [crd_acl, crd_aX])
    linarith [hGA .H, hGA .C]
  -- the endpoint
  have hend : ∀ X, (∀ k, Y X k ≠ .flex) → X ∈ JnO n → ∀ b,
      av X b = √(n : ℝ) / √(L : ℝ) * crd b (refl (ZnPath n X 1) tNeg) ∧
      0 ≤ crd b (refl (ZnPath n X 1) tNeg) := fun X hX hJ b => by
    have e1 := endpointO hn1 hX hJ b
    have e0 : 0 ≤ crd b (refl (ZnPath n X 1) tNeg) := by
      have : (0 : ℝ) ≤ cB (window X 1 (n : ℤ)) b := Nat.cast_nonneg _
      nlinarith
    refine ⟨?_, e0⟩
    simp only [av]
    rw [div_mul_eq_mul_div, e1]
  have hTZ : ∀ s X, T s (negHalf (refl (ZnPath n X 1))) =
      Hq ν (s • refl (ZnPath n X 1) tNeg) := fun s X => by
    rw [Tfun_apply, negHalf_tNeg]
  -- measurability / integrability
  have hmT : ∀ s, Measurable fun X => T s (negHalf (refl (ZnPath n X 1))) := fun s =>
    (T s).continuous.measurable.comp (measurable_negZnR n)
  have hiT : ∀ s, Integrable (fun X => T s (negHalf (refl (ZnPath n X 1)))) (mu p) := fun s =>
    Integrable.of_bound (C := ‖T s‖) (hmT s).aestronglyMeasurable
      (Eventually.of_forall fun X => (T s).norm_coe_le_norm _)
  have hJm := measurableSet_JnO n
  constructor
  · ---------------- lower bound ----------------
    set φL : ℕ × ℕ → ℝ := fun c => Hq ν (gv c - kk d) - σ
    have hmφ : Measurable fun X => φL (idx X) := measurable_window_fun (fun r => φL (ψ r)) _ _
    have hiφ : Integrable (fun X => φL (idx X)) (mu p) := by
      refine Integrable.of_bound (C := 1 + σ) hmφ.aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Hq_nonneg ν (gv (idx X) - kk d), Hq_le_one ν (gv (idx X) - kk d)]
    have h1 : ∫ X in JnO n, φL (idx X) ∂(mu p) ≤ (mu p (JnO n ∩ JnO (n + L))).toReal := by
      rw [integral_cells (mu p) cells idx hJm hidxm (fun X _ => hcov X) φL,
        sum_cells (mu p) cells idx hJm hidxm (fun X _ => hcov X) (measurableSet_JnO _)]
      refine Finset.sum_le_sum fun c hc => ?_
      set S := JnO n ∩ idx ⁻¹' {c}
      have hSdep : DepOn (Finset.Icc (1 : ℤ) n) S := hdep_inter hJdep (depOn_window_funO ψ n {c})
      have hlc := lower_cellO (p := p) (L := L) hSdep Set.inter_subset_left (g := gv c)
        (fun X hX b => by
          have hXc : idx X = c := hX.2
          have := hgv_le X b
          rw [hXc] at this
          simp only [av] at this
          rwa [le_div_iff₀ hsL] at this)
      have hS0 : 0 ≤ (mu p S).toReal := ENNReal.toReal_nonneg
      calc φL c * (mu p S).toReal ≤ (mu p (LowWB L (gv c) 0)).toReal * (mu p S).toReal :=
            mul_le_mul_of_nonneg_right (by simp only [φL]; linarith [E3n c hc]) hS0
        _ ≤ _ := by rw [mul_comm]; exact hlc
    have h2 : ∀ᵐ X ∂(mu p), X ∈ JnO n → T s1 (negHalf (refl (ZnPath n X 1))) -
        (2 * ε1 + 2 * τ + σ) ≤ φL (idx X) := by
      filter_upwards [ae_noflex p] with X hX hJ
      rw [hTZ]
      have i1 : Hq ν (s1 • refl (ZnPath n X 1) tNeg) ≤ Hq ν (aX X + kk d) := by
        refine Hq_mono ν fun b => ?_
        obtain ⟨e2, e0⟩ := hend X hX hJ b
        rw [KR.crd_smul, crd_add_kk, crd_aX]
        have := mul_le_mul_of_nonneg_right hsL1 e0
        linarith
      have i2 := hsh (aX X) d hd.le (by simp only [d]; linarith)
      have i3 : Hq ν (acl X) ≤ Hq ν (gv (idx X) - kk d + kk (h + d)) := by
        refine Hq_mono ν fun b => ?_
        rw [crd_acl, crd_add_kk, crd_sub_kk]
        linarith [hcell_hi X b]
      have i4 := hsh (gv (idx X) - kk d) (h + d) (by positivity) (by simp only [h, d]; linarith)
      have i5 := hHclip X
      simp only [φL]
      linarith
    have h3 : ∫ X in JnO n, (T s1 (negHalf (refl (ZnPath n X 1))) - (2 * ε1 + 2 * τ + σ)) ∂(mu p) ≤
        ∫ X in JnO n, φL (idx X) ∂(mu p) :=
      setIntegral_mono_on_ae ((hiT s1).sub (integrable_const _)).integrableOn
        hiφ.integrableOn hJm h2
    have h4 : ∫ X in JnO n, (T s1 (negHalf (refl (ZnPath n X 1))) - (2 * ε1 + 2 * τ + σ)) ∂(mu p) =
        ∫ X in JnO n, T s1 (negHalf (refl (ZnPath n X 1))) ∂(mu p) - (2 * ε1 + 2 * τ + σ) * P := by
      have e2 := integral_sub (μ := (mu p).restrict (JnO n)) (hiT s1).integrableOn
        (integrable_const (2 * ε1 + 2 * τ + σ)).integrableOn
      try simp only at e2
      rw [e2, setIntegral_const, smul_eq_mul]
      simp only [measureReal_def, P]
      ring
    have h5 : (mu p (JnO n ∩ JnO (n + L))).toReal ≤ (mu p (JnO (n + L))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
    have hηs : 2 * ε1 + 2 * τ + σ + η / 4 ≤ η := by
      simp only [ε1, τ, σ]; linarith
    nlinarith
  · ---------------- upper bound ----------------
    set φU : ℕ × ℕ → ℝ := fun c => Hq ν (gv c + kk (h + d) + kk d) + σ + τ
    have hmφ : Measurable fun X => φU (idx X) := measurable_window_fun (fun r => φU (ψ r)) _ _
    have hiφ : Integrable (fun X => φU (idx X)) (mu p) := by
      refine Integrable.of_bound (C := 1 + σ + τ) hmφ.aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Hq_nonneg ν (gv (idx X) + kk (h + d) + kk d),
        Hq_le_one ν (gv (idx X) + kk (h + d) + kk d)]
    have h0 : (mu p (JnO (n + L))).toReal ≤ (mu p (JnO n ∩ JnO (n + L))).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ⟨?_, hX⟩)
      exact JnO_sub (by omega) hX
    have h1 : (mu p (JnO n ∩ JnO (n + L))).toReal ≤ ∫ X in JnO n, φU (idx X) ∂(mu p) := by
      rw [integral_cells (mu p) cells idx hJm hidxm (fun X _ => hcov X) φU,
        sum_cells (mu p) cells idx hJm hidxm (fun X _ => hcov X) (measurableSet_JnO _)]
      refine Finset.sum_le_sum fun c hc => ?_
      set S := JnO n ∩ idx ⁻¹' {c}
      have hSdep : DepOn (Finset.Icc (1 : ℤ) n) S := hdep_inter hJdep (depOn_window_funO ψ n {c})
      have huc := upper_cellO (p := p) (L := L) hSdep (u := gv c + kk (h + d)) (A := A)
        (fun X hX b => by
          have hXc : idx X = c := hX.2
          rw [crd_add_kk, ← hXc]
          rcases lt_or_eq_of_le (cidx_le K h (av X b)) with hlt | heq
          · left
            have hhi := cidx_high hh hlt
            rw [crd_gv, hsel]
            have : av X b ≤ (cidx K h (av X b) : ℝ) * h + (h + d) := by linarith
            simp only [av] at this
            rw [div_le_iff₀ hsL] at this
            exact this
          · right
            rw [crd_gv, hsel, heq]
            simp only [A]; linarith)
      have hS0 : 0 ≤ (mu p S).toReal := ENNReal.toReal_nonneg
      calc (mu p (S ∩ JnO (n + L))).toReal ≤ (mu p S).toReal *
            ((mu p (UpWB L (gv c + kk (h + d)))).toReal + (mu p (TailEO L A)).toReal) := huc
        _ ≤ (mu p S).toReal * φU c := by
            refine mul_le_mul_of_nonneg_left ?_ hS0
            simp only [φU]; linarith [E4n c hc, htailA L hL]
        _ = φU c * (mu p S).toReal := mul_comm _ _
    have h2 : ∀ᵐ X ∂(mu p), X ∈ JnO n → φU (idx X) ≤
        T s2 (negHalf (refl (ZnPath n X 1))) + (ε1 + σ + τ) := by
      filter_upwards [ae_noflex p] with X hX hJ
      rw [hTZ]
      have i1 : Hq ν (gv (idx X) + kk (h + d) + kk d) ≤ Hq ν (acl X + kk (h + 2 * d)) := by
        refine Hq_mono ν fun b => ?_
        rw [crd_add_kk, crd_add_kk, crd_add_kk, crd_acl]
        have := hgv_le X b
        have := hgv_le_A X b
        have : crd b (gv (idx X)) ≤ min (av X b) A := le_min (by assumption) (by assumption)
        linarith
      have i2 := hsh (acl X) (h + 2 * d) (by positivity) (by simp only [h, d]; linarith)
      have i3 : Hq ν (acl X) ≤ Hq ν (s2 • refl (ZnPath n X 1) tNeg) := by
        refine Hq_mono ν fun b => ?_
        obtain ⟨e1, e0⟩ := hend X hX hJ b
        rw [crd_acl, KR.crd_smul]
        have := mul_le_mul_of_nonneg_right hsL2 e0
        exact (min_le_left _ _).trans (by linarith)
      simp only [φU]
      linarith
    have h3 : ∫ X in JnO n, φU (idx X) ∂(mu p) ≤
        ∫ X in JnO n, (T s2 (negHalf (refl (ZnPath n X 1))) + (ε1 + σ + τ)) ∂(mu p) :=
      setIntegral_mono_on_ae hiφ.integrableOn ((hiT s2).add (integrable_const _)).integrableOn
        hJm h2
    have h4 : ∫ X in JnO n, (T s2 (negHalf (refl (ZnPath n X 1))) + (ε1 + σ + τ)) ∂(mu p) =
        ∫ X in JnO n, T s2 (negHalf (refl (ZnPath n X 1))) ∂(mu p) + (ε1 + σ + τ) * P := by
      have e1 := integral_add (μ := (mu p).restrict (JnO n)) (hiT s2).integrableOn
        (integrable_const (ε1 + σ + τ)).integrableOn
      try simp only at e1
      rw [e1, setIntegral_const, smul_eq_mul]
      simp only [measureReal_def, P]
      ring
    have hηs : ε1 + σ + τ + η / 4 ≤ η := by simp only [ε1, τ, σ]; linarith
    nlinarith

end AO
end GMS
