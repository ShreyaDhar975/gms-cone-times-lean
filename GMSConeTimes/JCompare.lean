import GMSConeTimes.FReg

/-!
# §5.1: Lemma `prop-J-compare`

**Lemma `prop-J-compare`.** There is `c > 0` such that for every `N ≥ 2` and `η > 0`,
`P(J > Nn) ≥ (c N^{−μ} − η) P(J > n)` for all large `n`.

Proof as in the paper: by `prop-F-regularity`, `a_n(ε) ≥ 1/2` for some `ε > 0` and large `n`;
given a past `X(−n,−1)` with `≥ ε√n` orders of each type, `J > Nn` holds as soon as the future
word `X(−Nn, −n−1)` has at most `ε√n` burgers of each type (`compA`); by the transfer to
Brownian motion and Lemma `prop-bm-cone-asymp` this has probability `≳ (ε²/N)^μ`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma UpW_sub_LowW0 (L : ℕ) (a : ℝ × ℝ) : UpW L a ⊆ LowW L a 0 := fun X hX b =>
  ⟨hX b, by rw [zero_mul]; have := hX b; have : (0 : ℝ) ≤ cO (wL X L) b := Nat.cast_nonneg _
            linarith⟩

lemma K2_sub_Klow (g : ℝ × ℝ) {κ : ℝ} : K2 g ⊆ Klow g (-2 * κ) κ := fun γ hγ =>
  ⟨N2_le_zero (mem_K2.1 hγ), eN_ge fun b => by
    have := mem_K2.1 hγ tNeg (by simp [tNeg]) b
    linarith⟩

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

section imports

variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

include hB hind hp

/-- Lower transfer for `UpW`. -/
lemma T1_up (g : ℝ × ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (nuZ P' B p (K2 g)).toReal - η ≤ (mu p (UpW L (g + kk κ))).toReal := by
  have := nuZ_prob (p := p) B hB
  filter_upwards [T1 hp B hB hind g (-2 * κ) hκ hη] with L hL
  have h1 : (nuZ P' B p (K2 g)).toReal ≤ (nuZ P' B p (Klow g (-2 * κ) κ)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (K2_sub_Klow g))
  have h2 : (mu p (LowW L (g + kk κ) (-2 * κ))).toReal ≤ (mu p (UpW L (g + kk κ))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (LowW_sub_UpW _ _ _))
  linarith

omit hp in
/-- `u(kk a) ≥ c a^{2μ}` for small `a`, from Lemma `prop-bm-cone-asymp`. -/
lemma u_lower (Shi : Imported.Shimura43) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a < a0 →
      c * a ^ (2 * coneMu p) ≤ (nuZ P' B p (K2 (kk a))).toReal := by
  obtain ⟨c, hc, h⟩ := bm_cone_asymp Shi (Bs B) (hB_s hB) (hind_s hind) p hp0 hp
  obtain ⟨δ₀, hδ₀, hδ⟩ := h (c / 2) (by positivity)
  refine ⟨c / 2, by positivity, √δ₀, Real.sqrt_pos.2 hδ₀, fun a ha haδ => ?_⟩
  have ha2 : a ^ 2 < δ₀ := by
    have := (Real.lt_sqrt ha.le).1 haδ; linarith
  have h1 := hδ (a ^ 2) (by positivity) ha2
  rw [abs_lt] at h1
  have hpos : 0 < (a ^ 2) ^ (-coneMu p) := by positivity
  have hE : c / 2 * (a ^ 2) ^ coneMu p ≤ (P' (Edelta (Bs B) p (a ^ 2))).toReal := by
    have e : (a ^ 2) ^ (-coneMu p) * (a ^ 2) ^ coneMu p = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    have hq : (a ^ 2) ^ coneMu p * ((a ^ 2) ^ (-coneMu p) * (P' (Edelta (Bs B) p (a ^ 2))).toReal)
        = (P' (Edelta (Bs B) p (a ^ 2))).toReal := by
      rw [← mul_assoc, mul_comm ((a ^ 2) ^ coneMu p), e, one_mul]
    have hq2 : 0 < (a ^ 2) ^ coneMu p := by positivity
    have := mul_le_mul_of_nonneg_left (show c / 2 ≤ (a ^ 2) ^ (-coneMu p) *
      (P' (Edelta (Bs B) p (a ^ 2))).toReal by linarith) hq2.le
    rw [hq] at this
    linarith
  have hrp : (a ^ 2) ^ coneMu p = a ^ (2 * coneMu p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  rw [hrp] at hE
  refine hE.trans ?_
  rw [nuZ_apply B hB (isClosed_K2 _).measurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Zlimit_neg B hB p] with ω hω hE'
  refine mem_K2.2 fun t ht b => ?_
  have hmt : 0 ≤ -(t : ℝ) := by linarith
  set t' : Set.Icc (-1 : ℝ) 1 := ⟨-(t : ℝ), neg_mem⟩
  have h2 := hω t' hmt
  have ht' : (⟨-(t' : ℝ), neg_mem⟩ : Set.Icc (-1 : ℝ) 1) = t := by
    apply Subtype.ext; simp [t']
  rw [ht'] at h2
  have h3 := hE' t' hmt
  rw [Real.sqrt_sq ha.le] at h3
  rw [crd_kk, h2]
  cases b
  · show 0 ≤ a + (Zlimit (Bs B) p 1 ω t').2; linarith [h3.2]
  · show 0 ≤ a + (Zlimit (Bs B) p 1 ω t').1; linarith [h3.1]

/-- **Lemma `prop-J-compare`** (conditional on the imported results). -/
theorem J_compare (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (hp0 : 0 < (p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (c * (N : ℝ) ^ (-coneMu p) - η) * (mu p (Jn n)).toReal ≤ (mu p (Jn (N * n))).toReal := by
  obtain ⟨ε, hε, hreg⟩ := F_regularity Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
    (q := 1 / 2) (by norm_num)
  have hreg' := hreg ε hε le_rfl
  obtain ⟨cu, hcu, a0, ha0, hu⟩ := u_lower B hB hind p Shi hp0 hp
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
  -- `u(kk g0) ≥ cu e0^{2μ} N^{−μ}`
  have hu0 : cu * e0 ^ (2 * μ) * (N : ℝ) ^ (-μ) ≤ (nuZ P' B p (K2 (kk g0))).toReal := by
    set a := min g0 (a0 / 2)
    have ha : 0 < a := lt_min hg0 (by positivity)
    have h1 := hu a ha (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h2 : (nuZ P' B p (K2 (kk a))).toReal ≤ (nuZ P' B p (K2 (kk g0))).toReal :=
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
  -- transfer, along `L = (N − 1) n`
  have hT := T1_up B hB hind p hp (kk g0) (κ := g0) hg0 hη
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
  -- sum over pasts with `≥ ε√n` orders
  set S : Set Reduced := {r | r.burgers = [] ∧ ∀ b, ε * √(n : ℝ) ≤ cO r b}
  have hsum : ((nuZ P' B p (K2 (kk g0))).toReal - η) * (mu p (Set.univ ∩ RS n S)).toReal ≤
      1 * (mu p (Jn (N * n) ∩ RS n S)).toReal := by
    by_cases hpos : 0 ≤ (nuZ P' B p (K2 (kk g0))).toReal - η
    · refine sum_compare n S (measurableSet_Jn _) MeasurableSet.univ hpos zero_le_one
        fun r ⟨hr0, hrO⟩ => ?_
      rw [Set.univ_inter, one_mul]
      have hRr : ∀ X ∈ Rr n r, window X (-(n : ℤ)) (-1) = r := fun X hX => hX
      set a' := pt fun b => (cO r b : ℝ) / √(L : ℝ)
      have hsL0 : 0 < √(L : ℝ) := by rw [hsL]; positivity
      have ha' : ∀ b, crd b a' * √((N * n - n : ℕ) : ℝ) = cO r b := fun b => by
        rw [hL, crd_pt]; field_simp
      have hlow := lower_C (p := p) hNn (depOn_Rr n r) hRr hr0 a' ha' (δ := 0) (δ' := 0)
        (by simp)
      rw [hL] at hlow
      have hsub : UpW L (kk g0 + kk g0) ⊆ LowW L a' 0 := (UpW_mono fun b => by
        rw [crd_add_kk, crd_kk, crd_pt, le_div_iff₀ hsL0]
        have : (g0 + g0) * √(L : ℝ) = ε * √(n : ℝ) := by
          rw [hsL]; simp only [g0]; field_simp; ring
        rw [this]; exact hrO b).trans (UpW_sub_LowW0 L a')
      have h1 : (mu p (UpW L (kk g0 + kk g0))).toReal ≤ (mu p (LowW L a' 0)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      have h2 : (mu p (En (N * n) 0 ∩ Rr n r)).toReal ≤ (mu p (Jn (N * n) ∩ Rr n r)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.inter_subset_inter_left _ (En_sub_Jn _ 0)))
      have hC0 : 0 ≤ (mu p (Rr n r)).toReal := ENNReal.toReal_nonneg
      calc ((nuZ P' B p (K2 (kk g0))).toReal - η) * (mu p (Rr n r)).toReal
          ≤ (mu p (UpW L (kk g0 + kk g0))).toReal * (mu p (Rr n r)).toReal :=
            mul_le_mul_of_nonneg_right hn hC0
        _ ≤ (mu p (LowW L a' 0)).toReal * (mu p (Rr n r)).toReal :=
            mul_le_mul_of_nonneg_right h1 hC0
        _ = (mu p (Rr n r)).toReal * (mu p (LowW L a' 0)).toReal := by ring
        _ ≤ _ := hlow.trans h2
    · push Not at hpos
      have : 0 ≤ (mu p (Jn (N * n) ∩ RS n S)).toReal := ENNReal.toReal_nonneg
      nlinarith [ENNReal.toReal_nonneg (a := mu p (Set.univ ∩ RS n S))]
  have hRS : Set.univ ∩ RS n S = En n ε := by
    ext X; simp [RS, S, En, Ef]
  rw [hRS, one_mul] at hsum
  have hJ : (mu p (Jn (N * n) ∩ RS n S)).toReal ≤ (mu p (Jn (N * n))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hEn' : 1 / 2 * (mu p (Jn n)).toReal ≤ (mu p (En n ε)).toReal := by
    have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [← this]; exact hEn
  have hJ0 : 0 ≤ (mu p (Jn n)).toReal := ENNReal.toReal_nonneg
  -- combine
  by_cases hneg : cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η ≤ 0
  · calc (cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η) * (mu p (Jn n)).toReal ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hJ0
      _ ≤ _ := ENNReal.toReal_nonneg
  · push Not at hneg
    have hk : cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η ≤
        1 / 2 * ((nuZ P' B p (K2 (kk g0))).toReal - η) := by linarith
    calc (cu * e0 ^ (2 * μ) / 2 * (N : ℝ) ^ (-μ) - η) * (mu p (Jn n)).toReal
        ≤ 1 / 2 * ((nuZ P' B p (K2 (kk g0))).toReal - η) * (mu p (Jn n)).toReal :=
          mul_le_mul_of_nonneg_right hk hJ0
      _ = ((nuZ P' B p (K2 (kk g0))).toReal - η) * (1 / 2 * (mu p (Jn n)).toReal) := by ring
      _ ≤ ((nuZ P' B p (K2 (kk g0))).toReal - η) * (mu p (En n ε)).toReal :=
          mul_le_mul_of_nonneg_left hEn' (by linarith)
      _ ≤ _ := hsum.trans hJ

end imports

end PS
end GMS
