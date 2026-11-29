import GMSConeTimes.NBThm

/-!
# §6.1 preliminaries for Proposition `prop-J-reg-var`

* `no_burger_conv_cont`: Theorem `thm-no-burger-conv` for every bounded *continuous* test
  function (from the Lipschitz case by the portmanteau theorem of Mathlib,
  `tendsto_iff_forall_lipschitz_integral_tendsto`).
* `mono_shift`: a bounded monotone continuous function on `ℝ` has a uniform modulus.
* `Hq ν a = ν(K2 a)` (probability that `a + Z` stays in the closed quadrant on `[−1,0]`):
  `Hq_diff` (bound by the one-dimensional `Gb`), continuity, uniform shift modulus, clipping.
* `u_upper`: `ν(K2(a,a)) ≤ C a^{2μ}` for small `a` (Lemma `prop-bm-cone-asymp`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-! ### Convergence for bounded continuous test functions -/

lemma measurable_negZn (n : ℕ) : Measurable fun X : Seq => negHalf (ZnPath n X 1) :=
  continuous_negHalf.measurable.comp (measurable_ZnPath n)

/-- The conditional law of `Zⁿ|_{[−1,0]}` given `J'_n`. -/
def condLaw (p : unitInterval) (n : ℕ) : Measure PathT :=
  ((mu p)[|Jp n]).map (fun X => negHalf (ZnPath n X 1))

lemma integral_condLaw (p : unitInterval) (n : ℕ) (f : PathT →ᵇ ℝ) :
    ∫ γ, f γ ∂(condLaw p n) =
      (∫ X in Jp n, f (negHalf (ZnPath n X 1)) ∂(mu p)) / (mu p (Jp n)).toReal := by
  rw [condLaw, integral_map (measurable_negZn n).aemeasurable f.continuous.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]

/-- **Theorem `thm-no-burger-conv` for bounded continuous test functions.** -/
theorem no_burger_conv_cont (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧ ∀ F : PathT →ᵇ ℝ,
      Tendsto (fun n : ℕ => (∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) /
          (mu p (Jp n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  obtain ⟨Mhat, hMp, hconv⟩ := no_burger_conv Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  refine ⟨Mhat, hMp, ?_⟩
  have hconv' : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p)) /
        (mu p (Jp n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := fun F hF => hconv F hF
  -- eventually `P(J'_n) ≠ 0`
  have hone := hconv' (BoundedContinuousFunction.const PathT 1) (LipschitzWith.const' 1)
  have hpos : ∀ᶠ n : ℕ in atTop, mu p (Jp n) ≠ 0 := by
    have h1 : (1 / 2 : ℝ) < ∫ γ, (BoundedContinuousFunction.const PathT (1 : ℝ)) γ ∂Mhat := by
      simp; norm_num
    filter_upwards [hone.eventually (lt_mem_nhds h1)] with n hn h0
    simp [h0] at hn
    norm_num at hn
  -- the sequence of probability measures
  set νn : ℕ → Measure PathT := fun n => if mu p (Jp n) ≠ 0 then condLaw p n else Mhat
  have hνn : ∀ n, IsProbabilityMeasure (νn n) := fun n => by
    by_cases h : mu p (Jp n) ≠ 0
    · simp only [νn, if_pos h]
      have := cond_isProbabilityMeasure (μ := mu p) h
      exact (Measure.isProbabilityMeasure_map_iff (measurable_negZn n).aemeasurable).2
        inferInstance
    · simp only [νn, if_neg h]; exact hMp
  set μs : ℕ → ProbabilityMeasure PathT := fun n => (⟨νn n, hνn n⟩ : ProbabilityMeasure PathT)
  have hμs : ∀ n, mu p (Jp n) ≠ 0 → (μs n : Measure PathT) = condLaw p n := fun n h => by
    show νn n = condLaw p n
    simp only [νn, if_pos h]
  set M0 : ProbabilityMeasure PathT := ⟨Mhat, hMp⟩
  have hT : Tendsto μs atTop (𝓝 M0) := by
    refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 ?_
    intro f ⟨C, hC⟩ ⟨K, hK⟩
    set F : PathT →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hK.continuous⟩ C hC
    set k : ℝ := (K : ℝ) + 1
    have hk : 0 < k := by positivity
    set G : PathT →ᵇ ℝ := k⁻¹ • F
    have hG : LipschitzWith 1 G := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, NNReal.coe_one, one_mul]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk)]
      have h1 := hK.dist_le_mul x y
      rw [Real.dist_eq] at h1
      rw [inv_mul_le_iff₀ hk]
      nlinarith [dist_nonneg (x := x) (y := y)]
    have hlim := (hconv' G hG).const_mul k
    have hGint : ∀ ρ : Measure PathT, ∫ γ, G γ ∂ρ = k⁻¹ * ∫ γ, f γ ∂ρ := fun ρ => by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, F,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact integral_const_mul _ _
    rw [hGint, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hpos] with n hn
    have : ∫ X in Jp n, G (negHalf (ZnPath n X 1)) ∂(mu p) =
        k⁻¹ * ∫ X in Jp n, F (negHalf (ZnPath n X 1)) ∂(mu p) := by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _
    rw [hμs n hn, show (∫ ω, f ω ∂(condLaw p n)) = ∫ ω, F ω ∂(condLaw p n) from rfl,
      integral_condLaw p n F, this, mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  intro F
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hT) F
  refine h.congr' ?_
  filter_upwards [hpos] with n hn
  rw [hμs n hn, integral_condLaw]

/-! ### Monotone continuous functions -/

lemma mono_shift {f : ℝ → ℝ} (hf : Monotone f) (hc : Continuous f) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ f x) (hhi : ∀ x, f x ≤ hi) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x d : ℝ, 0 ≤ d → d ≤ δ → f (x + d) - f x ≤ ε := by
  have hA : BddAbove (Set.range f) := ⟨hi, by rintro _ ⟨x, rfl⟩; exact hhi x⟩
  have hB : BddBelow (Set.range f) := ⟨lo, by rintro _ ⟨x, rfl⟩; exact hlo x⟩
  have t1 := tendsto_atTop_ciSup hf hA
  have t2 := tendsto_atBot_ciInf hf hB
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (t1.eventually (lt_mem_nhds (show (⨆ x, f x) - ε < ⨆ x, f x by linarith)))
  obtain ⟨R2, hR2⟩ := eventually_atBot.1
    (t2.eventually (gt_mem_nhds (show (⨅ x, f x) < (⨅ x, f x) + ε by linarith)))
  obtain ⟨δ0, hδ0, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := R2 - 1) (b := R1 + 1)).uniformContinuousOn_of_continuous
      hc.continuousOn) ε hε
  refine ⟨min (δ0 / 2) 1, by positivity, fun x d hd0 hd => ?_⟩
  have hdδ : d < δ0 := lt_of_le_of_lt (hd.trans (min_le_left _ _)) (by linarith)
  have hd1 : d ≤ 1 := hd.trans (min_le_right _ _)
  by_cases h1 : R1 ≤ x
  · have := hR1 x h1
    have := le_ciSup hA (x + d)
    linarith
  by_cases h2 : x + d ≤ R2
  · have := hR2 (x + d) h2
    have := ciInf_le hB x
    linarith
  push Not at h1 h2
  have hx : x ∈ Set.Icc (R2 - 1) (R1 + 1) := ⟨by linarith, by linarith⟩
  have hxd : x + d ∈ Set.Icc (R2 - 1) (R1 + 1) := ⟨by linarith, by linarith⟩
  have h3 := hu (x + d) hxd x hx (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at h3
  linarith [le_abs_self (f (x + d) - f x)]

/-! ### The stay probability `Hq` -/

section Hq

variable (ν : Measure PathT) [IsProbabilityMeasure ν]

/-- `G_b(c) = ν(K^b_c)`. -/
def Gb (b : Burger) (c : ℝ) : ℝ := (ν (Kc b c)).toReal

/-- `H(a) = ν(K2 a)`. -/
def Hq (a : ℝ × ℝ) : ℝ := (ν (K2 a)).toReal

lemma real_le_one (s : Set PathT) : (ν s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma Gb_mono (b : Burger) : Monotone (Gb ν b) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Kc_mono b h))

lemma Gb_nonneg (b : Burger) (c : ℝ) : 0 ≤ Gb ν b c := ENNReal.toReal_nonneg

lemma Gb_le_one (b : Burger) (c : ℝ) : Gb ν b c ≤ 1 := real_le_one ν _

lemma Hq_nonneg (a : ℝ × ℝ) : 0 ≤ Hq ν a := ENNReal.toReal_nonneg

lemma Hq_le_one (a : ℝ × ℝ) : Hq ν a ≤ 1 := real_le_one ν _

lemma Hq_mono {a a' : ℝ × ℝ} (h : ∀ b, crd b a ≤ crd b a') : Hq ν a ≤ Hq ν a' :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (K2_mono h))

lemma real_diff_Kc (b : Burger) (x y : ℝ) :
    (ν (Kc b x \ Kc b y)).toReal ≤ |Gb ν b x - Gb ν b y| := by
  rcases le_or_gt x y with h | h
  · rw [Set.diff_eq_empty.2 (Kc_mono b h)]; simp
  · have hs : Kc b y ⊆ Kc b x := Kc_mono b h.le
    have := measureReal_diff hs (μ := ν) (isClosed_Kc b y).measurableSet
    simp only [measureReal_def] at this
    rw [this]
    exact le_abs_self _

lemma Hq_diff (a a' : ℝ × ℝ) : Hq ν a ≤ Hq ν a' +
    |Gb ν .H (crd .H a) - Gb ν .H (crd .H a')| + |Gb ν .C (crd .C a) - Gb ν .C (crd .C a')| := by
  have hsub : K2 a ⊆ K2 a' ∪ (Kc .H (crd .H a) \ Kc .H (crd .H a')) ∪
      (Kc .C (crd .C a) \ Kc .C (crd .C a')) := by
    intro γ ⟨h1, h2⟩
    by_cases g1 : γ ∈ Kc .H (crd .H a')
    · by_cases g2 : γ ∈ Kc .C (crd .C a')
      · exact Or.inl (Or.inl ⟨g1, g2⟩)
      · exact Or.inr ⟨h2, g2⟩
    · exact Or.inl (Or.inr ⟨h1, g1⟩)
  have h0 := measureReal_mono hsub (μ := ν)
  have h1 := measureReal_union_le (μ := ν) (K2 a' ∪ (Kc .H (crd .H a) \ Kc .H (crd .H a')))
    (Kc .C (crd .C a) \ Kc .C (crd .C a'))
  have h2 := measureReal_union_le (μ := ν) (K2 a') (Kc .H (crd .H a) \ Kc .H (crd .H a'))
  simp only [measureReal_def] at h0 h1 h2
  have e1 := real_diff_Kc ν .H (crd .H a) (crd .H a')
  have e2 := real_diff_Kc ν .C (crd .C a) (crd .C a')
  unfold Hq
  linarith

lemma Hq_cont (hG : ∀ b, Continuous (Gb ν b)) : Continuous (Hq ν) := by
  rw [continuous_iff_continuousAt]
  intro a
  have h1 : ∀ b, Tendsto (fun a' : ℝ × ℝ => |Gb ν b (crd b a') - Gb ν b (crd b a)|) (𝓝 a)
      (𝓝 0) := fun b => by
    have hc : Continuous fun a' : ℝ × ℝ => crd b a' := (crdC b).continuous
    have := ((((hG b).comp hc).tendsto a).sub_const (Gb ν b (crd b a))).abs
    simpa [Function.comp_def] using this
  have hg := (h1 .H).add (h1 .C)
  rw [add_zero] at hg
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a' => ?_) hg
  rw [Real.norm_eq_abs, abs_le]
  have d1 := Hq_diff ν a a'
  have d2 := Hq_diff ν a' a
  rw [abs_sub_comm (Gb ν .H (crd .H a)), abs_sub_comm (Gb ν .C (crd .C a))] at d1
  constructor <;> linarith

lemma Hq_shift (hG : ∀ b, Continuous (Gb ν b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a : ℝ × ℝ) (d : ℝ), 0 ≤ d → d ≤ δ → Hq ν (a + kk d) ≤ Hq ν a + ε := by
  have hm := fun b => mono_shift (Gb_mono ν b) (hG b) (Gb_nonneg ν b) (Gb_le_one ν b)
    (half_pos hε)
  obtain ⟨δ1, hδ1, h1⟩ := hm .H
  obtain ⟨δ2, hδ2, h2⟩ := hm .C
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun a d hd0 hd => ?_⟩
  have d1 := Hq_diff ν (a + kk d) a
  rw [crd_add_kk, crd_add_kk] at d1
  have g1 := h1 (crd .H a) d hd0 (hd.trans (min_le_left _ _))
  have g2 := h2 (crd .C a) d hd0 (hd.trans (min_le_right _ _))
  have m1 := Gb_mono ν .H (show crd .H a ≤ crd .H a + d by linarith)
  have m2 := Gb_mono ν .C (show crd .C a ≤ crd .C a + d by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at d1
  linarith

lemma Gb_tail {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∀ b, 1 - ε ≤ Gb ν b A := by
  have hU : ∀ b, Tendsto (fun n : ℕ => Gb ν b n) atTop (𝓝 1) := fun b => by
    have hmono : Monotone fun n : ℕ => Kc b n := fun i j h => Kc_mono b (by exact_mod_cast h)
    have h := tendsto_measure_iUnion_atTop (μ := ν) hmono
    have hun : (⋃ n : ℕ, Kc b n) = Set.univ := by
      refine Set.eq_univ_of_forall fun γ => Set.mem_iUnion.2 ⟨⌈‖γ‖⌉₊, fun t _ => ?_⟩
      have h1 := crd_le_norm b (γ t)
      have h2 := ContinuousMap.norm_coe_le_norm γ t
      have h3 := Nat.le_ceil ‖γ‖
      have := (abs_le.1 h1).1
      linarith
    rw [hun, measure_univ] at h
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    simpa [Gb, Function.comp_def] using this
  have ev := ((hU .H).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).and
    ((hU .C).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop 1))
  obtain ⟨⟨hH, hC⟩, hN1⟩ := hN N le_rfl
  refine ⟨N, by exact_mod_cast hN1, fun b => ?_⟩
  cases b
  · exact hC.le
  · exact hH.le

lemma Hq_clip (A : ℝ) (a g : ℝ × ℝ) (hg : ∀ b, crd b g = min (crd b a) A) :
    Hq ν a ≤ Hq ν g + (1 - Gb ν .H A) + (1 - Gb ν .C A) := by
  have d := Hq_diff ν a g
  have hb : ∀ b, |Gb ν b (crd b a) - Gb ν b (crd b g)| ≤ 1 - Gb ν b A := fun b => by
    rw [hg b]
    rcases le_total (crd b a) A with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; linarith [Gb_le_one ν b A]
    · rw [min_eq_right h, abs_of_nonneg (by linarith [Gb_mono ν b h])]
      linarith [Gb_le_one ν b (crd b a)]
  linarith [hb .H, hb .C]

end Hq

/-! ### Upper bound from Lemma `prop-bm-cone-asymp` -/

/-- `ν(K2(a,a)) ≤ C a^{2μ}` for small `a`. -/
lemma u_upper (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (Shi : Imported.Shimura43) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a < a0 →
      (nuZ P' B p (K2 (kk a))).toReal ≤ C * a ^ (2 * coneMu p) := by
  obtain ⟨c, hc, h⟩ := bm_cone_asymp Shi (Bs B) (hB_s hB) (hind_s hind) p hp0 hp
  obtain ⟨δ₀, hδ₀, hδ⟩ := h 1 one_pos
  refine ⟨c + 1, by positivity, √δ₀, Real.sqrt_pos.2 hδ₀, fun a ha haδ => ?_⟩
  have ha2 : a ^ 2 < δ₀ := by
    have := (Real.lt_sqrt ha.le).1 haδ; linarith
  have h1 := hδ (a ^ 2) (by positivity) ha2
  rw [abs_lt] at h1
  have hq2 : 0 < (a ^ 2) ^ coneMu p := by positivity
  have hE : (P' (Edelta (Bs B) p (a ^ 2))).toReal ≤ (c + 1) * (a ^ 2) ^ coneMu p := by
    have e : (a ^ 2) ^ (-coneMu p) * (a ^ 2) ^ coneMu p = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    have hq : (a ^ 2) ^ coneMu p * ((a ^ 2) ^ (-coneMu p) * (P' (Edelta (Bs B) p (a ^ 2))).toReal)
        = (P' (Edelta (Bs B) p (a ^ 2))).toReal := by
      rw [← mul_assoc, mul_comm ((a ^ 2) ^ coneMu p), e, one_mul]
    have := mul_le_mul_of_nonneg_left (show (a ^ 2) ^ (-coneMu p) *
      (P' (Edelta (Bs B) p (a ^ 2))).toReal ≤ c + 1 by linarith) hq2.le
    rw [hq] at this
    linarith
  have hrp : (a ^ 2) ^ coneMu p = a ^ (2 * coneMu p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  rw [hrp] at hE
  refine le_trans ?_ hE
  rw [nuZ_apply B hB (isClosed_K2 _).measurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Zlimit_neg B hB p] with ω hω hK
  intro t ht
  have hK' := mem_K2.1 hK
  set t' : Set.Icc (-1 : ℝ) 1 := ⟨-(t : ℝ), neg_mem⟩
  have ht' : (t' : ℝ) ≤ 0 := by simp only [t']; linarith
  have h2 := hω t ht
  rw [Real.sqrt_sq ha.le]
  have hH := hK' t' ht' .H
  have hC := hK' t' ht' .C
  rw [crd_kk, h2] at hH hC
  simp only [crd] at hH hC
  exact ⟨by linarith, by linarith⟩

end PS
end GMS
