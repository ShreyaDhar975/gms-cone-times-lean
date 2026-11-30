import GMSConeTimes.CondNear

/-!
# Corollary `prop-cone-limit-no-burger`, item (1) in law

**`cond_conv_law`.** For `T ≥ 0` and every bounded `1`-Lipschitz `F` on `C([−T, T], ℝ²)` (applied to
paths restricted to `[−T, 0]`, `RcT`),
`E[F(Zⁿ) | Jp n] → ∫ E[F(Zhat γ Z)] dM̂(γ)`,
where `Z` is the correlated Brownian motion of a Sheffield coupling `C0` and `M̂` is the meander law.
That is, the conditional law of `Zⁿ|_{(−∞,0]}` given `Jp n` converges to the law of `Ẑ`.

Proof (§6, `prop-cone-limit-no-burger`; the paper's `D̂^n_ζ` with `ζ = 1`):
* `glue_split`: `Zⁿ` on `[−T,0]` is `glueC` of its restriction to `[−1,0]` and of the far path
  `Zⁿ[τ_{−n}X]`, a function of `X_{≤ −n}`;
* `near_flat_close` and `cond_few_F`: the restriction to `[−1,0]` is within `2 N_F/√n = o(1)` of the
  path `nearF` of the window letters, in conditional probability;
* `freeze`: given the window letters, the far word is independent with law `μ_p`;
* `coupling_err`: the far path converges in law (in a Sheffield coupling, uniformly over the
  `1`-Lipschitz family `w ↦ F(glueC(γ, w))`);
* `IsMeanderLaw` (Theorem `thm-no-burger-conv`) for the Lipschitz function
  `γ ↦ E[F(glueC(γ, Z))]`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {T : ℝ} (hT : 0 ≤ T)

/-! ### The functional `Φ(γ, w) = F(glueC(γ, w))` -/

lemma dist_glueC_le (γ γ' : PathT) (w w' : C(Icc (-T) T, ℝ × ℝ)) :
    dist (glueC hT (γ, w)) (glueC hT (γ', w')) ≤ dist γ γ' + dist w w' := by
  refine (ContinuousMap.dist_le (add_nonneg dist_nonneg dist_nonneg)).2 fun t => ?_
  have e1 : glueC hT (γ, w) t = γ (cl1 T t) + w (cl2 hT t) := rfl
  have e2 : glueC hT (γ', w') t = γ' (cl1 T t) + w' (cl2 hT t) := rfl
  rw [e1, e2]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (ContinuousMap.dist_apply_le_dist _)
    (ContinuousMap.dist_apply_le_dist _))

lemma dist_RcT_le (γ γ' : C(Icc (-T) T, ℝ × ℝ)) : dist (RcT hT γ) (RcT hT γ') ≤ dist γ γ' := by
  refine (ContinuousMap.dist_le dist_nonneg).2 fun t => ?_
  have e1 : RcT hT γ t = γ (negClamp hT t) := rfl
  have e2 : RcT hT γ' t = γ' (negClamp hT t) := rfl
  rw [e1, e2]
  exact ContinuousMap.dist_apply_le_dist _

/-- `Φ(γ, w) = F(RcT(glueC(γ, w)))`. -/
def PhiF (F : C(Icc (-T) T, ℝ × ℝ) →ᵇ ℝ) (γ : PathT) (w : C(Icc (-T) T, ℝ × ℝ)) : ℝ :=
  F (RcT hT (glueC hT (γ, w)))

variable (F : C(Icc (-T) T, ℝ × ℝ) →ᵇ ℝ)

lemma continuous_PhiF : Continuous fun q : PathT × C(Icc (-T) T, ℝ × ℝ) => PhiF hT F q.1 q.2 :=
  F.continuous.comp ((ContinuousMap.continuous_precomp _).comp (continuous_glueC hT))

lemma abs_PhiF_le (γ : PathT) (w : C(Icc (-T) T, ℝ × ℝ)) : |PhiF hT F γ w| ≤ ‖F‖ := by
  have := F.norm_coe_le_norm (RcT hT (glueC hT (γ, w)))
  rwa [Real.norm_eq_abs] at this

lemma PhiF_lip (hF : LipschitzWith 1 F) (γ γ' : PathT) (w w' : C(Icc (-T) T, ℝ × ℝ)) :
    |PhiF hT F γ w - PhiF hT F γ' w'| ≤ dist γ γ' + dist w w' := by
  have := hF.dist_le_mul (RcT hT (glueC hT (γ, w))) (RcT hT (glueC hT (γ', w')))
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
  exact this.trans ((dist_RcT_le hT _ _).trans (dist_glueC_le hT _ _ _ _))

lemma PhiF_close (hF : LipschitzWith 1 F) (γ γ' : PathT) (w w' : C(Icc (-T) T, ℝ × ℝ)) :
    |PhiF hT F γ w - PhiF hT F γ' w'| ≤ min (2 * ‖F‖) (dist γ γ' + dist w w') := by
  refine le_min ?_ (PhiF_lip hT F hF γ γ' w w')
  have := abs_sub (PhiF hT F γ w) (PhiF hT F γ' w')
  linarith [abs_PhiF_le hT F γ w, abs_PhiF_le hT F γ' w']

/-- `Φ(γ, ·)` depends only on the path at negative times. -/
lemma PhiF_congr {γ : PathT} {w w' : C(Icc (-T) T, ℝ × ℝ)}
    (h : ∀ s : Icc (-T) T, (s : ℝ) ≤ 0 → w s = w' s) : PhiF hT F γ w = PhiF hT F γ w' := by
  unfold PhiF
  congr 2
  ext1 t
  simp only [glueC, ContinuousMap.add_apply, ContinuousMap.comp_apply]
  congr 1
  refine h _ ?_
  simp only [cl2, ContinuousMap.coe_mk, Set.coe_projIcc]
  exact max_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))

variable {β : Type*} [MeasurableSpace β]

/-- `γ ↦ E[Φ(γ, W)]` is `1`-Lipschitz and bounded by `‖F‖`. -/
lemma integral_PhiF_lip (hF : LipschitzWith 1 F) (ν : Measure β) [IsProbabilityMeasure ν]
    {W : β → C(Icc (-T) T, ℝ × ℝ)} (hW : AEMeasurable W ν) (γ γ' : PathT) :
    |(∫ b, PhiF hT F γ (W b) ∂ν) - ∫ b, PhiF hT F γ' (W b) ∂ν| ≤ min (2 * ‖F‖) (dist γ γ') := by
  have hm : ∀ γ : PathT, AEStronglyMeasurable (fun b => PhiF hT F γ (W b)) ν := fun γ =>
    ((continuous_PhiF hT F).comp (continuous_const.prodMk continuous_id)).measurable
      |>.comp_aemeasurable hW |>.aestronglyMeasurable
  have hi : ∀ γ : PathT, Integrable (fun b => PhiF hT F γ (W b)) ν := fun γ =>
    Integrable.of_bound (hm γ) ‖F‖ (Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact abs_PhiF_le hT F _ _)
  rw [← integral_sub (hi γ) (hi γ')]
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ b, |PhiF hT F γ (W b) - PhiF hT F γ' (W b)| ∂ν ≤ ∫ _b, min (2 * ‖F‖) (dist γ γ') ∂ν :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (Eventually.of_forall fun b => by
        have := PhiF_close hT F hF γ γ' (W b) (W b)
        rwa [dist_self, add_zero] at this)
  rwa [integral_const, probReal_univ, one_smul] at this

lemma abs_integral_PhiF_le (ν : Measure β) [IsProbabilityMeasure ν] (W : β → C(Icc (-T) T, ℝ × ℝ))
    (γ : PathT) : |∫ b, PhiF hT F γ (W b) ∂ν| ≤ ‖F‖ := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := ‖F‖)
    (f := fun b => PhiF hT F γ (W b)) (Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact abs_PhiF_le hT F _ _)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

/-- The limit functional `γ ↦ E[Φ(γ, Z)]` as a bounded `1`-Lipschitz function. -/
def hBCF (hF : LipschitzWith 1 F) (ν : Measure β) [IsProbabilityMeasure ν]
    {W : β → C(Icc (-T) T, ℝ × ℝ)} (hW : AEMeasurable W ν) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => ∫ b, PhiF hT F γ (W b) ∂ν, (LipschitzWith.of_dist_le_mul fun γ γ' => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (integral_PhiF_lip hT F hF ν hW γ γ').trans (min_le_right _ _)).continuous⟩
    (2 * ‖F‖) fun γ γ' => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      exact (integral_PhiF_lip hT F hF ν hW γ γ').trans (min_le_left _ _)

lemma hBCF_apply (hF : LipschitzWith 1 F) (ν : Measure β) [IsProbabilityMeasure ν]
    {W : β → C(Icc (-T) T, ℝ × ℝ)} (hW : AEMeasurable W ν) (γ : PathT) :
    hBCF hT F hF ν hW γ = ∫ b, PhiF hT F γ (W b) ∂ν := rfl

lemma hBCF_lip (hF : LipschitzWith 1 F) (ν : Measure β) [IsProbabilityMeasure ν]
    {W : β → C(Icc (-T) T, ℝ × ℝ)} (hW : AEMeasurable W ν) : LipschitzWith 1 (hBCF hT F hF ν hW) :=
  LipschitzWith.of_dist_le_mul fun γ γ' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hBCF_apply, hBCF_apply]
    exact (integral_PhiF_lip hT F hF ν hW γ γ').trans (min_le_right _ _)

/-! ### The far path depends only on the far past -/

lemma Zfull_congr_nonpos {n : ℕ} (hn : 1 ≤ n) {Y Y' : Seq} (h : ∀ i ≤ 0, Y i = Y' i) {s : ℝ}
    (hs : s ≤ 0) : Zfull n Y s = Zfull n Y' s := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [Zfull_eq_lin hn, Zfull_eq_lin hn]
  congr 2
  exact linInterp_congr (fun k hk => Aint_congr h hk) (by nlinarith)

/-- The far path `Zⁿ[τ_{−n} X]`. -/
def farP (n : ℕ) (T : ℝ) (X : Seq) : C(Icc (-T) T, ℝ × ℝ) := ZnPath n (tr (-(n : ℤ)) X) T

lemma measurable_farP (n : ℕ) (T : ℝ) : Measurable (farP n T) :=
  (measurable_ZnPath_T n T).comp (measurable_tr _)

lemma PhiF_farP_congr {n : ℕ} (hn : 1 ≤ n) (γ : PathT) {X X' : Seq}
    (h : ∀ i ≤ -(n : ℤ), X i = X' i) : PhiF hT F γ (farP n T X) = PhiF hT F γ (farP n T X') := by
  refine PhiF_congr hT F fun s hs => ?_
  simp only [farP]
  rw [Zfull_eq, Zfull_eq]
  exact Zfull_congr_nonpos hn (fun i hi => by simp only [tr]; exact h _ (by omega)) hs

/-! ### Freezing the window letters -/

theorem freeze (p : unitInterval) {n : ℕ} {α : Type*} (U : Seq → α)
    (hU : ∀ X X', (∀ i ∈ Finset.Icc (1 - (n : ℤ)) 0, X i = X' i) → U X = U X')
    (Φ : α → Seq → ℝ) (hΦm : ∀ a, Measurable (Φ a))
    (hΦdep : ∀ a X X', (∀ i ≤ -(n : ℤ), X i = X' i) → Φ a X = Φ a X') {K : ℝ}
    (hΦb : ∀ a X, |Φ a X| ≤ K) {C : Set Seq} (hC : DepOn (Finset.Icc (1 - (n : ℤ)) 0) C)
    (hm1 : Measurable fun X => Φ (U X) X) (hm2 : Measurable fun X => ∫ X', Φ (U X) X' ∂mu p) :
    ∫ X in C, Φ (U X) X ∂mu p = ∫ X in C, (∫ X', Φ (U X) X' ∂mu p) ∂mu p := by
  classical
  set T' := Finset.Icc (1 - (n : ℤ)) 0
  set cell : (T' → Sym) → Set Seq := fun w => C ∩ {X | ∀ i : T', X i = w i}
  have hcelldep : ∀ w, DepOn T' (cell w) := fun w X X' h => by
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hC X X' h]
    exact and_congr_right fun _ => forall_congr' fun i => by rw [h i i.2]
  have hcellm : ∀ w, MeasurableSet (cell w) := fun w => (hcelldep w).measurableSet
  have hcover : (⋃ w, cell w) = C := by
    ext X
    simp only [Set.mem_iUnion, cell, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨fun i => X i, h, fun _ => rfl⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint cell) := fun w w' hne => by
    refine Set.disjoint_left.2 fun X h1 h2 => hne (funext fun i => ?_)
    rw [← h1.2 i, h2.2 i]
  have hb2 : ∀ X, |∫ X', Φ (U X) X' ∂mu p| ≤ K := fun X => by
    have := norm_integral_le_of_norm_le_const (μ := mu p) (C := K)
      (f := fun X' => Φ (U X) X') (Eventually.of_forall fun X' => by
        rw [Real.norm_eq_abs]; exact hΦb _ _)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have hint1 : ∀ w, IntegrableOn (fun X => Φ (U X) X) (cell w) (mu p) := fun w =>
    (Integrable.of_bound hm1.aestronglyMeasurable K (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact hΦb _ _)).integrableOn
  have hint2 : ∀ w, IntegrableOn (fun X => ∫ X', Φ (U X) X' ∂mu p) (cell w) (mu p) := fun w =>
    (Integrable.of_bound hm2.aestronglyMeasurable K (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact hb2 X)).integrableOn
  rw [← hcover, integral_iUnion_fintype hcellm hdisj hint1,
    integral_iUnion_fintype hcellm hdisj hint2]
  refine Finset.sum_congr rfl fun w _ => ?_
  set Xw : Seq := fun i => if h : i ∈ T' then w ⟨i, h⟩ else .flex
  have hUw : ∀ X ∈ cell w, U X = U Xw := fun X hX => hU X Xw fun i hi => by
    show X i = (if h : i ∈ T' then w ⟨i, h⟩ else .flex)
    rw [dif_pos hi]; exact hX.2 ⟨i, hi⟩
  rw [setIntegral_congr_fun (hcellm w) (f := fun X => Φ (U X) X) (g := fun X => Φ (U Xw) X)
      (fun X hX => by simp only [hUw X hX]),
    setIntegral_congr_fun (hcellm w) (f := fun X => ∫ X', Φ (U X) X' ∂mu p)
      (g := fun _ => ∫ X', Φ (U Xw) X' ∂mu p) (fun X hX => by simp only [hUw X hX])]
  rw [integral_indep_past p (-(n : ℤ)) (T := T') (fun i hi => by
      simp only [T', Finset.mem_Icc] at hi; omega) (hcelldep w) (hΦm _) (hΦdep _),
    setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]

/-! ### The conditional few-`F` estimate -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma Jp_lower (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-coneMu p - 1) ≤ (mu p (Jp n)).toReal := by
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp 1 one_pos
  refine ⟨cX, hcX, fun n hn => ?_⟩
  have h1 : (mu p (Jp n)).toReal = (mu p (Jn n)).toReal := by
    rw [Jp_eq, measure_tr_eq p 1 (measurableSet_Jn n)]
  rw [h1]; exact hX n hn

/-- The bad event `N_F(X(1−n, 0)) > n^ν`. -/
def badF (n : ℕ) (ν : ℝ) : Set Seq := {X | (n : ℝ) ^ ν < (cF (window X (1 - n) 0) : ℝ)}

lemma measurableSet_badF (n : ℕ) (ν : ℝ) : MeasurableSet (badF n ν) :=
  (depOn_window (a := 1 - n) (b := 0) (fun r => (n : ℝ) ^ ν < (cF r : ℝ))).measurableSet

theorem cond_few_F (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ν < 1 / 2 ∧ Tendsto (fun n : ℕ => (mu p (badF n ν)).toReal /
      (mu p (Jp n)).toReal) atTop (𝓝 0) := by
  set ν := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hν0 : 0 ≤ ν := by have := coneMu'_nonneg (p := (p : ℝ)); simp only [ν]; linarith
  have hν : ν < 1 / 2 := by simp only [ν]; linarith
  have hνμ : coneMu' p < ν := by simp only [ν]; linarith
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  set k := ⌈μ⌉₊ + 2
  have hk : μ + 2 ≤ k := by
    have := Nat.le_ceil μ; simp only [k]; push_cast; linarith
  obtain ⟨Cf, hCf⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hνμ k
  obtain ⟨c, hc, hJ⟩ := Jp_lower Shi Shi2 B hB hind p hp0 hp
  refine ⟨ν, hν0, hν, ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n4, hn4⟩ := eventually_atTop.1 (poly_small (|Cf|) c hc hμ one_pos hk (η := η / 2)
    (by positivity))
  refine ⟨max n4 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hJn := hJ n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hJpos : 0 < (mu p (Jp n)).toReal := lt_of_lt_of_le (by positivity) hJn
  have hbad : (mu p (badF n ν)).toReal ≤ |Cf| * (n : ℝ) ^ (-(k : ℝ)) := by
    have e := measure_window_shift (p := p) (fun r => (n : ℝ) ^ ν < (cF r : ℝ)) 1 n (-(n : ℤ))
    rw [show (1 : ℤ) + -(n : ℤ) = 1 - n by ring, show (n : ℤ) + -(n : ℤ) = 0 by ring] at e
    have h1 : mu p (badF n ν) ≤ ENNReal.ofReal (Cf * (n : ℝ) ^ (-(k : ℝ))) := by
      refine le_trans ?_ (hCf n hn1)
      rw [show badF n ν = {X | (n : ℝ) ^ ν < (cF (window X (1 - n) 0) : ℝ)} from rfl, e]
      exact measure_mono fun X hX => ⟨n, le_rfl, hX.le⟩
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    refine h2.trans (max_le ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_abs_self Cf) (by positivity)
  have h4 := hn4 n (le_of_max_le_left hn)
  rw [div_one] at h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hJpos]
  have : η / 2 * (c * (n : ℝ) ^ (-μ - 1)) ≤ η / 2 * (mu p (Jp n)).toReal :=
    mul_le_mul_of_nonneg_left hJn (by positivity)
  nlinarith

/-! ### The far path in a Sheffield coupling -/

lemma coupling_err {p : unitInterval} (C0 : Coupling p) (T : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n => ∫ ω, min K (dist (ZnPath n (C0.Xs n ω) T) (Zlimit C0.B p T ω)) ∂C0.P)
      atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂C0.P := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact (aemeasurable_const.min (continuous_dist.measurable.comp_aemeasurable
      (((measurable_ZnPath_T n T).comp (C0.hXm n)).aemeasurable.prodMk
        (FS.aemeasurable_ZlimitT C0.B C0.hB p T)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min hK dist_nonneg)]; exact min_le_left _ _
  · filter_upwards [C0.hconv, ae_Zlimit_eq_ZB C0.B C0.hB p] with ω hω hω1
    have hd : Tendsto (fun n => dist (ZnPath n (C0.Xs n ω) T) (Zlimit C0.B p T ω)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hω) (Icc (-T) T) isCompact_Icc
      rw [Metric.tendstoUniformlyOn_iff] at hU
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hU (ε / 2) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun t => ?_)
        (by linarith : ε / 2 < ε)
      rw [Zfull_eq, hω1, dist_comm]
      exact (hN n hn t t.2).le
    have := (tendsto_const_nhds (x := K)).min hd
    rwa [min_eq_right hK] at this

/-! ### Convergence in law -/

lemma integral_cond_eq (p : unitInterval) (n : ℕ) (f : Seq → ℝ) :
    ∫ X, f X ∂(mu p)[|Jp n] = (∫ X in Jp n, f X ∂mu p) / (mu p (Jp n)).toReal := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]

lemma aemeasurable_match (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i :=
  ae_flex_match p

set_option maxHeartbeats 4000000 in
/-- **Item (1) of Corollary `prop-cone-limit-no-burger`, in law.** -/
theorem cond_conv_law (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (C0 : Coupling p) {Mhat : Measure PathT}
    (hM : IsMeanderLaw p Mhat) {T : ℝ} (hT : 0 ≤ T) (F : C(Icc (-T) T, ℝ × ℝ) →ᵇ ℝ)
    (hF : LipschitzWith 1 F) :
    Tendsto (fun n => ∫ X, F (RcT hT (ZnPath n X T)) ∂(mu p)[|Jp n]) atTop
      (𝓝 (∫ γ, (∫ ω, F (RcT hT (glueC hT (γ, Zlimit C0.B p T ω))) ∂C0.P) ∂Mhat)) := by
  have hZm := FS.aemeasurable_ZlimitT C0.B C0.hB p T
  set H := hBCF hT F hF C0.P hZm
  set L := ∫ γ, H γ ∂Mhat
  have hL : (∫ γ, (∫ ω, F (RcT hT (glueC hT (γ, Zlimit C0.B p T ω))) ∂C0.P) ∂Mhat) = L := rfl
  rw [hL]
  obtain ⟨ν, hν0, hν, hfew⟩ := cond_few_F Shi Shi2 C0.B C0.hB C0.hind p hp0 hp
  obtain ⟨c, hc, hJ⟩ := Jp_lower Shi Shi2 C0.B C0.hB C0.hind p hp0 hp
  have hR := hM.2 H (hBCF_lip hT F hF C0.P hZm)
  set K := 2 * ‖F‖
  have hK : 0 ≤ K := by positivity
  have he := coupling_err C0 T hK
  -- the error terms
  set en : ℕ → ℝ := fun n =>
    ∫ ω, min K (dist (ZnPath n (C0.Xs n ω) T) (Zlimit C0.B p T ω)) ∂C0.P
  set An : ℕ → ℝ := fun n => 2 * (n : ℝ) ^ ν / √(n : ℝ) +
    K * ((mu p (badF n ν)).toReal / (mu p (Jp n)).toReal)
  have hAn : Tendsto An atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ ν / √(n : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ν - 1 / 2)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := 1 / 2 - ν) (by linarith)).comp
          tendsto_natCast_atTop_atTop
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, neg_sub]
      have h3 := h2.const_mul 2
      rw [mul_zero] at h3
      refine h3.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      show 2 * (n : ℝ) ^ (ν - 1 / 2) = 2 * (n : ℝ) ^ ν / √(n : ℝ)
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn0]
    have := h1.add (hfew.const_mul K)
    rwa [mul_zero, add_zero] at this
  -- the main estimate
  have key : ∀ n : ℕ, 1 ≤ n → |(∫ X, F (RcT hT (ZnPath n X T)) ∂(mu p)[|Jp n]) - L| ≤
      2 * An n + en n + |(∫ X in Jp n, H (negHalf (ZnPath n X 1)) ∂mu p) /
        (mu p (Jp n)).toReal - L| := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hJn : 0 < (mu p (Jp n)).toReal := lt_of_lt_of_le (by positivity) (hJ n hn)
    set J := (mu p (Jp n)).toReal
    set near : Seq → PathT := fun X => negHalf (ZnPath n X 1)
    have hnearm : Measurable near :=
      continuous_negHalf.measurable.comp (measurable_ZnPath_T n 1)
    set U := nearF n
    have hUm : Measurable U := measurable_nearF n
    set far := farP n T
    have hfarm : Measurable far := measurable_farP n T
    have hPm : ∀ (u v : Seq → _), Measurable u → Measurable v →
        Measurable fun X => PhiF hT F (u X) (v X) := fun u v hu hv =>
      (continuous_PhiF hT F).measurable.comp (hu.prodMk hv)
    have hbdd : ∀ (f : Seq → ℝ) (C' : ℝ), Measurable f → (∀ X, |f X| ≤ C') →
        IntegrableOn f (Jp n) (mu p) := fun f C' hf hb =>
      (Integrable.of_bound hf.aestronglyMeasurable C' (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs]; exact hb X)).integrableOn
    -- `hn'(γ) = E[Φ(γ, Zⁿ)]` and `H(γ) = E[Φ(γ, Z)]`
    set hn' : PathT → ℝ := fun γ => ∫ X, PhiF hT F γ (ZnPath n X T) ∂mu p
    have hnm : Measurable fun X => hn' (U X) := by
      have : Continuous hn' := (LipschitzWith.of_dist_le_mul fun γ γ' => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact (integral_PhiF_lip hT F hF (mu p) (measurable_ZnPath_T n T).aemeasurable γ γ').trans
          (min_le_right _ _)).continuous
      exact this.measurable.comp hUm
    have hHm : Measurable fun X => H (U X) := H.continuous.measurable.comp hUm
    have hHm' : Measurable fun X => H (near X) := H.continuous.measurable.comp hnearm
    -- (a) glueing
    have hGn : ∀ X, F (RcT hT (ZnPath n X T)) = PhiF hT F (near X) (far X) := fun X => by
      simp only [PhiF, near, far, farP]; rw [glue_split hn X hT]
    rw [integral_cond_eq]
    simp only [hGn]
    -- (b) the near paths
    have hbm := measurableSet_badF n ν
    set c1 : ℝ := 2 * (n : ℝ) ^ ν / √(n : ℝ)
    have hc1 : 0 ≤ c1 := by positivity
    set g : Seq → ℝ := fun X => c1 + K * (badF n ν).indicator 1 X
    have hgm : Measurable g :=
      measurable_const.add ((measurable_one.indicator hbm).const_mul K)
    have hgb : ∀ X, |g X| ≤ c1 + K := fun X => by
      by_cases hb : X ∈ badF n ν
      · simp only [g, Set.indicator_of_mem hb, Pi.one_apply, mul_one]
        rw [abs_of_nonneg (by positivity)]
      · simp only [g, Set.indicator_of_notMem hb, mul_zero, add_zero]
        rw [abs_of_nonneg hc1]; linarith
    have hclose : ∀ᵐ X ∂(mu p), min K (dist (near X) (U X)) ≤ g X := by
      filter_upwards [aemeasurable_match p] with X hX
      have hd := near_flat_close hn hX
      by_cases hb : X ∈ badF n ν
      · simp only [g, Set.indicator_of_mem hb, Pi.one_apply, mul_one]
        linarith [min_le_left K (dist (near X) (U X))]
      · simp only [g, Set.indicator_of_notMem hb, mul_zero, add_zero]
        simp only [badF, Set.mem_ofPred_eq, not_lt] at hb
        refine (min_le_right _ _).trans (hd.trans ?_)
        simp only [c1]
        gcongr
    have hint_ind : ∫ X in Jp n, g X ∂mu p ≤ An n * J := by
      have hi2 : Integrable (fun X => K * (badF n ν).indicator 1 X) (mu p) :=
        Integrable.of_bound (((measurable_one.indicator hbm).const_mul K).aestronglyMeasurable) K
          (Eventually.of_forall fun X => by
            by_cases hb : X ∈ badF n ν
            · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one, Real.norm_eq_abs,
                abs_of_nonneg hK]
            · rw [Set.indicator_of_notMem hb, mul_zero, norm_zero]; exact hK)
      simp only [g]
      rw [integral_add (integrableOn_const (by simp)) hi2.integrableOn, setIntegral_const,
        integral_const_mul, setIntegral_indicator hbm]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      have hbJ : (mu p).real (Jp n ∩ badF n ν) ≤ (mu p (badF n ν)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
      rw [measureReal_def] at hbJ ⊢
      have e : An n * J = c1 * J + K * (mu p (badF n ν)).toReal := by
        have hJn' : (mu p (Jp n)).toReal ≠ 0 := hJn.ne'
        show (c1 + K * ((mu p (badF n ν)).toReal / (mu p (Jp n)).toReal)) * (mu p (Jp n)).toReal =
          c1 * (mu p (Jp n)).toReal + K * (mu p (badF n ν)).toReal
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hJn']
      rw [e, mul_comm (mu p (Jp n)).toReal]
      gcongr
      exact hbJ
    have hgint : IntegrableOn g (Jp n) (mu p) := hbdd g (c1 + K) hgm hgb
    -- (c) the estimates on `Jp n`
    have hHb : ∀ γ, |H γ| ≤ ‖F‖ := fun γ => abs_integral_PhiF_le hT F C0.P (Zlimit C0.B p T) γ
    have hnb : ∀ γ, |hn' γ| ≤ ‖F‖ := fun γ =>
      abs_integral_PhiF_le hT F (mu p) (fun X' => ZnPath n X' T) γ
    have hI12 : |(∫ X in Jp n, PhiF hT F (near X) (far X) ∂mu p) -
        ∫ X in Jp n, PhiF hT F (U X) (far X) ∂mu p| ≤ An n * J := by
      rw [← integral_sub (hbdd _ ‖F‖ (hPm _ _ hnearm hfarm) fun X => abs_PhiF_le hT F _ _)
        (hbdd _ ‖F‖ (hPm _ _ hUm hfarm) fun X => abs_PhiF_le hT F _ _)]
      refine (abs_integral_le_integral_abs).trans ?_
      refine le_trans ?_ hint_ind
      refine setIntegral_mono_on_ae ?_ hgint (measurableSet_Jp n) ?_
      · exact (hbdd _ (2 * ‖F‖) ((hPm _ _ hnearm hfarm).sub (hPm _ _ hUm hfarm)).abs fun X => by
          rw [abs_abs]
          have := abs_sub (PhiF hT F (near X) (far X)) (PhiF hT F (U X) (far X))
          linarith [abs_PhiF_le hT F (near X) (far X), abs_PhiF_le hT F (U X) (far X)])
      · filter_upwards [hclose] with X hX _
        have := PhiF_close hT F hF (near X) (U X) (far X) (far X)
        rw [dist_self, add_zero] at this
        exact this.trans hX
    have hI23 : (∫ X in Jp n, PhiF hT F (U X) (far X) ∂mu p) =
        ∫ X in Jp n, hn' (U X) ∂mu p := by
      have hfr := freeze p (n := n) U (fun X X' h => nearF_congr hn h)
        (fun γ X => PhiF hT F γ (far X)) (fun γ => hPm _ _ measurable_const hfarm)
        (fun γ X X' h => PhiF_farP_congr hT F hn γ h) (fun γ X => abs_PhiF_le hT F _ _)
        (C := Jp n) (depOn_window (a := 1 - (n : ℤ)) (b := 0) (fun r => r.burgers = []))
        (hPm _ _ hUm hfarm) ?_
      · rw [hfr]
        refine setIntegral_congr_fun (measurableSet_Jp n) fun X _ => ?_
        simp only [hn', far, farP]
        have hmp := (RW.mp_translate p (-(n : ℤ)))
        have hmeas : AEStronglyMeasurable (fun Y : Seq => PhiF hT F (U X) (ZnPath n Y T))
            (Measure.map (tr (-(n : ℤ))) (mu p)) :=
          (((continuous_PhiF hT F).comp (continuous_const.prodMk continuous_id)).measurable.comp
            (measurable_ZnPath_T n T)).aestronglyMeasurable
        have h := integral_map (f := fun Y : Seq => PhiF hT F (U X) (ZnPath n Y T))
          hmp.measurable.aemeasurable hmeas
        rw [hmp.map_eq] at h
        exact h.symm
      · have : Continuous fun γ => ∫ X', PhiF hT F γ (far X') ∂mu p :=
          (LipschitzWith.of_dist_le_mul fun γ γ' => by
            rw [NNReal.coe_one, one_mul, Real.dist_eq]
            exact (integral_PhiF_lip hT F hF (mu p) hfarm.aemeasurable γ γ').trans
              (min_le_right _ _)).continuous
        exact this.measurable.comp hUm
    have hI34 : |(∫ X in Jp n, hn' (U X) ∂mu p) - ∫ X in Jp n, H (U X) ∂mu p| ≤ en n * J := by
      have hpt : ∀ γ, |hn' γ - H γ| ≤ en n := fun γ => by
        have hmeas : AEStronglyMeasurable (fun Y : Seq => PhiF hT F γ (ZnPath n Y T))
            (Measure.map (C0.Xs n) C0.P) :=
          (((continuous_PhiF hT F).comp (continuous_const.prodMk continuous_id)).measurable.comp
            (measurable_ZnPath_T n T)).aestronglyMeasurable
        have e1 : hn' γ = ∫ ω, PhiF hT F γ (ZnPath n (C0.Xs n ω) T) ∂C0.P := by
          simp only [hn']
          rw [← C0.hlaw n, integral_map (f := fun Y : Seq => PhiF hT F γ (ZnPath n Y T))
            (C0.hXm n).aemeasurable hmeas]
        have e2 : H γ = ∫ ω, PhiF hT F γ (Zlimit C0.B p T ω) ∂C0.P := rfl
        rw [e1, e2]
        have hm1 : AEStronglyMeasurable (fun ω => PhiF hT F γ (ZnPath n (C0.Xs n ω) T)) C0.P :=
          (((continuous_PhiF hT F).comp (continuous_const.prodMk continuous_id)).measurable.comp
            ((measurable_ZnPath_T n T).comp (C0.hXm n))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω => PhiF hT F γ (Zlimit C0.B p T ω)) C0.P :=
          (((continuous_PhiF hT F).comp (continuous_const.prodMk continuous_id)).measurable
            |>.comp_aemeasurable hZm).aestronglyMeasurable
        have hi1 := Integrable.of_bound hm1 ‖F‖ (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_PhiF_le hT F _ _)
        have hi2 := Integrable.of_bound hm2 ‖F‖ (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_PhiF_le hT F _ _)
        rw [← integral_sub hi1 hi2]
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun ω => ?_))
        · exact Integrable.of_bound ((aemeasurable_const.min
            (continuous_dist.measurable.comp_aemeasurable
            (((measurable_ZnPath_T n T).comp (C0.hXm n)).aemeasurable.prodMk hZm))).aestronglyMeasurable)
            K (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min hK dist_nonneg)]; exact min_le_left _ _)
        · have := PhiF_close hT F hF γ γ (ZnPath n (C0.Xs n ω) T) (Zlimit C0.B p T ω)
          rwa [dist_self, zero_add] at this
      rw [← integral_sub (hbdd _ ‖F‖ hnm fun X => hnb (U X)) (hbdd _ ‖F‖ hHm fun X => hHb (U X))]
      refine (abs_integral_le_integral_abs).trans ?_
      have := setIntegral_mono_on (hbdd _ (2 * ‖F‖) (hnm.sub hHm).abs fun X => by
          have h1 := hnb (U X)
          have h2 := hHb (U X)
          have h3 := abs_sub (hn' (U X)) (H (U X))
          simp only [Pi.sub_apply, abs_abs]
          linarith)
        (integrableOn_const (C := en n) (by simp)) (measurableSet_Jp n) fun X _ => hpt (U X)
      rwa [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm] at this
    have hI45 : |(∫ X in Jp n, H (U X) ∂mu p) - ∫ X in Jp n, H (near X) ∂mu p| ≤ An n * J := by
      rw [← integral_sub (hbdd _ ‖F‖ hHm fun X => hHb (U X))
        (hbdd _ ‖F‖ hHm' fun X => hHb (near X))]
      refine (abs_integral_le_integral_abs).trans ?_
      refine le_trans ?_ hint_ind
      refine setIntegral_mono_on_ae ?_ hgint (measurableSet_Jp n) ?_
      · exact (hbdd _ (2 * ‖F‖) (hHm.sub hHm').abs fun X => by
          rw [abs_abs]
          have := abs_sub (H (U X)) (H (near X))
          linarith [hHb (U X), hHb (near X)])
      · filter_upwards [hclose] with X hX _
        have := integral_PhiF_lip hT F hF C0.P hZm (U X) (near X)
        rw [dist_comm] at this
        exact this.trans hX
    -- (d) combine
    have hdiv : ∀ a b : ℝ, |a / J - b / J| = |a - b| / J := fun a b => by
      rw [← sub_div, abs_div, abs_of_pos hJn]
    have t1 := hI12
    have t2 := hI34
    have t3 := hI45
    rw [hI23] at t1
    set I1 := ∫ X in Jp n, PhiF hT F (near X) (far X) ∂mu p
    set I3 := ∫ X in Jp n, hn' (U X) ∂mu p
    set I4 := ∫ X in Jp n, H (U X) ∂mu p
    set I5 := ∫ X in Jp n, H (near X) ∂mu p
    have : |I1 / J - L| ≤ |I1 / J - I3 / J| + |I3 / J - I4 / J| + |I4 / J - I5 / J| +
        |I5 / J - L| := by
      have h1 := abs_sub_le (I1 / J) (I3 / J) L
      have h2 := abs_sub_le (I3 / J) (I4 / J) L
      have h3 := abs_sub_le (I4 / J) (I5 / J) L
      linarith
    rw [hdiv, hdiv, hdiv] at this
    have b1 : |I1 - I3| / J ≤ An n := by rw [div_le_iff₀ hJn]; exact t1
    have b2 : |I3 - I4| / J ≤ en n := by rw [div_le_iff₀ hJn]; exact t2
    have b3 : |I4 - I5| / J ≤ An n := by rw [div_le_iff₀ hJn]; exact t3
    linarith
  -- conclusion
  have hR' : Tendsto (fun n => |(∫ X in Jp n, H (negHalf (ZnPath n X 1)) ∂mu p) /
      (mu p (Jp n)).toReal - L|) atTop (𝓝 0) := by
    have := (hR.sub_const L).abs
    rwa [sub_self, abs_zero] at this
  have hsum : Tendsto (fun n => 2 * An n + en n + |(∫ X in Jp n, H (negHalf (ZnPath n X 1)) ∂mu p) /
      (mu p (Jp n)).toReal - L|) atTop (𝓝 0) := by
    have := ((hAn.const_mul 2).add he).add hR'
    rwa [mul_zero, add_zero, add_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact key n hn

end PS
end GMS
