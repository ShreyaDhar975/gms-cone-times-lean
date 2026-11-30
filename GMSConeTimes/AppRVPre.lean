import GMSConeTimes.AppNBThm
import GMSConeTimes.RVCells

/-!
# Appendix A: preliminaries for the analogue of Proposition `prop-J-reg-var`

* `no_order_conv_cont`: `no_order_conv` for bounded continuous test functions.
* `lower_cellO`, `upper_cellO`: the two inclusions for `I > n + L` given a cell of near words
  `X(1,n)`; the far word is `X(n+1, n+L) = (τ_n X)(1, L)`.
* `endpointO`: on `{I > n}`, `√n · (refl Zⁿ)_b(−1) = #b-burgers of X(1,n)` exactly.
* `tail_boundO`: `P(∃ b, A√L < #b-orders of X(1,L)) ≤ C₁ e^{−C₂ A}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-! ### Convergence for bounded continuous test functions -/

lemma measurable_negZnR (n : ℕ) : Measurable fun X : Seq => negHalf (refl (ZnPath n X 1)) :=
  continuous_negHalf.measurable.comp (continuous_refl.measurable.comp (measurable_ZnPath1 n))

/-- The conditional law of `refl Zⁿ|_{[−1,0]}` given `I > n`. -/
def condLawO (p : unitInterval) (n : ℕ) : Measure PathT :=
  ((mu p)[|JnO n]).map (fun X => negHalf (refl (ZnPath n X 1)))

lemma integral_condLawO (p : unitInterval) (n : ℕ) (f : PathT →ᵇ ℝ) :
    ∫ γ, f γ ∂(condLawO p n) =
      (∫ X in JnO n, f (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal := by
  rw [condLawO, integral_map (measurable_negZnR n).aemeasurable f.continuous.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul]

/-- **Theorem `thm-no-order-conv` for bounded continuous test functions.** -/
theorem no_order_conv_cont (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧ ∀ F : PathT →ᵇ ℝ,
      Tendsto (fun n : ℕ => (∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p (JnO n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  obtain ⟨Mhat, hMp, hconv⟩ := no_order_conv Shi Shi2 Sup MU MC ML B hB hind p hp0 hp
  refine ⟨Mhat, hMp, ?_⟩
  have hconv' : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
        (mu p (JnO n)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := fun F hF => hconv F hF
  -- eventually `P(J'_n) ≠ 0`
  have hone := hconv' (BoundedContinuousFunction.const PathT 1) (LipschitzWith.const' 1)
  have hpos : ∀ᶠ n : ℕ in atTop, mu p (JnO n) ≠ 0 := by
    have h1 : (1 / 2 : ℝ) < ∫ γ, (BoundedContinuousFunction.const PathT (1 : ℝ)) γ ∂Mhat := by
      simp; norm_num
    filter_upwards [hone.eventually (lt_mem_nhds h1)] with n hn h0
    simp [h0] at hn
    norm_num at hn
  -- the sequence of probability measures
  set νn : ℕ → Measure PathT := fun n => if mu p (JnO n) ≠ 0 then condLawO p n else Mhat
  have hνn : ∀ n, IsProbabilityMeasure (νn n) := fun n => by
    by_cases h : mu p (JnO n) ≠ 0
    · simp only [νn, if_pos h]
      have := cond_isProbabilityMeasure (μ := mu p) h
      exact (Measure.isProbabilityMeasure_map_iff (measurable_negZnR n).aemeasurable).2
        inferInstance
    · simp only [νn, if_neg h]; exact hMp
  set μs : ℕ → ProbabilityMeasure PathT := fun n => (⟨νn n, hνn n⟩ : ProbabilityMeasure PathT)
  have hμs : ∀ n, mu p (JnO n) ≠ 0 → (μs n : Measure PathT) = condLawO p n := fun n h => by
    show νn n = condLawO p n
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
    have : ∫ X in JnO n, G (negHalf (refl (ZnPath n X 1))) ∂(mu p) =
        k⁻¹ * ∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) := by
      simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _
    rw [hμs n hn, show (∫ ω, f ω ∂(condLawO p n)) = ∫ ω, F ω ∂(condLawO p n) from rfl,
      integral_condLawO p n F, this, mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  intro F
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hT) F
  refine h.congr' ?_
  filter_upwards [hpos] with n hn
  rw [hμs n hn, integral_condLawO]

/-! ### Cells -/

variable {p : unitInterval}

lemma fut_window' (X : Seq) (n L : ℕ) :
    window (tr (n : ℤ) X) 1 (L : ℤ) = window X ((n : ℤ) + 1) ((n + L : ℕ) : ℤ) := by
  rw [window_tr]
  congr 1 <;> push_cast <;> ring

lemma depOn_window_funO {β : Type*} (φ : Reduced → β) (n : ℕ) (S : Set β) :
    DepOn (Finset.Icc (1 : ℤ) n) {X : Seq | φ (window X 1 (n : ℤ)) ∈ S} :=
  depOn_window (a := 1) (b := (n : ℤ)) (fun r => φ r ∈ S)

lemma depOn_LowWB (L : ℕ) (g : ℝ × ℝ) (δ : ℝ) : DepOn (Finset.Icc (1 : ℤ) L) (LowWB L g δ) :=
  depOn_window (a := 1) (b := (L : ℤ)) (fun r => ∀ b, (cO r b : ℝ) + cF r ≤ crd b g * √(L : ℝ) ∧
    δ * √(L : ℝ) ≤ (cB r b : ℝ) + crd b g * √(L : ℝ) - cO r b - cF r)

lemma depOn_UpWB (L : ℕ) (u : ℝ × ℝ) : DepOn (Finset.Icc (1 : ℤ) L) (UpWB L u) :=
  depOn_window (a := 1) (b := (L : ℤ)) (fun r => ∀ b, (cO r b : ℝ) ≤ crd b u * √(L : ℝ))

/-- Lower inclusion for one cell. -/
lemma lower_cellO {n L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 : ℤ) n) C)
    (hCJ : C ⊆ JnO n) {g : ℝ × ℝ}
    (hg : ∀ X ∈ C, ∀ b, crd b g * √(L : ℝ) ≤ cB (window X 1 (n : ℤ)) b) :
    (mu p C).toReal * (mu p (LowWB L g 0)).toReal ≤ (mu p (C ∩ JnO (n + L))).toReal := by
  rw [← ENNReal.toReal_mul, ← measure_tr_eq p (n : ℤ) (measurableSet_LowWB L g 0),
    ← indep_inter p (disj_near_far n L) hC (depOn_tr (depOn_LowWB L g 0) n)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hXC, hU⟩ => ⟨hXC, ?_⟩)
  have hmn : n ≤ n + L := by omega
  exact I_of_far (m := n) (n := n + L) hmn (hCJ hXC) (a := g)
    (by rw [Nat.add_sub_cancel_left]; exact hg X hXC) (by rw [Nat.add_sub_cancel_left]; exact hU)

/-- The tail event for the far word. -/
def TailEO (L : ℕ) (A : ℝ) : Set Seq := {X | ∃ b, A * √(L : ℝ) < cO (window X 1 (L : ℤ)) b}

lemma depOn_TailEO (L : ℕ) (A : ℝ) : DepOn (Finset.Icc (1 : ℤ) L) (TailEO L A) :=
  depOn_window (a := 1) (b := (L : ℤ)) (fun r => ∃ b, A * √(L : ℝ) < cO r b)

/-- Upper inclusion for one cell. -/
lemma upper_cellO {n L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 : ℤ) n) C)
    {u : ℝ × ℝ} {A : ℝ}
    (hu : ∀ X ∈ C, ∀ b, (cB (window X 1 (n : ℤ)) b : ℝ) ≤ crd b u * √(L : ℝ) ∨ A ≤ crd b u) :
    (mu p (C ∩ JnO (n + L))).toReal ≤
      (mu p C).toReal * ((mu p (UpWB L u)).toReal + (mu p (TailEO L A)).toReal) := by
  have hdep : DepOn (Finset.Icc (1 : ℤ) L) (UpWB L u ∪ TailEO L A) := fun X X' h => by
    simp only [Set.mem_union]; rw [depOn_UpWB L u X X' h, depOn_TailEO L A X X' h]
  have h1 : mu p (C ∩ JnO (n + L)) ≤ mu p (C ∩ {X | tr (n : ℤ) X ∈ UpWB L u ∪ TailEO L A}) := by
    refine measure_mono fun X ⟨hXC, hJ⟩ => ⟨hXC, ?_⟩
    have hJ' : (window X 1 ((n + L : ℕ) : ℤ)).orders = [] := hJ
    rw [window_splitO X (show n ≤ n + L by omega)] at hJ'
    have hb : ∀ b, (cO (window (tr (n : ℤ) X) 1 (L : ℤ)) b : ℝ) ≤ cB (window X 1 (n : ℤ)) b :=
      fun b => by
        have := noOrd_uv _ _ hJ' b
        rw [fut_window']
        exact_mod_cast this
    by_cases ht : ∃ b, A * √(L : ℝ) < cO (window (tr (n : ℤ) X) 1 (L : ℤ)) b
    · exact Or.inr ht
    · push Not at ht
      refine Or.inl fun b => ?_
      rcases hu X hXC b with h | h
      · exact (hb b).trans h
      · exact (ht b).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  rw [indep_inter p (disj_near_far n L) hC (depOn_tr hdep n),
    measure_tr_eq p _ (hdep.measurableSet)] at h1
  have h2 := h1.trans (mul_le_mul_right (measure_union_le _ _) _)
  have h3 := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3

/-! ### The endpoint -/

lemma endpointO {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (h0 : (window X 1 (n : ℤ)).orders = []) (b : Burger) :
    √(n : ℝ) * crd b (refl (ZnPath n X 1) tNeg) = cB (window X 1 (n : ℤ)) b := by
  have hm : |((n : ℕ) : ℤ)| ≤ n := by simp
  have e := dB_Zn hn hX hm b
  have ht : (⟨((((n : ℕ) : ℤ) : ℤ) : ℝ) / n, mem_Icc_div hn hm⟩ : Set.Icc (-1 : ℝ) 1) =
      ⟨-((tNeg : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    apply Subtype.ext
    simp [tNeg, this.ne']
  rw [ht] at e
  rw [refl_apply, ← e]
  exact Dm_boundsO hX b n h0

/-! ### Tails of the far word -/

lemma tail_boundO : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ A : ℝ, 0 < A → ∀ L : ℕ, 1 ≤ L →
    (mu p (TailEO L A)).toReal ≤ C₁ * Real.exp (-C₂ * A) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hwl⟩ := Sheffield.wordlength p
  refine ⟨C₁, C₂, hC₁, hC₂, fun A hA L hL => ?_⟩
  have hsub : TailEO L A ⊆ {X | ∃ i ∈ Finset.Icc 1 L,
      A * √(L : ℝ) < ((window X 1 i).length : ℝ)} := by
    rintro X ⟨b, hb⟩
    refine ⟨L, Finset.mem_Icc.2 ⟨hL, le_rfl⟩, ?_⟩
    have h1 := cB_add_cO_add_cF_le (window X 1 (L : ℤ)) b
    have h2 : (cO (window X 1 (L : ℤ)) b : ℝ) ≤ (window X 1 (L : ℤ)).length := by
      exact_mod_cast (by omega : cO (window X 1 (L : ℤ)) b ≤ (window X 1 (L : ℤ)).length)
    exact hb.trans_le h2
  have h3 : mu p (TailEO L A) ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * A)) :=
    (measure_mono hsub).trans (hwl A hA L hL)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

end AO
end GMS
