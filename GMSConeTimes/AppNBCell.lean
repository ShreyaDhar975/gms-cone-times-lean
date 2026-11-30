import GMSConeTimes.AppNBTransfer

/-!
# Appendix A: one cell of the forward argument

* `fut_window`: the far window `X(m+1, n)` is `X'(1, n−m)` for `X' = τ_m X`.
* `I_of_far`, `far_of_I`: the sandwich `{τ_m X ∈ LowWB L a 0} ⊆ {I > n} ⊆ {τ_m X ∈ UpWB L a'}`
  given the burger counts of the near word `X(1,m)`.
* `integral_futureO`: for `C` depending on `[1, m]` and `A` on `[1, L]`,
  `∫_{C ∩ {τ_m X ∈ A}} Θ(IPath L (τ_m X)) = P(C) ∫_A Θ(IPath L)`.
* `cell_estimateB`: the forward analogue of `cell_estimate`; the extra error comes from the far
  words with many unmatched `F`'s (`BadF`), which are independent of the cell.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

lemma fut_window (X : Seq) {m n : ℕ} (hmn : m ≤ n) :
    window (tr (m : ℤ) X) 1 ((n - m : ℕ) : ℤ) = window X ((m : ℤ) + 1) n := by
  rw [window_tr]
  congr 1 <;> push_cast [Nat.cast_sub hmn] <;> ring

lemma I_of_far {X : Seq} {m n : ℕ} (hmn : m ≤ n) (h0 : (window X 1 (m : ℤ)).orders = [])
    {a : ℝ × ℝ} (ha : ∀ b, crd b a * √((n - m : ℕ) : ℝ) ≤ cB (window X 1 (m : ℤ)) b)
    (hU : tr (m : ℤ) X ∈ LowWB (n - m) a 0) : (window X 1 (n : ℤ)).orders = [] := by
  rw [window_splitO X hmn]
  have hv : reduce (segment X ((m : ℤ) + 1) n) = window (tr (m : ℤ) X) 1 ((n - m : ℕ) : ℤ) :=
    (fut_window X hmn).symm
  have hb : ∀ b, cO (reduce (segment X ((m : ℤ) + 1) n)) b +
      cF (reduce (segment X ((m : ℤ) + 1) n)) ≤ cB (reduce (segment X 1 m)) b := fun b => by
    have h1 := ((hU b).1).trans (ha b)
    rw [hv]
    exact_mod_cast h1
  exact compB _ _ h0 (hb .H) (hb .C)

lemma far_of_I {X : Seq} {m n : ℕ} (hmn : m ≤ n) {a : ℝ × ℝ}
    (ha : ∀ b, (cB (window X 1 (m : ℤ)) b : ℝ) ≤ crd b a * √((n - m : ℕ) : ℝ))
    (hJ : (window X 1 (n : ℤ)).orders = []) : tr (m : ℤ) X ∈ UpWB (n - m) a := by
  intro b
  rw [window_splitO X hmn] at hJ
  have := noOrd_uv _ _ hJ b
  rw [show reduce (segment X ((m : ℤ) + 1) n) = window (tr (m : ℤ) X) 1 ((n - m : ℕ) : ℤ) from
    (fut_window X hmn).symm] at this
  have h1 : (cO (window (tr (m : ℤ) X) 1 ((n - m : ℕ) : ℤ)) b : ℝ) ≤ cB (window X 1 (m : ℤ)) b := by
    exact_mod_cast this
  exact h1.trans (ha b)

lemma depOn_tr {L : ℕ} {A : Set Seq} (hA : DepOn (Finset.Icc (1 : ℤ) L) A) (m : ℕ) :
    DepOn (Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + L)) {X | tr (m : ℤ) X ∈ A} := by
  intro X X' h
  exact hA (tr (m : ℤ) X) (tr (m : ℤ) X') fun i hi => h (i + m) (by
    simp only [Finset.mem_Icc] at hi ⊢; omega)

lemma disj_near_far (m L : ℕ) :
    Disjoint (Finset.Icc (1 : ℤ) m) (Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + L)) := by
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy; omega

variable {p : unitInterval}

theorem integral_futureO {m L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 : ℤ) m) C)
    (Θ : PathT →ᵇ ℝ) {A : Set Seq} (hA : DepOn (Finset.Icc (1 : ℤ) L) A) :
    ∫ X in C ∩ {X | tr (m : ℤ) X ∈ A}, Θ (IPath L (tr (m : ℤ) X)) ∂(mu p) =
      (mu p C).toReal * ∫ X in A, Θ (IPath L X) ∂(mu p) := by
  set g : Seq → ℝ := A.indicator fun Y => Θ (IPath L Y)
  have hg : Measurable g :=
    (Θ.continuous.measurable.comp (measurable_IPath L)).indicator hA.measurableSet
  have hS : MeasurableSet {X : Seq | tr (m : ℤ) X ∈ A} := measurable_tr _ hA.measurableSet
  rw [← setIntegral_indicator hS]
  have e : ∀ X, {X : Seq | tr (m : ℤ) X ∈ A}.indicator
      (fun X => Θ (IPath L (tr (m : ℤ) X))) X = g (tr (m : ℤ) X) := by
    intro X
    by_cases hX : tr (m : ℤ) X ∈ A
    · rw [Set.indicator_of_mem (show X ∈ {X : Seq | tr (m : ℤ) X ∈ A} from hX)]
      simp only [g, Set.indicator_of_mem hX]
    · rw [Set.indicator_of_notMem (show X ∉ {X : Seq | tr (m : ℤ) X ∈ A} from hX)]
      simp only [g, Set.indicator_of_notMem hX]
  simp_rw [e]
  have hdep : ∀ X X' : Seq, (∀ i ∈ Finset.Icc ((m : ℤ) + 1) ((m : ℤ) + L), X i = X' i) →
      g (tr (m : ℤ) X) = g (tr (m : ℤ) X') := by
    intro X X' h
    have h' : ∀ i ∈ Finset.Icc (1 : ℤ) L, tr (m : ℤ) X i = tr (m : ℤ) X' i := fun i hi =>
      h (i + m) (by simp only [Finset.mem_Icc] at hi ⊢; omega)
    have hU : tr (m : ℤ) X ∈ A ↔ tr (m : ℤ) X' ∈ A := hA _ _ h'
    by_cases hX : tr (m : ℤ) X ∈ A
    · simp only [g, Set.indicator_of_mem hX, Set.indicator_of_mem (hU.1 hX), IPath_congr h']
    · simp only [g, Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX (hU.2 h))]
  rw [integral_indep_fin p (disj_near_far m L) hC hdep, PS.integral_tr (p := p) (m : ℤ) hg,
    integral_indicator hA.measurableSet, mul_comm]

/-! ### The estimate on one cell -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 2000000 in
theorem cell_estimateB (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    {n m L : ℕ} (hmn : m ≤ n) (hL : L = n - m) (hL1 : 1 ≤ L)
    {Goodc : Set Seq} (hGdep : DepOn (Finset.Icc (1 : ℤ) m) Goodc)
    {g : ℝ × ℝ} {d s0 Err M Mh η ηT σ r κ : ℝ} (hs0 : 0 < s0) (hs01 : s0 < 1)
    (hlo : ∀ X ∈ Goodc, (window X 1 (m : ℤ)).orders = [] ∧
      ∀ b, crd b g * √(L : ℝ) ≤ cB (window X 1 (m : ℤ)) b)
    (hhi : ∀ X ∈ Goodc, ∀ b, (cB (window X 1 (m : ℤ)) b : ℝ) ≤ crd b (g + kk (2 * d)) * √(L : ℝ))
    (F : PathT →ᵇ ℝ) (hF : LipschitzWith 1 F) (hM : 0 ≤ M) (hFM : ∀ γ, |F γ| ≤ M)
    (hpath : ∀ X ∈ Goodc, (∀ k, Y X k ≠ .flex) →
      dist (negHalf (refl (ZnPath n X 1)))
        (negHalf (Gam (√(1 - s0) • g) s0 (refl (ZnPath L (tr (m : ℤ) X) 1)))) ≤ Err)
    (hκ : 0 ≤ κ) (hβ : 4 * M * (mu p (BadF L κ)).toReal ≤ η * r)
    (hMh : |Mh| ≤ M) (hr : 0 < r) (hη : 0 ≤ η) (hηT : 0 ≤ ηT) (hσ0 : 0 ≤ σ)
    (hsmall1 : σ + ηT ≤ r / 2) (hsmall2 : 4 * M * σ + (2 * M + 1) * ηT ≤ η * r / 2)
    (hur : r ≤ (nuZ P' (Bs B) p (K2 g)).toReal)
    (hσ : (nuZ P' (Bs B) p (K2 (g + kk (3 * d)))).toReal -
      (nuZ P' (Bs B) p (K2 (g - kk d))).toReal ≤ σ)
    (hmono1 : K2 (g - kk d) ⊆ K2 g) (hmono2 : K2 g ⊆ K2 (g + kk (3 * d)))
    (hI : |∫ γ in K2 g, ThetaF F (√(1 - s0) • g) hs0.le γ ∂(nuZ P' (Bs B) p) -
      Mh * (nuZ P' (Bs B) p (K2 g)).toReal| ≤ η * (nuZ P' (Bs B) p (K2 g)).toReal)
    (hWl1 : (∫ γ in K2 (g - kk d), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) γ ∂(nuZ P' (Bs B) p)) - ηT ≤
      ∫ X in LowWB L g 0, (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) (IPath L X) ∂(mu p))
    (hWu1 : ∫ X in UpWB L (g + kk (2 * d)), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) (IPath L X) ∂(mu p) ≤
      (∫ γ in K2 (g + kk (3 * d)), (ThetaF F (√(1 - s0) • g) hs0.le +
        BoundedContinuousFunction.const PathT M) γ ∂(nuZ P' (Bs B) p)) + ηT)
    (hWl0 : (nuZ P' (Bs B) p (K2 (g - kk d))).toReal - ηT ≤ (mu p (LowWB L g 0)).toReal)
    (hWu0 : (mu p (UpWB L (g + kk (2 * d)))).toReal ≤
      (nuZ P' (Bs B) p (K2 (g + kk (3 * d)))).toReal + ηT) :
    |∫ X in JnO n ∩ Goodc, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
        Mh * (mu p (JnO n ∩ Goodc)).toReal| ≤
      (3 * η + (Err + κ + η)) * (mu p (JnO n ∩ Goodc)).toReal := by
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  set Θc := ThetaF F (√(1 - s0) • g) hs0.le
  set Θ1 := Θc + BoundedContinuousFunction.const PathT M
  have hGm : MeasurableSet Goodc := hGdep.measurableSet
  set S := JnO n ∩ Goodc
  have hS : MeasurableSet S := (measurableSet_JnO n).inter hGm
  set Tm : Seq → Seq := tr (m : ℤ)
  set Zf : Seq → PathT := fun X => IPath L (Tm X)
  have hZf : Measurable Zf := (measurable_IPath L).comp (measurable_tr _)
  have hΘ1_0 : ∀ γ, 0 ≤ Θ1 γ := fun γ => by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    have := hFM (negHalf (Gam (√(1 - s0) • g) s0 γ))
    rw [ThetaF_apply]; linarith [(abs_le.1 this).1]
  have hΘ1_K : ∀ γ, Θ1 γ ≤ 2 * M := fun γ => by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    have := hFM (negHalf (Gam (√(1 - s0) • g) s0 γ))
    rw [ThetaF_apply]; linarith [(abs_le.1 this).2]
  set A := ∫ X in S, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)
  set Bv := ∫ X in S, Θc (Zf X) ∂(mu p)
  set Q := (mu p S).toReal
  set Pc := (mu p Goodc).toReal
  set u := (ν (K2 g)).toReal
  set I1 := ∫ γ in K2 g, Θc γ ∂ν
  have hPc : 0 ≤ Pc := ENNReal.toReal_nonneg
  have hintF : Integrable (fun X => F (negHalf (refl (ZnPath n X 1)))) (mu p) := by
    refine Integrable.of_bound (C := ‖F‖) ?_ (Eventually.of_forall fun X => F.norm_coe_le_norm _)
    exact (F.continuous.measurable.comp (continuous_negHalf.measurable.comp
      (continuous_refl.measurable.comp (measurable_ZnPath1 n)))).aestronglyMeasurable
  have hintΘ : ∀ Θ : PathT →ᵇ ℝ, Integrable (fun X => Θ (Zf X)) (mu p) := fun Θ =>
    Integrable.of_bound (C := ‖Θ‖) (Θ.continuous.measurable.comp hZf).aestronglyMeasurable
      (Eventually.of_forall fun X => Θ.norm_coe_le_norm _)
  -- the far bad event
  set Bad : Set Seq := {X | Tm X ∈ BadF L κ}
  have hBad : MeasurableSet Bad := measurable_tr _ (measurableSet_BadF L κ)
  have hPBad : (mu p (Goodc ∩ Bad)).toReal = Pc * (mu p (BadF L κ)).toReal := by
    rw [indep_inter p (disj_near_far m L) hGdep (depOn_tr (depOn_BadF L κ) m),
      ENNReal.toReal_mul, measure_tr_eq p _ (measurableSet_BadF L κ)]
  -- `|A − B| ≤ (Err + κ) Q + 2M P(Goodc ∩ Bad)`
  have hAB0 : |A - Bv| ≤ (Err + κ) * Q + 2 * M * (mu p (Goodc ∩ Bad)).toReal := by
    rw [← integral_sub hintF.integrableOn (hintΘ Θc).integrableOn]
    have hpt : ∀ᵐ X ∂(mu p), X ∈ S → |F (negHalf (refl (ZnPath n X 1))) - Θc (Zf X)| ≤
        (Err + κ) + 2 * M * Bad.indicator 1 X := by
      filter_upwards [ae_noflex p] with X hX hXS
      have hb0 : 0 ≤ Bad.indicator (1 : Seq → ℝ) X := Set.indicator_nonneg (fun _ _ => zero_le_one) X
      by_cases hXB : X ∈ Bad
      · rw [Set.indicator_of_mem hXB, Pi.one_apply]
        have h1 := hFM (negHalf (refl (ZnPath n X 1)))
        have h2 := hFM (negHalf (Gam (√(1 - s0) • g) s0 (Zf X)))
        rw [ThetaF_apply]
        rw [abs_le] at h1 h2 ⊢
        have hE : 0 ≤ Err := le_trans dist_nonneg (hpath X hXS.2 hX)
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hXB, mul_zero, add_zero]
        have hcl := dist_negHalf_Gam_le hs0.le hs01 (√(1 - s0) • g) hκ (γ := refl (ZnPath L (Tm X) 1))
          (γ' := Zf X) fun t ht =>
            IPath_close hL1 (noflex_tr hX _) hκ (cF_le_of_not_BadF hXB) t ht
        rw [ThetaF_apply, ← Real.dist_eq]
        have hlip := hF.dist_le_mul (negHalf (refl (ZnPath n X 1)))
          (negHalf (Gam (√(1 - s0) • g) s0 (Zf X)))
        rw [NNReal.coe_one, one_mul] at hlip
        exact hlip.trans ((dist_triangle _ _ _).trans (add_le_add (hpath X hXS.2 hX) hcl))
    have hi2 : Integrable (fun X => (Err + κ) + 2 * M * Bad.indicator (1 : Seq → ℝ) X) (mu p) :=
      (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hBad).const_mul _)
    calc |∫ X in S, (F (negHalf (refl (ZnPath n X 1))) - Θc (Zf X)) ∂(mu p)|
        ≤ ∫ X in S, |F (negHalf (refl (ZnPath n X 1))) - Θc (Zf X)| ∂(mu p) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ X in S, ((Err + κ) + 2 * M * Bad.indicator 1 X) ∂(mu p) :=
          setIntegral_mono_ae_restrict (hintF.sub (hintΘ Θc)).abs.integrableOn hi2.integrableOn
            ((ae_restrict_iff' hS).2 hpt)
      _ = (Err + κ) * Q + 2 * M * (mu p (S ∩ Bad)).toReal := by
          have i1 : IntegrableOn (fun _ : Seq => Err + κ) S (mu p) := (integrable_const _).integrableOn
          have i2 : IntegrableOn (fun X => 2 * M * Bad.indicator (1 : Seq → ℝ) X) S (mu p) :=
            (((integrable_const (1 : ℝ)).indicator hBad).const_mul _).integrableOn
          rw [integral_add i1 i2, setIntegral_const, integral_const_mul, setIntegral_indicator hBad]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
          ring
      _ ≤ (Err + κ) * Q + 2 * M * (mu p (Goodc ∩ Bad)).toReal := by
          gcongr
          · exact measure_ne_top _ _
          · exact Set.inter_subset_right
  -- `B + M Q = ∫_S Θ1`
  have hBM : Bv + M * Q = ∫ X in S, Θ1 (Zf X) ∂(mu p) := by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (hintΘ Θc).integrableOn (integrable_const M).integrableOn, setIntegral_const,
      smul_eq_mul, measureReal_def, mul_comm M]
  -- the sandwich
  set Slo := Goodc ∩ {X | Tm X ∈ LowWB L g 0}
  set Shi := Goodc ∩ {X | Tm X ∈ UpWB L (g + kk (2 * d))}
  have hLnm : L = n - m := hL
  have hlo' : Slo ⊆ S := by
    rintro X ⟨hXG, hXU⟩
    refine ⟨?_, hXG⟩
    obtain ⟨h0, ha⟩ := hlo X hXG
    rw [hLnm] at hXU ha
    exact I_of_far hmn h0 ha hXU
  have hhi' : S ⊆ Shi := by
    rintro X ⟨hXJ, hXG⟩
    refine ⟨hXG, ?_⟩
    have ha := hhi X hXG
    rw [hLnm] at ha ⊢
    exact far_of_I hmn ha hXJ
  have hdepLo : DepOn (Finset.Icc (1 : ℤ) L) (LowWB L g 0) :=
    depOn_window (a := 1) (b := (L : ℤ)) (fun r => ∀ b, (cO r b : ℝ) + cF r ≤ crd b g * √(L : ℝ) ∧
      0 * √(L : ℝ) ≤ (cB r b : ℝ) + crd b g * √(L : ℝ) - cO r b - cF r)
  have hdepHi : DepOn (Finset.Icc (1 : ℤ) L) (UpWB L (g + kk (2 * d))) :=
    depOn_window (a := 1) (b := (L : ℤ))
      (fun r => ∀ b, (cO r b : ℝ) ≤ crd b (g + kk (2 * d)) * √(L : ℝ))
  have hfut1lo := integral_futureO (p := p) (m := m) hGdep Θ1 hdepLo
  have hfut1hi := integral_futureO (p := p) (m := m) hGdep Θ1 hdepHi
  have hfut0lo := integral_futureO (p := p) (m := m) hGdep (BoundedContinuousFunction.const PathT 1)
    hdepLo
  have hfut0hi := integral_futureO (p := p) (m := m) hGdep (BoundedContinuousFunction.const PathT 1)
    hdepHi
  simp only [BoundedContinuousFunction.const_apply, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def] at hfut0lo hfut0hi
  have hS1lo : ∫ X in Slo, Θ1 (Zf X) ∂(mu p) ≤ ∫ X in S, Θ1 (Zf X) ∂(mu p) :=
    setIntegral_mono_set (hintΘ Θ1).integrableOn
      (Eventually.of_forall fun X => hΘ1_0 _) (Eventually.of_forall hlo')
  have hS1hi : ∫ X in S, Θ1 (Zf X) ∂(mu p) ≤ ∫ X in Shi, Θ1 (Zf X) ∂(mu p) :=
    setIntegral_mono_set (hintΘ Θ1).integrableOn
      (Eventually.of_forall fun X => hΘ1_0 _) (Eventually.of_forall hhi')
  have hQlo : (mu p Slo).toReal ≤ Q := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hlo')
  have hQhi : Q ≤ (mu p Shi).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hhi')
  -- continuum comparisons
  have hc1 := setInt_mono_bound ν hΘ1_0 hΘ1_K hmono1 (isClosed_K2 _).measurableSet
    (isClosed_K2 _).measurableSet
  have hc2 := setInt_mono_bound ν hΘ1_0 hΘ1_K hmono2 (isClosed_K2 _).measurableSet
    (isClosed_K2 _).measurableSet
  have hu1 : (ν (K2 (g - kk d))).toReal ≤ u := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono hmono1)
  have hu2 : u ≤ (ν (K2 (g + kk (3 * d)))).toReal := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono hmono2)
  have hΘ1g : ∫ γ in K2 g, Θ1 γ ∂ν = I1 + M * u := by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    rw [integral_add (Θc.integrable ν).integrableOn (integrable_const M).integrableOn,
      setIntegral_const, smul_eq_mul, measureReal_def, mul_comm M]
  have hB1 : Pc * (I1 + M * u - 2 * M * σ - ηT) ≤ Bv + M * Q := by
    rw [hBM]
    refine le_trans ?_ hS1lo
    show Pc * _ ≤ ∫ X in Goodc ∩ {X | tr (m : ℤ) X ∈ LowWB L g 0},
      Θ1 (IPath L (tr (m : ℤ) X)) ∂(mu p)
    rw [hfut1lo]
    refine mul_le_mul_of_nonneg_left ?_ hPc
    have : ∫ γ in K2 g, Θ1 γ ∂ν - 2 * M * σ ≤ ∫ γ in K2 (g - kk d), Θ1 γ ∂ν := by
      have := hc1.2
      have h2 : 2 * M * (u - (ν (K2 (g - kk d))).toReal) ≤ 2 * M * σ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hB2 : Bv + M * Q ≤ Pc * (I1 + M * u + 2 * M * σ + ηT) := by
    rw [hBM]
    refine le_trans hS1hi ?_
    show ∫ X in Goodc ∩ {X | tr (m : ℤ) X ∈ UpWB L (g + kk (2 * d))},
      Θ1 (IPath L (tr (m : ℤ) X)) ∂(mu p) ≤ _
    rw [hfut1hi]
    refine mul_le_mul_of_nonneg_left ?_ hPc
    have : ∫ γ in K2 (g + kk (3 * d)), Θ1 γ ∂ν ≤ ∫ γ in K2 g, Θ1 γ ∂ν + 2 * M * σ := by
      have := hc2.2
      have h2 : 2 * M * ((ν (K2 (g + kk (3 * d)))).toReal - u) ≤ 2 * M * σ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hQ1 : Pc * (u - σ - ηT) ≤ Q := by
    refine le_trans ?_ hQlo
    have e : (mu p Slo).toReal = Pc * (mu p (LowWB L g 0)).toReal := by
      rw [← hfut0lo]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hPc
  have hQ2 : Q ≤ Pc * (u + σ + ηT) := by
    refine hQhi.trans ?_
    have e : (mu p Shi).toReal = Pc * (mu p (UpWB L (g + kk (2 * d)))).toReal := by
      rw [← hfut0hi]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hPc
  -- the bad term is `≤ η Q`
  have hAB : |A - Bv| ≤ (Err + κ + η) * Q := by
    have hPcr : Pc * r ≤ 2 * Q := by
      have h1 : Pc * (r / 2) ≤ Pc * (u - σ - ηT) := mul_le_mul_of_nonneg_left (by linarith) hPc
      linarith
    have hβ0 : 0 ≤ (mu p (BadF L κ)).toReal := ENNReal.toReal_nonneg
    have h2 : 2 * M * (Pc * (mu p (BadF L κ)).toReal) ≤ η * Q := by
      have h3 : Pc * (4 * M * (mu p (BadF L κ)).toReal) ≤ Pc * (η * r) :=
        mul_le_mul_of_nonneg_left hβ hPc
      nlinarith
    rw [hPBad] at hAB0
    linarith
  exact cell_arith hPc hM hMh hr hur hη hAB hB1 hB2 hQ1 hQ2 hI hsmall1 hsmall2 hσ0 hηT

end AO
end GMS
