import GMSConeTimes.FSym

/-!
# Lemma `prop-F-symmetry`: assembly

See `FSym.lean` for the statement and the outline.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FS

open XA Sheffield.Proved.IS
open scoped Classical

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-! ### The limit side -/

lemma aemeasurable_ZlimitT (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) (T : ℝ) : AEMeasurable (Zlimit B p T) P' :=
  (ContinuousMap.continuous_postcomp LmapC).measurable.comp_aemeasurable
    (Sheffield.Proved.BM.aemeasurable_bmLimitPath P' B hB _ T)

lemma fPath_zero : fPath ⟨0, by norm_num, by norm_num⟩ = 0 := by
  simp [fPath]

/-- `E Ψ(Z) > 0`, by the support theorem. -/
lemma integral_Psi_pos (Sup : Imported.BMSupport) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) :
    0 < ∫ ω, Psi (Zlimit B p 2 ω) ∂P' := by
  set K : Set PathT2 := Metric.closedBall fPath (1 / 8)
  have hK : IsClosed K := Metric.isClosed_closedBall
  have hZ := aemeasurable_ZlimitT B hB p 2
  set ν := P'.map (Zlimit B p 2)
  rw [← integral_map hZ Psi.continuous.aestronglyMeasurable]
  have hle : ∫ γ, K.indicator (1 : PathT2 → ℝ) γ ∂ν ≤ ∫ γ, Psi γ ∂ν := by
    refine integral_mono ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet)
      (Psi.integrable ν) (fun γ => ?_)
    by_cases hγ : γ ∈ K
    · rw [Set.indicator_of_mem hγ, Psi_one_of_near hγ, Pi.one_apply]
    · rw [Set.indicator_of_notMem hγ]; exact (Psi_mem γ).1
  rw [integral_indicator_one hK.measurableSet] at hle
  refine lt_of_lt_of_le ?_ hle
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hZ hK.measurableSet]
  have hpos := Sup P' B hB hind p hp 2 ⟨by norm_num, by norm_num⟩ fPath fPath_zero (1 / 16)
    (by norm_num)
  have hsub : {ω | dist (Zlimit B p 2 ω) fPath < 1 / 16} ⊆ Zlimit B p 2 ⁻¹' K := by
    intro ω hω
    have h116 : (1 / 16 : ℝ) ≤ 1 / 8 := by norm_num
    have hω' : dist (Zlimit B p 2 ω) fPath < 1 / 16 := hω
    show dist (Zlimit B p 2 ω) fPath ≤ 1 / 8
    exact le_of_lt (lt_of_lt_of_le hω' h116)
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub)))
    (measure_ne_top _ _)

lemma integral_Psi_le_one (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) :
    ∫ ω, Psi (Zlimit B p 2 ω) ∂P' ≤ 1 := by
  by_cases hint : Integrable (fun ω => Psi (Zlimit B p 2 ω)) P'
  · calc ∫ ω, Psi (Zlimit B p 2 ω) ∂P' ≤ ∫ _ω, (1 : ℝ) ∂P' :=
          integral_mono hint (integrable_const _) (fun ω => (Psi_mem _).2)
      _ = 1 := by simp
  · rw [integral_undef hint]; norm_num

/-! ### `D` at integer times on `[−2, 2]` -/

lemma mem_Icc_div2 {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : |m| ≤ 2 * n) :
    (m : ℝ) / n ∈ Set.Icc (-2 : ℝ) 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : |(m : ℝ)| ≤ 2 * n := by exact_mod_cast hm
  rw [abs_le] at hm'
  constructor
  · rw [le_div_iff₀ hn0]; linarith
  · rw [div_le_iff₀ hn0]; linarith

lemma dB_Zn2 {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℤ} (hm : |m| ≤ 2 * n)
    (b : Burger) :
    (dB X b m : ℝ) = √(n : ℝ) * crd b (ZnPath n X 2 ⟨(m : ℝ) / n, mem_Icc_div2 hn hm⟩) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have e : (n : ℝ) * ((m : ℝ) / n) = (m : ℝ) := by field_simp
  cases b <;>
  · rw [ZnPath_apply n hn X hX]
    simp only [crd, e, linInterp_int, Dint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rfl

/-! ### `P(Ga) ≥ E Ψ(Z)/2` eventually -/

lemma Ga_of_Psi {n : ℕ} (hn : 2 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hΨ : 0 < Psi (ZnPath n X 2)) : X ∈ Ga n := by
  obtain ⟨h1, h2⟩ := Psi_pos hΨ
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  refine Ga_of_walk hX fun t ht1 ht2 => ?_
  set M : ℕ := n / 2
  have hM2 : (M : ℝ) * 2 ≤ n := by
    have : M * 2 ≤ n := Nat.div_mul_le_self n 2
    exact_mod_cast this
  have htm : |t| ≤ 2 * n := by rw [abs_le]; constructor <;> omega
  have hMm : |((M : ℕ) : ℤ)| ≤ 2 * n := by rw [abs_le]; constructor <;> omega
  set τ : Set.Icc (-2 : ℝ) 2 := ⟨(t : ℝ) / n, mem_Icc_div2 hn1 htm⟩
  set σ : Set.Icc (-2 : ℝ) 2 := ⟨(((M : ℕ) : ℤ) : ℝ) / n, mem_Icc_div2 hn1 hMm⟩
  have hτ : rho1 τ = τ := by
    refine rho1_of ?_ ?_
    · show 1 ≤ (t : ℝ) / n
      rw [le_div_iff₀ hn0]; have : (n : ℝ) ≤ t := by exact_mod_cast ht1
      linarith
    · show (t : ℝ) / n ≤ 3 / 2
      rw [div_le_iff₀ hn0]
      have : (t : ℝ) ≤ M + n := by exact_mod_cast ht2
      linarith
  have hσ : rho0 σ = σ := by
    refine rho0_of ?_ ?_
    · show 0 ≤ (((M : ℕ) : ℤ) : ℝ) / n; positivity
    · show (((M : ℕ) : ℤ) : ℝ) / n ≤ 1 / 2
      rw [div_le_iff₀ hn0]; push_cast; linarith
  have hmax := h2 τ
  rw [hτ] at hmax
  have hlow := h1 σ
  rw [hσ] at hlow
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  -- pick the coordinate exceeding `1/2`
  have key : ∀ b, 1 / 2 < crd b (ZnPath n X 2 τ) → dB X b M + 1 ≤ dB X b t := by
    intro b hb
    have e1 := dB_Zn2 hn1 hX htm b
    have e2 := dB_Zn2 hn1 hX hMm b
    have hlb : crd b (ZnPath n X 2 σ) < 1 / 2 := by cases b <;> simp only [crd] <;> linarith [hlow.1, hlow.2]
    have : (dB X b M : ℝ) < dB X b t := by
      rw [e1]
      calc (dB X b ((M : ℕ) : ℤ) : ℝ) = √(n : ℝ) * crd b (ZnPath n X 2 σ) := e2
        _ < √(n : ℝ) * crd b (ZnPath n X 2 τ) := by
          apply mul_lt_mul_of_pos_left _ hsn; linarith
    have : dB X b M < dB X b t := by exact_mod_cast this
    omega
  rcases lt_max_iff.1 hmax with h | h
  · exact ⟨.H, key .H h⟩
  · exact ⟨.C, key .C h⟩

lemma eventually_Ga (p : unitInterval) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    {I : ℝ} (hI : I = ∫ ω, Psi (Zlimit B p 2 ω) ∂P') (hIpos : 0 < I) :
    ∀ᶠ n in atTop, I / 2 ≤ (mu p (Ga n)).toReal := by
  have hlim := burger_limit p 2 two_pos P' B hB hind Psi
  rw [← hI] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, I / 2 < ∫ X, Psi (ZnPath n X 2) ∂(mu p) :=
    hlim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
  refine le_trans hn.le ?_
  have hG := measurableSet_Ga n
  by_cases hint : Integrable (fun X => Psi (ZnPath n X 2)) (mu p)
  · rw [← measureReal_def, ← integral_indicator_one hG]
    refine integral_mono_ae hint ((integrable_const (μ := mu p) (1 : ℝ)).indicator hG) ?_
    filter_upwards [ae_noflex p] with X hX
    rcases (Psi_mem (ZnPath n X 2)).1.lt_or_eq with hpos | h0
    · rw [Set.indicator_of_mem (Ga_of_Psi hn2 hX hpos), Pi.one_apply]; exact (Psi_mem _).2
    · rw [← h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) X
  · rw [integral_undef hint]; exact ENNReal.toReal_nonneg

/-! ### `P(A_0(0)) → 1`, `P(Sh_0) → 0` -/

lemma A0_of_cF {p : unitInterval} :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, 1 ≤ cF (window X 1 n) → A0 X n 0 := by
  filter_upwards [ae_hasPhi p] with X hX n hn
  have hne := Kin_ne_of_cF hn
  exact ⟨hne, hX _ (Kin_spec hne).2.2.1.1⟩

lemma tendsto_A0 {p : unitInterval}
    (hinf : ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, 1 - η ≤ (mu p {X | A0 X n 0}).toReal := by
  intro η hη
  have h := tendsto_cF_le hinf 0
  have h' : ∀ᶠ n : ℕ in atTop, (mu p {X | cF (window X 1 n) ≤ 0}).toReal < η := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [h'] with n hn
  have hm : MeasurableSet {X : Seq | cF (window X 1 n) ≤ 0} :=
    (depOn_window (a := 1) (b := (n : ℤ)) (fun r => cF r ≤ 0)).measurableSet
  have hsub : {X : Seq | cF (window X 1 n) ≤ 0}ᶜ ≤ᵐ[mu p] {X | A0 X n 0} := by
    filter_upwards [A0_of_cF (p := p)] with X hX hc
    exact hX n (by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hc; omega)
  have h1 := measure_mono_ae hsub
  rw [prob_compl_eq_one_sub hm] at h1
  have h2 : (1 - mu p {X : Seq | cF (window X 1 n) ≤ 0}).toReal ≤ (mu p {X | A0 X n 0}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  linarith

lemma tendsto_Sh {p : unitInterval}
    (hinf : ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex) (L : ℕ) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, (mu p {X | Sh X n L 0}).toReal ≤ η := by
  intro η hη
  have h := tendsto_cF_le hinf L
  have h' : ∀ᶠ n : ℕ in atTop, (mu p {X | cF (window X 1 n) ≤ L}).toReal < η := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [h'] with n hn
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)) hn.le
  exact cF_le_of_Sh hX

/-! ### The expectation inequality -/

lemma sum_indicator_eq_card (R : Finset ℤ) (S : ℤ → Set Seq) (X : Seq) :
    ∑ i ∈ R, (S i).indicator (1 : Seq → ℝ) X = ((R.filter (fun i => X ∈ S i)).card : ℝ) := by
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]

lemma integrable_ind (p : unitInterval) {S : Set Seq} (hS : MeasurableSet S) :
    Integrable (S.indicator (1 : Seq → ℝ)) (mu p) :=
  (integrable_const (μ := mu p) (1 : ℝ)).indicator hS

lemma main_ineq (p : unitInterval) {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) :
    (mu p {X | A0 X n 0}).toReal - (1 - (mu p (Ga n)).toReal) - (mu p {X | Sh X n L 0}).toReal -
        (3 * (2 * ε + 1 / L) + 3 / n) ≤ (mu p {X | Aε X n ε 0}).toReal := by
  set M : ℕ := n / 2
  set R := Finset.Icc (1 : ℤ) M
  have hRcard : (R.card : ℝ) = M := by simp [R]
  set SA : ℤ → Set Seq := fun i => {X | A0 X n i}
  set SE : ℤ → Set Seq := fun i => {X | Aε X n ε i}
  set SS : ℤ → Set Seq := fun i => {X | Sh X n L i}
  have hSA : ∀ i, SA i = {X | tr i X ∈ {X | A0 X n 0}} := fun i => by
    ext X; simp only [SA, Set.mem_ofPred_eq]; exact A0_tr X n i
  have hSE : ∀ i, SE i = {X | tr i X ∈ {X | Aε X n ε 0}} := fun i => by
    ext X; simp only [SE, Set.mem_ofPred_eq]; exact Aε_tr X n ε i
  have hSS : ∀ i, SS i = {X | tr i X ∈ {X | Sh X n L 0}} := fun i => by
    ext X; simp only [SS, Set.mem_ofPred_eq]; exact Sh_tr X n L i
  have mA : ∀ i, MeasurableSet (SA i) := fun i => by
    rw [hSA]; exact measurable_tr i (measurableSet_A0 n)
  have mE : ∀ i, MeasurableSet (SE i) := fun i => by
    rw [hSE]; exact measurable_tr i (measurableSet_Aε n ε)
  have mS : ∀ i, MeasurableSet (SS i) := fun i => by
    rw [hSS]; exact measurable_tr i (measurableSet_Sh n L)
  have pA : ∀ i, mu p (SA i) = mu p {X | A0 X n 0} := fun i => by
    rw [hSA]; exact measure_tr_eq p i (measurableSet_A0 n)
  have pE : ∀ i, mu p (SE i) = mu p {X | Aε X n ε 0} := fun i => by
    rw [hSE]; exact measure_tr_eq p i (measurableSet_Aε n ε)
  have pS : ∀ i, mu p (SS i) = mu p {X | Sh X n L 0} := fun i => by
    rw [hSS]; exact measure_tr_eq p i (measurableSet_Sh n L)
  have mG := measurableSet_Ga n
  set C : ℝ := (2 * ε + 1 / L) * n + 1
  -- pointwise inequality
  have hpt : ∀ X, (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) - M * (Ga n)ᶜ.indicator 1 X -
      (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) - C ≤ ∑ i ∈ R, (SE i).indicator 1 X := by
    intro X
    rw [sum_indicator_eq_card, sum_indicator_eq_card, sum_indicator_eq_card]
    have hC0 : 0 ≤ C := by positivity
    by_cases hX : X ∈ Ga n
    · rw [Set.indicator_of_notMem (by simpa using hX), mul_zero, sub_zero]
      have := count_bad (X := X) (n := n) (M := M) (Nat.div_le_self n 2) hε0 hε1 hL hX
      have e1 : (R.filter (fun i => X ∈ SA i)) = R.filter (A0 X n) := rfl
      have e2 : (R.filter (fun i => X ∈ SE i)) = R.filter (Aε X n ε) := rfl
      have e3 : (R.filter (fun i => X ∈ SS i)) = R.filter (Sh X n L) := rfl
      rw [e1, e2, e3]
      linarith
    · rw [Set.indicator_of_mem (by simpa using hX), Pi.one_apply, mul_one]
      have hle : ((R.filter (fun i => X ∈ SA i)).card : ℝ) ≤ M := by
        rw [← hRcard]; exact_mod_cast Finset.card_filter_le _ _
      have h0 : (0 : ℝ) ≤ (R.filter (fun i => X ∈ SS i)).card := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (R.filter (fun i => X ∈ SE i)).card := Nat.cast_nonneg _
      linarith
  -- integrate
  have iA : Integrable (fun X => ∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mA i)
  have iE : Integrable (fun X => ∑ i ∈ R, (SE i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mE i)
  have iS : Integrable (fun X => ∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) (mu p) :=
    integrable_finsetSum _ fun i _ => integrable_ind p (mS i)
  have iG : Integrable (fun X => (M : ℝ) * (Ga n)ᶜ.indicator 1 X) (mu p) :=
    (integrable_ind p mG.compl).const_mul _
  have iL : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (Ga n)ᶜ.indicator 1 X - (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X) - C) (mu p) :=
    ((iA.sub iG).sub iS).sub (integrable_const C)
  have hint := integral_mono iL iE hpt
  have iAG : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (Ga n)ᶜ.indicator 1 X) (mu p) := iA.sub iG
  have iAGS : Integrable (fun X => (∑ i ∈ R, (SA i).indicator (1 : Seq → ℝ) X) -
      M * (Ga n)ᶜ.indicator 1 X - (∑ i ∈ R, (SS i).indicator (1 : Seq → ℝ) X)) (mu p) := iAG.sub iS
  rw [integral_sub iAGS (integrable_const C), integral_sub iAG iS, integral_sub iA iG,
    integral_const_mul, integral_finsetSum _ (fun i _ => integrable_ind p (mA i)),
    integral_finsetSum _ (fun i _ => integrable_ind p (mS i)),
    integral_finsetSum _ (fun i _ => integrable_ind p (mE i)), integral_indicator_one mG.compl,
    integral_const] at hint
  simp only [integral_indicator_one (mA _), integral_indicator_one (mE _),
    integral_indicator_one (mS _), measureReal_def, pA, pE, pS, Finset.sum_const, nsmul_eq_mul,
    hRcard, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  rw [prob_compl_eq_one_sub mG, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one] at hint
  -- divide by `M ≥ n/3`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM3 : (n : ℝ) ≤ 3 * M := by
    have : n ≤ 3 * M := by omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by linarith
  have hCM : C ≤ M * (3 * (2 * ε + 1 / L) + 3 / n) := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h2 : 0 ≤ 2 * ε + 1 / (L : ℝ) := by positivity
    have : M * (3 * (2 * ε + 1 / L) + 3 / n) = 3 * M * (2 * ε + 1 / L) + 3 * M / n := by ring
    rw [this]
    have h3 : (1 : ℝ) ≤ 3 * M / n := by rw [le_div_iff₀ hn0]; linarith
    have h4 : (2 * ε + 1 / L) * n ≤ 3 * M * (2 * ε + 1 / L) := by nlinarith
    simp only [C]; linarith
  set a := (mu p {X | A0 X n 0}).toReal
  set e := (mu p {X | Aε X n ε 0}).toReal
  set g := (mu p (Ga n)).toReal
  set sh := (mu p {X | Sh X n L 0}).toReal
  have key : (M : ℝ) * (a - (1 - g) - sh - (3 * (2 * ε + 1 / L) + 3 / n)) ≤ M * e := by
    have : (M : ℝ) * a - M * (1 - g) - M * sh - C ≤ M * e := by linarith
    nlinarith
  exact le_of_mul_le_mul_left key hM0

/-! ### Lemma `prop-F-symmetry` -/

/-- **Lemma `prop-F-symmetry`** (conditional on Shimura's results and the Brownian support
theorem). -/
theorem F_symmetry (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 / 3 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ n0 : ℕ, ∀ ε, 0 < ε → ε ≤ ε0 →
      ∀ n, n0 ≤ n → 3 * q0 ≤ (mu p {X | Aε X n ε 0}).toReal := by
  set I := ∫ ω, Psi (Zlimit B p 2 ω) ∂P'
  have hI0 : 0 < I := integral_Psi_pos Sup B hB hind p hp
  have hI1 : I ≤ 1 := integral_Psi_le_one B p
  set q := I / 2 with hq
  have hq0 : 0 < q := by positivity
  have hinf := XA.infinite_flex_of_shimura Shi Shi2 B hB hind p hp0 hp
  obtain ⟨L, hL⟩ := exists_nat_gt (48 / q)
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLq : 3 / (L : ℝ) ≤ q / 16 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    rw [div_lt_iff₀ hq0] at hL
    nlinarith
  set ε0 := min 1 (q / 96)
  have hε0 : 0 < ε0 := lt_min one_pos (by positivity)
  have hev := (eventually_Ga p B hB hind rfl hI0).and ((tendsto_A0 hinf (q / 8) (by positivity)).and
    ((tendsto_Sh hinf L (q / 8) (by positivity)).and (eventually_ge_atTop (max 3 ⌈24 / q⌉₊))))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  refine ⟨q / 6, by positivity, by linarith, ε0, hε0, n0, fun ε hε hεε n hn => ?_⟩
  obtain ⟨hG, hA, hS, hN⟩ := hn0 n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hN
  have hn24 : (24 / q : ℝ) ≤ n := by
    have := (Nat.le_ceil (24 / q)).trans (by exact_mod_cast (le_max_right _ _).trans hN :
      (⌈24 / q⌉₊ : ℝ) ≤ n)
    exact this
  have hn0' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3n : 3 / (n : ℝ) ≤ q / 8 := by
    rw [div_le_div_iff₀ hn0' (by norm_num)]
    rw [div_le_iff₀ hq0] at hn24
    linarith
  have hε1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have hεq : 6 * ε ≤ q / 16 := by have := hεε.trans (min_le_right _ _); linarith
  have hmain := main_ineq p hn3 hε.le hε1 hL1
  have hG' : q ≤ (mu p (Ga n)).toReal := by rw [hq]; exact hG
  have : 3 * (2 * ε + 1 / (L : ℝ)) + 3 / n ≤ q / 16 + q / 16 + q / 8 := by
    have : 3 * (2 * ε + 1 / (L : ℝ)) = 6 * ε + 3 / L := by ring
    rw [this]; linarith
  linarith

end FS
end GMS
