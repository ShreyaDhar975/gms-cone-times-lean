import GMSConeTimes.AppSym

/-!
# Appendix A: the analogue of Lemma `prop-K-regularity` for pre-burger intervals

`GB n ε`: `K = KinB X 0 n ≠ 0` and `X(K+1, −1)` (`= X(−P_n, −1)`) has at least `ε √(−K)` burgers
of each type. **`K_regB`**: `P(GB n ε) ≥ 2 q₀` for small `ε` and large `n`.

Proof (mirror of `K_regularity`). On `A_n(ε')` (Lemma `prop-ancestor-symmetry`) `φ̄(K) ≥ ε' (−K)`,
so `X(K+1, m')` has no orders for `m' = ⌊ε'(−K)⌋ − 1`; hence the future word `X(1, m')` has at most
`cB_b(X(K+1, 0)) ≤ cB_b(X(K+1,−1)) + 1` orders of type `b` (`noOrd_uv`; no condition on `F`s is
needed: future `F`s only consume past burgers). The future is independent of `K`, and a word of
length `m'` has fewer than `c √m'` orders of a type with small probability (`few_orders_small`:
the walk then stays above `−2c` on `[0,1]`, and `P(min_{[0,1]} Z_b ≥ −3c) → 0` as `c → 0` by
`Imported.MinCDFCont` for the permuted family `Bs B`, which turns positive times into negative ones).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

/-! ### Words -/

/-- If `reduce (u ++ v)` has no orders, the `b`-orders of `v` are filled by `b`-burgers of `u`. -/
lemma noOrd_uv (u v : List Sym) (h : (reduce (u ++ v)).orders = []) (b : Burger) :
    cO (reduce v) b ≤ cB (reduce u) b := by
  have h1 := PS.foldD b (reduce v).orders (reduce u)
  rw [reduce_uv] at h
  simp only at h
  rw [h] at h1
  simp only [List.count_nil, zero_add] at h1
  simp only [cO]
  omega

lemma cB_step_le (r : Reduced) (x : Sym) (b : Burger) : cB (Reduced.step r x) b ≤ cB r b + 1 := by
  cases x with
  | burger b' =>
    simp only [Reduced.step, cB, List.count_append]
    have : List.count b [b'] ≤ 1 := by rw [List.count_singleton']; split_ifs <;> simp
    omega
  | order c =>
    show cB (r.fill (.ord c)) b ≤ cB r b + 1
    rcases XA.fill_cases r (.ord c) with ⟨y, -, -, hc⟩ | ⟨-, -, hb⟩
    · have := hc b; split_ifs at this <;> omega
    · simp [cB, hb]
  | flex =>
    show cB (r.fill .flex) b ≤ cB r b + 1
    rcases XA.fill_cases r .flex with ⟨y, -, -, hc⟩ | ⟨-, -, hb⟩
    · have := hc b; split_ifs at this <;> omega
    · simp [cB, hb]

/-! ### The functional `N_b(γ) = (−min_{[0,1]} γ_b)⁺` -/

def Nm (b : Burger) (γ : PathT) : ℝ := ‖(negC b).comp (γ.comp rhoP)‖

lemma continuous_Nm (b : Burger) : Continuous (Nm b) :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp (negC b)).comp
    (ContinuousMap.continuous_precomp rhoP))

lemma Nm_apply (b : Burger) (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) :
    (negC b).comp (γ.comp rhoP) t = max 0 (-crd b (γ (rhoP t))) := rfl

lemma Nm_le {b : Burger} {γ : PathT} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) → -c ≤ crd b (γ t)) : Nm b γ ≤ c := by
  refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
  rw [Nm_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  refine max_le hc ?_
  have := h (rhoP t) (le_max_right _ _)
  linarith

lemma crd_ge_of_Nm_lt {b : Burger} {γ : PathT} {c : ℝ} (h : Nm b γ < c) (t : Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ (t : ℝ)) : -c < crd b (γ t) := by
  have := (ContinuousMap.norm_coe_le_norm ((negC b).comp (γ.comp rhoP)) t).trans_lt h
  rw [Nm_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at this
  have hrt : rhoP t = t := Subtype.ext (max_eq_left ht)
  rw [hrt] at this
  linarith [le_max_right 0 (-crd b (γ t))]

/-- `Φ(γ) = clamp((3c − N_b(γ))/c)`. -/
def PhiNm (b : Burger) (c : ℝ) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => GMS.clamp01 ((3 * c - Nm b γ) / c),
      continuous_clamp01.comp ((continuous_const.sub (continuous_Nm b)).div_const _)⟩ 1
    (fun x y => by
      have h1 := clamp01_nonneg ((3 * c - Nm b x) / c)
      have h2 := clamp01_le_one ((3 * c - Nm b x) / c)
      have h3 := clamp01_nonneg ((3 * c - Nm b y) / c)
      have h4 := clamp01_le_one ((3 * c - Nm b y) / c)
      rw [Real.dist_eq, abs_le]
      exact ⟨by simp only [ContinuousMap.coe_mk]; linarith, by simp only [ContinuousMap.coe_mk]; linarith⟩)

lemma PhiNm_apply (b : Burger) (c : ℝ) (γ : PathT) :
    PhiNm b c γ = GMS.clamp01 ((3 * c - Nm b γ) / c) := rfl

/-! ### The walk bound -/

lemma crd_Zn_ge {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {C : ℝ}
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ n → -C ≤ dB X b j) (t : Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) :
    -C / √(n : ℝ) ≤ crd b (ZnPath n X 1 t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [ZnPath_apply n hn X hX, KR.crd_smul]
  unfold linInterp
  rw [KR.crd_add, KR.crd_smul, KR.crd_smul, KR.crd_Dint, KR.crd_Dint]
  set x : ℝ := n * t
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ n := by have := t.2.2; nlinarith
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0
  have hfln : ⌊x⌋ ≤ n := Int.floor_le_iff.2 (by push_cast; linarith)
  have e1 := h ⌊x⌋ hfl0 hfln
  have e2 : Int.fract x ≠ 0 → -C ≤ dB X b (⌊x⌋ + 1) := fun hf => by
    have hlt : ⌊x⌋ < (n : ℤ) := by
      by_contra hge; push Not at hge
      have h1 : (n : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hge
      have h2 := Int.floor_le x
      have hxn : x = n := le_antisymm hx1 (by linarith)
      apply hf; rw [hxn]; exact Int.fract_natCast n
    exact h _ (by omega) (by omega)
  have hcomb : -C ≤ (1 - Int.fract x) * (dB X b ⌊x⌋ : ℝ) + Int.fract x * dB X b (⌊x⌋ + 1) := by
    by_cases hf : Int.fract x = 0
    · rw [hf]; simp; exact_mod_cast e1
    · have e2' : -C ≤ (dB X b (⌊x⌋ + 1) : ℝ) := by exact_mod_cast e2 hf
      have e1' : -C ≤ (dB X b ⌊x⌋ : ℝ) := by exact_mod_cast e1
      nlinarith
  rw [div_le_iff₀ hsq]
  have : (√(n : ℝ))⁻¹ * ((1 - Int.fract x) * (dB X b ⌊x⌋ : ℝ) + Int.fract x * dB X b (⌊x⌋ + 1)) *
      √(n : ℝ) = (1 - Int.fract x) * (dB X b ⌊x⌋ : ℝ) + Int.fract x * dB X b (⌊x⌋ + 1) := by
    field_simp
  linarith

/-- `−D_b(j) ≤ cO_b + cF` of `X(1, m)` for `j ∈ [0, m]`. -/
lemma neg_dB_le {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {m : ℕ} {j : ℤ} (hj0 : 0 ≤ j)
    (hjm : j ≤ m) :
    -(dB X b j : ℝ) ≤ (cO (window X 1 m) b : ℝ) + cF (window X 1 m) := by
  have h1 := cO_add_cF_ge hX b 1 j.toNat
  rw [show (1 : ℤ) + (j.toNat : ℤ) - 1 = j by omega, show (1 : ℤ) - 1 = 0 by ring, dB_zero] at h1
  have hsplit := Sheffield.Proved.segment_append X 1 j m (by omega) (by omega)
  have hO : cO (window X 1 j) b ≤ cO (window X 1 m) b := by
    rcases eq_or_lt_of_le hjm with h | h
    · rw [h]
    · have := cO_le_uv (segment X 1 j) (segment X (j + 1) m) b
      unfold window; rwa [← hsplit] at this
  have hF : cF (window X 1 j) ≤ cF (window X 1 m) := by
    rcases eq_or_lt_of_le hjm with h | h
    · rw [h]
    · have := cF_le_uv (segment X 1 j) (segment X (j + 1) m)
      unfold window; rwa [← hsplit] at this
  have hO' : (cO (window X 1 j) b : ℝ) ≤ cO (window X 1 m) b := by exact_mod_cast hO
  have hF' : (cF (window X 1 j) : ℝ) ≤ cF (window X 1 m) := by exact_mod_cast hF
  push_cast at h1
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma Bs_Bs (B : Fin 4 → ℝ≥0 → Ω' → ℝ) : Bs (Bs B) = B := by
  funext i; fin_cases i <;> simp [Bs, sig]

/-- `P(min_{[0,1]} Z_b ≥ −a)` is small for small `a`. -/
lemma minPos_small (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (b : Burger) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
      -a ≤ crd b (Zlimit B p 1 ω t)}).toReal ≤ η := by
  set B' := Bs B
  have hB' := hB_s hB
  have hind' := hind_s hind
  have hcont := MC P' B' hB' hind' p hp b
  set F : ℝ → ℝ := fun a => (P' {ω | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
    -a ≤ crd b (Zlimit B' p 1 ω t)}).toReal
  -- `F(a) = 0` for `a < 0`
  have h0 : ∀ᵐ ω ∂P', ∀ i, B' i 0 ω = 0 := ae_all_iff.2 fun i => (hB' i).eval_zero_ae_eq_zero
  have hc0 := Sheffield.Proved.BM.ae_bmRaw_continuous P' B' hB' (alpha p) 1
  have hZ0 : ∀ᵐ ω ∂P', Zlimit B' p 1 ω ⟨0, by norm_num, by norm_num⟩ = 0 := by
    filter_upwards [h0, hc0] with ω hω0 hωc
    simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw B' _ 1 ω hωc]
    unfold Sheffield.Proved.BM.bmRaw
    simp [hω0, Lmap]
  have hneg : ∀ a < 0, F a = 0 := fun a ha => by
    simp only [F]
    rw [ENNReal.toReal_eq_zero_iff]; left
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hZ0)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro h
    have := hω ⟨0, by norm_num, by norm_num⟩ le_rfl
    rw [h] at this
    cases b <;> simp [crd] at this <;> linarith
  have hF0 : F 0 = 0 := by
    have h1 : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto F (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun a ha => (hneg a ha).symm)
    exact tendsto_nhds_unique h1 h2
  obtain ⟨a, ha, hFa⟩ : ∃ a, 0 < a ∧ F a ≤ η := by
    have := (hcont.tendsto 0)
    rw [hF0] at this
    obtain ⟨δ, hδ, hδF⟩ := Metric.tendsto_nhds_nhds.1 this η hη
    refine ⟨δ / 2, by positivity, ?_⟩
    have := hδF (show dist (δ / 2) 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  refine ⟨a, ha, le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) hFa⟩
  -- positive times of `Z(B)` are negative times of `Z(Bs B)`
  have hneg' := Zlimit_neg B' hB' p
  rw [Bs_Bs] at hneg'
  refine measure_mono_ae ?_
  filter_upwards [hneg'] with ω hω hpos s hs
  have h1 := hpos ⟨-(s : ℝ), neg_mem⟩ (by show (0 : ℝ) ≤ -(s : ℝ); linarith)
  have h2 := hω ⟨-(s : ℝ), neg_mem⟩ (by show (0 : ℝ) ≤ -(s : ℝ); linarith)
  have e : (⟨-((⟨-(s : ℝ), neg_mem⟩ : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ : Set.Icc (-1 : ℝ) 1) = s :=
    Subtype.ext (by simp)
  rw [e] at h2
  rw [h2]; exact h1

lemma integral_le_closed (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) (Φ : PathT →ᵇ ℝ) (hΦ1 : ∀ γ, Φ γ ≤ 1) (K : Set PathT) (hK : IsClosed K)
    (hK0 : ∀ γ, γ ∉ K → Φ γ ≤ 0) :
    ∫ ω, Φ (Zlimit B p 1 ω) ∂P' ≤ (P' (Zlimit B p 1 ⁻¹' K)).toReal := by
  have hZ := aemeasurable_Zlimit B hB p
  set ν := P'.map (Zlimit B p 1)
  rw [← integral_map hZ Φ.continuous.aestronglyMeasurable]
  have hle : ∫ γ, Φ γ ∂ν ≤ ∫ γ, K.indicator (1 : PathT → ℝ) γ ∂ν := by
    refine integral_mono (Φ.integrable ν)
      ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet) (fun γ => ?_)
    by_cases hγ : γ ∈ K
    · rw [Set.indicator_of_mem hγ, Pi.one_apply]; exact hΦ1 γ
    · rw [Set.indicator_of_notMem hγ]; exact hK0 γ hγ
  rw [integral_indicator_one hK.measurableSet, measureReal_def,
    Measure.map_apply_of_aemeasurable hZ hK.measurableSet] at hle
  exact hle

/-- **Few orders are unlikely**: `P(X(1,m)` has fewer than `c √m` orders of type `b`) is small. -/
theorem few_orders_small (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (b : Burger) {η : ℝ}
    (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      (mu p {X | (cO (window X 1 m) b : ℝ) < c * √(m : ℝ)}).toReal ≤ η := by
  obtain ⟨a, ha, hmin⟩ := minPos_small MC B hB hind p hp b (η := η / 4) (by positivity)
  set c := a / 3
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  set Φ := PhiNm b c
  have hΦ0 : ∀ γ, 0 ≤ Φ γ := fun γ => clamp01_nonneg _
  have hΦ1 : ∀ γ, Φ γ ≤ 1 := fun γ => clamp01_le_one _
  have hlim := burger_limit p 1 one_pos P' B hB hind Φ
  set I := ∫ ω, Φ (Zlimit B p 1 ω) ∂P'
  -- the limit is small
  have hI : I ≤ η / 4 := by
    set K : Set PathT := {γ | ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) → -a ≤ crd b (γ t)}
    have hK : IsClosed K := by
      simp only [K, Set.setOf_forall]
      refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      exact (crdC b).continuous.comp (continuous_eval_const t)
    have h1 := integral_le_closed B hB p Φ hΦ1 K hK fun γ hγ => by
      by_contra hpos
      push Not at hpos
      have hN : Nm b γ < 3 * c := by
        rw [PhiNm_apply] at hpos
        have := pos_of_clamp01_pos hpos
        rw [lt_div_iff₀ hc, zero_mul] at this; linarith
      exact hγ fun t ht => by
        have := crd_ge_of_Nm_lt hN t ht
        simp only [c] at this; linarith
    exact h1.trans hmin
  -- few flexible orders
  set ν := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hν1 : ν < 1 / 2 := by simp only [ν]; linarith
  have hν2 : coneMu' p < ν := by simp only [ν]; linarith
  obtain ⟨Cf, hCf⟩ := XA.few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hν2 1
  have hpow := pow_add_one_le hν1 (show 0 < c by positivity)
  have hCfm : ∀ᶠ m : ℕ in atTop, |Cf| * (m : ℝ) ^ (-(1 : ℕ) : ℝ) ≤ η / 2 := by
    have := ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp tendsto_natCast_atTop_atTop).const_mul
      (|Cf|)
    rw [mul_zero] at this
    filter_upwards [this.eventually (ge_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with m hm
    simpa using hm
  have hev := hlim.eventually (ge_mem_nhds (show I < η / 2 by linarith))
  filter_upwards [hev, hpow, hCfm, eventually_ge_atTop 1] with m hm1 hm2 hm3 hm4
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm4
  set T : Set Seq := {X | (cO (window X 1 m) b : ℝ) < c * √(m : ℝ)}
  set S2 : Set Seq := {X | ∃ i ≥ m, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex}
  set S1 : Set Seq := {X | (cO (window X 1 m) b : ℝ) < c * √(m : ℝ) ∧
    ((window X 1 m).orders.count .flex : ℝ) < (m : ℝ) ^ ν}
  have hT : T ⊆ S1 ∪ S2 := by
    intro X hX
    by_cases hF : ((window X 1 m).orders.count .flex : ℝ) < (m : ℝ) ^ ν
    · exact Or.inl ⟨hX, hF⟩
    · push Not at hF; exact Or.inr ⟨m, le_rfl, hF⟩
  have hS1m : MeasurableSet S1 :=
    (depOn_window (a := 1) (b := (m : ℤ)) (fun r => (cO r b : ℝ) < c * √(m : ℝ) ∧
      (r.orders.count .flex : ℝ) < (m : ℝ) ^ ν)).measurableSet
  -- on `S1`, `Φ(Zᵐ) = 1`
  have hS1 : (mu p S1).toReal ≤ ∫ X, Φ (ZnPath m X 1) ∂(mu p) := by
    have hint : Integrable (fun X => Φ (ZnPath m X 1)) (mu p) :=
      Integrable.of_bound ((Φ.continuous.measurable.comp ((ContinuousMap.continuous_postcomp LmapC).measurable.comp (Sheffield.Proved.BM.measurable_rescaledPath _ 1))).aestronglyMeasurable)
        1 (Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 _)]; exact hΦ1 _)
    rw [← measureReal_def, ← integral_indicator_one hS1m]
    refine integral_mono_ae ((integrable_const (μ := mu p) (1 : ℝ)).indicator hS1m) hint ?_
    filter_upwards [ae_noflex p] with X hX
    by_cases hXS : X ∈ S1
    · rw [Set.indicator_of_mem hXS, Pi.one_apply]
      obtain ⟨h1, h2⟩ := hXS
      have hcF : (cF (window X 1 m) : ℝ) < c * √(m : ℝ) := by
        have : (cF (window X 1 m) : ℝ) = ((window X 1 m).orders.count .flex : ℝ) := rfl
        rw [this]; linarith
      have hwalk : ∀ j : ℤ, 0 ≤ j → j ≤ m → -(2 * c * √(m : ℝ)) ≤ dB X b j := fun j hj0 hjm => by
        have := neg_dB_le hX b hj0 hjm (m := m)
        have : -(dB X b j : ℝ) ≤ 2 * c * √(m : ℝ) := by linarith
        linarith
      have hN : Nm b (ZnPath m X 1) ≤ 2 * c := by
        refine Nm_le (by positivity) fun t ht => ?_
        have := crd_Zn_ge hm4 hX b hwalk t ht
        have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
        have e : -(2 * c * √(m : ℝ)) / √(m : ℝ) = -(2 * c) := by field_simp
        rw [e] at this; exact this
      have : Φ (ZnPath m X 1) = 1 := by
        rw [PhiNm_apply]; refine clamp01_of_one_le ?_
        rw [le_div_iff₀ hc]; linarith
      rw [this]
    · rw [Set.indicator_of_notMem hXS]; exact hΦ0 _
  have hS2 : (mu p S2).toReal ≤ η / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCf m hm4)
    rw [ENNReal.toReal_ofReal'] at h1
    refine h1.trans (max_le ?_ (by positivity))
    have : Cf * (m : ℝ) ^ (-(1 : ℕ) : ℝ) ≤ |Cf| * (m : ℝ) ^ (-(1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    exact this.trans hm3
  calc (mu p T).toReal ≤ (mu p (S1 ∪ S2)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hT)
    _ ≤ (mu p S1).toReal + (mu p S2).toReal := measureReal_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hS1.trans hm1) hS2
    _ = η := by ring

/-! ### The analogue of `prop-K-regularity` -/

/-- `G_n(ε)`: `X(K+1, −1)` has at least `ε √(−K)` burgers of each type. -/
def GB (n : ℕ) (ε : ℝ) : Set Seq :=
  {X | KinB X 0 n ≠ 0 ∧ ∀ b, ε * √(-(KinB X 0 n : ℝ)) ≤ cB (window X (KinB X 0 n + 1) (-1)) b}

/-- The future event: `X(1, ⌊ε'k⌋ − 1)` has few orders of some type. -/
def FB (ε ε' : ℝ) (k : ℕ) : Set Seq :=
  {X | ∃ b, (cO (window X 1 ((⌊ε' * k⌋₊ - 1 : ℕ) : ℤ)) b : ℝ) < ε * √(k : ℝ) + 1}

lemma incl_pastB {X : Seq} {n : ℕ} {ε ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' < 1)
    (hA : AεB X n ε' 0) (hG : X ∉ GB n ε) : X ∈ FB ε ε' (-KinB X 0 n).toNat := by
  obtain ⟨hA0, hineq⟩ := hA
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0B_facts hA0
  set K := KinB X 0 n
  have hK : ((-K).toNat : ℤ) = -K := Int.toNat_of_nonneg (by omega)
  have hKr : (((-K).toNat : ℕ) : ℝ) = -(K : ℝ) := by
    have : (((-K).toNat : ℕ) : ℝ) = ((-K : ℤ) : ℝ) := by exact_mod_cast hK
    rw [this]; push_cast; ring
  simp only [GB, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hG
  obtain ⟨b, hb⟩ := hG hA0.1
  refine ⟨b, ?_⟩
  set k : ℕ := (-K).toNat
  set m' : ℕ := ⌊ε' * k⌋₊ - 1
  have hk1 : (1 : ℝ) ≤ k := by rw [show (k : ℝ) = -(K : ℝ) from hKr]; exact_mod_cast (show 1 ≤ -K by omega)
  have hφ0 : (0 : ℝ) ≤ phiB X K := by exact_mod_cast a4
  have hφk : ε' * k ≤ phiB X K := by
    have h := hineq
    simp only [Int.cast_zero, sub_zero] at h
    rw [show (k : ℝ) = -(K : ℝ) from hKr]
    nlinarith
  have hm'φ : (m' : ℤ) + 1 ≤ phiB X K := by
    have h1 : ((m' : ℕ) : ℝ) + 1 ≤ ε' * k ∨ m' = 0 := by
      by_cases h0 : ⌊ε' * k⌋₊ = 0
      · right; simp [m', h0]
      · left
        have := Nat.floor_le (show 0 ≤ ε' * k by positivity)
        have : ((m' : ℕ) : ℝ) = (⌊ε' * k⌋₊ : ℝ) - 1 := by
          simp only [m']; rw [Nat.cast_sub (by omega)]; simp
        linarith
    rcases h1 with h1 | h1
    · have : ((m' : ℤ) : ℝ) + 1 ≤ (phiB X K : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · rw [h1]
      have : (0 : ℝ) < phiB X K := lt_of_lt_of_le (by positivity) hφk
      have : (0 : ℤ) < phiB X K := by exact_mod_cast this
      omega
  have happ : AppB X ((m' : ℤ) + 1) K := (appB_iff (by omega) a3 a5).2 hm'φ
  have hw := happ.2
  rw [show (m' : ℤ) + 1 - 1 = m' by ring] at hw
  have hseg := Sheffield.Proved.segment_append X (K + 1) 0 m' (by omega) (by omega)
  rw [show (0 : ℤ) + 1 = 1 by ring] at hseg
  have hw' : (reduce (segment X (K + 1) 0 ++ segment X 1 m')).orders = [] := by
    rw [← hseg]; exact hw
  have h1 := noOrd_uv _ _ hw' b
  have hstep := window_succ_gen X (a := K + 1) (b := -1) (by omega)
  rw [show (-1 : ℤ) + 1 = 0 by ring] at hstep
  have h2 := cB_step_le (window X (K + 1) (-1)) (X 0) b
  rw [← hstep] at h2
  have h3 : (cO (window X 1 m') b : ℝ) ≤ cB (window X (K + 1) (-1)) b + 1 := by
    have : cO (window X 1 m') b ≤ cB (window X (K + 1) (-1)) b + 1 := h1.trans h2
    exact_mod_cast this
  change (cB (window X (K + 1) (-1)) b : ℝ) < ε * √(-(K : ℝ)) at hb
  rw [← hKr] at hb
  linarith

lemma noNO_of_KinB_small {X : Seq} {n L : ℕ} (hne : KinB X 0 n ≠ 0) (hK : -KinB X 0 n < L) :
    X ∈ NoNO L n := by
  intro j hj1 hj2 hw
  have hj0 : 1 ≤ j := by
    by_contra h0; push Not at h0
    have : j = 0 := by omega
    subst this
    have := (KinB_spec hne).2.1; omega
  have hP : PreB X (-(j : ℤ) - 1) := by
    obtain ⟨c, hc⟩ := burger_of_noOrd (by omega) hw
    exact ⟨c, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring]; exact hc⟩
  have happ : AppB X 0 (-(j : ℤ) - 1) :=
    ⟨hP, by rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]; exact hw⟩
  have := (KinB_spec hne).2.2.2 _ (by omega) (by omega) happ
  omega

/-- **The analogue of Lemma `prop-K-regularity`** for pre-burger intervals. -/
theorem K_regB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 / 3 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ n0 : ℕ, ∀ ε, 0 < ε → ε ≤ ε0 →
      ∀ n, n0 ≤ n → 2 * q0 ≤ (mu p (GB n ε)).toReal := by
  obtain ⟨q0, hq0, hq03, εF, hεF, nF, hFS⟩ := ancestor_symmetry Shi Shi2 Sup B hB hind p hp0 hp
  set ε' := min εF (1 / 2)
  have hε' : 0 < ε' := lt_min hεF (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set α := q0 / 3
  have hα : 0 < α := by positivity
  obtain ⟨cH, hcH, hH⟩ := few_orders_small Shi Shi2 MC B hB hind p hp0 hp .H (η := α / 4)
    (by positivity)
  obtain ⟨cC, hcC, hC⟩ := few_orders_small Shi Shi2 MC B hB hind p hp0 hp .C (η := α / 4)
    (by positivity)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hH.and hC)
  set c := min cH cC
  have hc : 0 < c := lt_min hcH hcC
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((2 * M1 + 8 / c ^ 2 + 8) / ε')
  set k1 := max k0 1
  have hk1pos : 1 ≤ k1 := le_max_right _ _
  have hno := XA.infinite_noOrder_of_shimura Shi Shi2 B hB hind p hp0 hp
  have hdecay : ∀ᶠ n : ℕ in atTop, (mu p (NoNO k1 n)).toReal ≤ α := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_NoNO hno k1)
    rw [ENNReal.toReal_zero] at this
    exact (this.eventually (gt_mem_nhds hα)).mono fun n hn => hn.le
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 hdecay
  refine ⟨q0, hq0, hq03, c * √ε' / 4, by positivity, max nF n2, fun ε hε hεε n hn => ?_⟩
  have hnF : nF ≤ n := (le_max_left _ _).trans hn
  have hn2' : n2 ≤ n := (le_max_right _ _).trans hn
  have hAε := hFS ε' hε' (min_le_left _ _) n hnF
  set E1 := NoNO k1 n
  set E3 := ⋃ k ∈ Finset.Icc k1 n, ({X : Seq | KinB X 0 n = -(k : ℤ)} ∩ FB ε ε' k)
  have hincl : {X | AεB X n ε' 0} ⊆ GB n ε ∪ (E1 ∪ E3) := by
    intro X hX
    by_cases hXG : X ∈ GB n ε
    · exact Or.inl hXG
    right
    have hne := hX.1.1
    obtain ⟨a1, a2, -⟩ := A0B_facts hX.1
    by_cases hsmall : -KinB X 0 n < k1
    · exact Or.inl (noNO_of_KinB_small hne hsmall)
    push Not at hsmall
    set K := KinB X 0 n
    have hK : (((-K).toNat : ℕ) : ℤ) = -K := Int.toNat_of_nonneg (by omega)
    refine Or.inr (Set.mem_biUnion (x := (-K).toNat) ?_ ⟨by
      simp only [Set.mem_ofPred_eq]; omega, incl_pastB hε' hε'1 hX hXG⟩)
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have hE1 : (mu p E1).toReal ≤ α := hn2 n hn2'
  have hFB : ∀ k : ℕ, k1 ≤ k → (mu p (FB ε ε' k)).toReal ≤ α / 2 := by
    intro k hk
    set m' := ⌊ε' * k⌋₊ - 1
    have hkk0 : (k0 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
    have hk0' : (2 * M1 + 8 / c ^ 2 + 8) / ε' < k0 := hk0
    have hεk : 2 * M1 + 8 / c ^ 2 + 8 < ε' * k := by
      rw [div_lt_iff₀ hε'] at hk0'; nlinarith
    have hfl := Nat.lt_floor_add_one (ε' * k)
    have hfl2 := Nat.floor_le (show 0 ≤ ε' * k by positivity)
    have hm'r : ((m' : ℕ) : ℝ) = (⌊ε' * k⌋₊ : ℝ) - 1 := by
      have : 1 ≤ ⌊ε' * k⌋₊ := by
        have : (1 : ℝ) < ⌊ε' * k⌋₊ + 1 := by
          have h8 : (0 : ℝ) ≤ 8 / c ^ 2 := by positivity
          linarith
        have : (0 : ℝ) < ⌊ε' * k⌋₊ := by linarith
        exact_mod_cast this
      simp only [m']; rw [Nat.cast_sub this]; simp
    have hm'1 : ε' * k - 2 < m' := by rw [hm'r]; linarith
    have hm'M : M1 ≤ m' := by
      have : (M1 : ℝ) < m' := by
        have h8 : (0 : ℝ) ≤ 8 / c ^ 2 := by positivity
        linarith
      exact_mod_cast this.le
    have h2m : ε' * k ≤ 2 * m' := by
      have h8 : (0 : ℝ) ≤ 8 / c ^ 2 := by positivity
      linarith
    have hm'c : 4 / c ^ 2 ≤ (m' : ℝ) := by
      have h8 : (0 : ℝ) ≤ 8 / c ^ 2 := by positivity
      have : 4 / c ^ 2 ≤ 8 / c ^ 2 := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hthr : ε * √(k : ℝ) + 1 ≤ c * √(m' : ℝ) := by
      have hsk : √(ε' * k) ≤ √2 * √(m' : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h2m
      have hs2 : √(2 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1 : ε * √(k : ℝ) ≤ c / 2 * √(m' : ℝ) := by
        have : ε * √(k : ℝ) ≤ c * √ε' / 4 * √(k : ℝ) :=
          mul_le_mul_of_nonneg_right hεε (Real.sqrt_nonneg _)
        have e : c * √ε' / 4 * √(k : ℝ) = c / 4 * √(ε' * k) := by
          rw [Real.sqrt_mul hε'.le]; ring
        rw [e] at this
        have : c / 4 * √(ε' * k) ≤ c / 4 * (2 * √(m' : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [Real.sqrt_nonneg (m' : ℝ)]
        linarith
      have h2 : 1 ≤ c / 2 * √(m' : ℝ) := by
        have hs : 2 / c ≤ √(m' : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact hm'c
        rw [div_le_iff₀ hc] at hs
        linarith
      linarith
    have hsub : FB ε ε' k ⊆ {X | (cO (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)} ∪
        {X | (cO (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)} := by
      intro X ⟨b, hb⟩
      have hb' := lt_of_lt_of_le hb hthr
      rcases burger_cases b with rfl | rfl
      · left
        exact lt_of_lt_of_le hb' (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
      · right
        exact lt_of_lt_of_le hb' (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    obtain ⟨hHm, hCm⟩ := hM1 m' hm'M
    calc (mu p (FB ε ε' k)).toReal
        ≤ (mu p ({X | (cO (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)} ∪
            {X | (cO (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (mu p {X | (cO (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)}).toReal +
          (mu p {X | (cO (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)}).toReal :=
          measureReal_union_le _ _
      _ ≤ α / 4 + α / 4 := add_le_add hHm hCm
      _ = α / 2 := by ring
  have hE3 : (mu p E3).toReal ≤ α / 2 := by
    have hterm : ∀ k ∈ Finset.Icc k1 n,
        (mu p ({X : Seq | KinB X 0 n = -(k : ℤ)} ∩ FB ε ε' k)).toReal ≤
          (mu p {X : Seq | KinB X 0 n = -(k : ℤ)}).toReal * (α / 2) := by
      intro k hk
      have hdisj : Disjoint (Finset.Icc ((0 : ℤ) - n) 0)
          (Finset.Icc (1 : ℤ) ((⌊ε' * k⌋₊ - 1 : ℕ) : ℤ)) := by
        rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
      have hdep : DepOn (Finset.Icc (1 : ℤ) ((⌊ε' * k⌋₊ - 1 : ℕ) : ℤ)) (FB ε ε' k) :=
        depOn_window (fun r => ∃ b, (cO r b : ℝ) < ε * √(k : ℝ) + 1)
      rw [indep_inter p hdisj (depOn_KinB 0 n (fun j => j = -(k : ℤ))) hdep, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (hFB k (Finset.mem_Icc.1 hk).1) ENNReal.toReal_nonneg
    have hsum : ∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | KinB X 0 n = -(k : ℤ)}).toReal ≤ 1 := by
      have := measureReal_biUnion_finset (μ := mu p) (s := Finset.Icc k1 n)
        (f := fun k => {X : Seq | KinB X 0 n = -(k : ℤ)})
        (fun k _ k' _ hkk => by
          simp only [Function.onFun]
          rw [Set.disjoint_left]; intro X h1 h2
          simp only [Set.mem_ofPred_eq] at h1 h2
          exact hkk (by have := h1.symm.trans h2; omega))
        (fun k _ => (depOn_KinB 0 n (fun j => j = -(k : ℤ))).measurableSet)
      simp only [measureReal_def] at this
      rw [← this]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    calc (mu p E3).toReal
        ≤ ∑ k ∈ Finset.Icc k1 n,
            (mu p ({X : Seq | KinB X 0 n = -(k : ℤ)} ∩ FB ε ε' k)).toReal := by
          have := measureReal_biUnion_finset_le (μ := mu p) (Finset.Icc k1 n)
            (fun k => {X : Seq | KinB X 0 n = -(k : ℤ)} ∩ FB ε ε' k)
          simpa only [measureReal_def] using this
      _ ≤ ∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | KinB X 0 n = -(k : ℤ)}).toReal * (α / 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | KinB X 0 n = -(k : ℤ)}).toReal) * (α / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (α / 2) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = α / 2 := one_mul _
  have hU := ENNReal.toReal_mono (measure_ne_top (mu p) _) (measure_mono (μ := mu p) hincl)
  have h1 : (mu p (GB n ε ∪ (E1 ∪ E3))).toReal ≤
      (mu p (GB n ε)).toReal + ((mu p E1).toReal + (mu p E3).toReal) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact measureReal_union_le _ _
  have hα3 : α = q0 / 3 := rfl
  linarith

end AO
end GMS
