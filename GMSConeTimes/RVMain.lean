import GMSConeTimes.RVLimit

/-!
# §6.1: **Proposition `prop-J-reg-var`** (regular variation of `J`)

With `J` the smallest `j ∈ ℕ` such that `X(−j,−1)` contains a burger, `{J > k} = Jn k`
(`Jn_eq_J`), and for every `c > 1`, `P(J > c a)/P(J > a) → c^{−μ}` as `a → ∞` (real `a`).

Proof as in the paper, with two changes in the identification of the exponent:
* `f(c) := lim P(J > cn)/P(J > n)` exists (`ratio_limit`), is antitone, positive and
  multiplicative, hence `f(c) = c^{−α}` (`power_of_mult`).
* `α ≤ μ`: from `f(N) ≥ c₀ N^{−μ}` (Lemma `prop-J-compare`), instead of the paper's Vitali
  argument for the limit `c^μ f(c) → const`.
* `α ≥ μ`: along the subsequence of Lemma `prop-upper-regularity-subsequence`, the past has at
  most `cs log(1/q) √m` symbols except with conditional probability `q`, so
  `f(K) ≤ q + ν(K2(2a, 2a))`, `a = cs log(1/q)/√(K−1)`, and `ν(K2(a,a)) ≤ C a^{2μ}`
  (`u_upper`, Lemma `prop-bm-cone-asymp`). Taking `q = K^{−β}`, `α < β < μ`, contradicts
  `f(K) = K^{−α}`. This replaces the paper's use of [Shi, (4.2)] and of the Gaussian tail of the
  meander endpoint ([Shi, (3.2)]); no further imported results are needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- `{J > k} = Jn k`, where `J = min {j ≥ 1 : X(−j,−1)` contains a burger`}`. -/
lemma Jn_eq_J (k : ℕ) :
    Jn k = {X | ∀ j ∈ Finset.Icc 1 k, (window X (-(j : ℤ)) (-1)).burgers = []} := by
  ext X
  constructor
  · intro hX j hj
    exact Jn_sub_Jm (Finset.mem_Icc.1 hj).2 hX
  · intro h
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      show (window X (-((0 : ℕ) : ℤ)) (-1)).burgers = []
      simp [window, Sheffield.segment]
      rfl
    · exact h k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)

/-! ### The upper bound for `f(K)` -/

section upper

variable {p : unitInterval} {f : ℝ → ℝ}
  (hf : ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι) (n L : ι → ℕ), Tendsto n l atTop →
    Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
    Tendsto (fun i => (mu p (Jp (n i + L i))).toReal / (mu p (Jp (n i))).toReal) l (𝓝 (f c)))

include hf

theorem f_upper (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (Jp n)).toReal) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ K : ℕ, 2 ≤ K → ∀ q : ℝ, 0 < q → q < 1 / 2 →
      f K ≤ q + (nuZ P' B p (K2 (kk (2 * (cs * Real.log q⁻¹ / √((K : ℝ) - 1)))))).toReal := by
  have hν := nuZ_prob (p := p) B hB
  obtain ⟨N0, hUR⟩ := upper_reg Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
  obtain ⟨cs, hcs, hU⟩ := hUR (max N0 1) (le_max_left _ _)
  refine ⟨cs, hcs, fun K hK q hq0 hq => ?_⟩
  set A := cs * Real.log q⁻¹
  have hlq : 0 < Real.log q⁻¹ := Real.log_pos (by rw [one_lt_inv_iff₀]; constructor <;> linarith)
  have hA : 0 < A := by positivity
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK1' : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  set a := A / √((K : ℝ) - 1)
  have ha : 0 < a := div_pos hA (Real.sqrt_pos.2 hK1')
  -- the subsequence
  have hm := fun n : ℕ => hU q hq0 hq (n + 1) (by omega)
  choose m hm1 hm2 hm3 using hm
  have htend : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hm1 n)) tendsto_id
  have hm0 : ∀ n, 1 ≤ m n := fun n => le_trans (by omega) (hm1 n)
  have t := hf K hK1 atTop m (fun n => (K - 1) * m n) htend (by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have : (0 : ℝ) < m n := by exact_mod_cast hm0 n
    push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; field_simp)
  refine le_of_forall_pos_le_add fun σ hσ => ?_
  have hT2 := T2 (p := p) B hB hind (kk a) ha hσ
  rw [kk_add, show a + a = 2 * a by ring] at hT2
  have hL : Tendsto (fun n => (K - 1) * m n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by omega)) htend
  refine le_of_tendsto t ?_
  filter_upwards [hL.eventually hT2] with n hn
  set M := m n
  have hM1 : 1 ≤ M := hm0 n
  have hKM : M ≤ K * M := Nat.le_mul_of_pos_left _ (by omega)
  have eL : K * M - M = (K - 1) * M := by rw [Nat.sub_one_mul]
  have hP : 0 < (mu p (Jn M)).toReal := by rw [← Jp_prob]; exact hpos M hM1
  rw [div_le_iff₀ (by rw [Jp_prob]; exact hP), Jp_prob, Jp_prob,
    show M + (K - 1) * M = K * M by rw [← eL]; omega]
  -- the good past
  set C := Jn M ∩ Ghat M A
  have hCdep : DepOn (Finset.Icc (-(M : ℤ)) (-1)) C := by
    intro X X' h
    exact and_congr (depOn_window (a := -(M : ℤ)) (b := -1) (fun r => r.burgers = []) X X' h)
      (depOn_Ghat M A X X' h)
  set Q : Reduced → Prop := fun w => ∀ b, (cB w b : ℝ) ≤ crd b (kk a) * √((K * M - M : ℕ) : ℝ)
  have hsplit : (mu p (Jn (K * M))).toReal ≤ (mu p (Jn M \ Ghat M A)).toReal +
      (mu p (C ∩ {X | Q (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1))})).toReal := by
    have hs : Jn (K * M) ⊆ (Jn M \ Ghat M A) ∪
        (C ∩ {X | Q (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1))}) := by
      intro X hX
      have hXM : X ∈ Jn M := Jn_sub_Jm hKM hX
      by_cases hG : X ∈ Ghat M A
      · refine Or.inr ⟨⟨hXM, hG⟩, fun b => ?_⟩
        have hX' : (window X (-((K * M : ℕ) : ℤ)) (-1)).burgers = [] := hX
        rw [window_split X hKM] at hX'
        have h1 : cB (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1)) b ≤
            cO (window X (-(M : ℤ)) (-1)) b + cF (window X (-(M : ℤ)) (-1)) :=
          noBurger_imp _ _ hX' b
        have h2 := cB_add_cO_add_cF_le (window X (-(M : ℤ)) (-1)) b
        have h3 := hG M (Finset.mem_Icc.2 ⟨hM1, le_rfl⟩)
        have h4 : (cB (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1)) b : ℝ) ≤
            (window X (-(M : ℤ)) (-1)).length := by
          have : cB (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1)) b ≤
              (window X (-(M : ℤ)) (-1)).length := le_trans h1 (by omega)
          exact_mod_cast this
        have h5 : A * √(M : ℝ) = crd b (kk a) * √((K * M - M : ℕ) : ℝ) := by
          rw [crd_kk, eL]
          push_cast [Nat.cast_sub (by omega : 1 ≤ K)]
          rw [Real.sqrt_mul hK1'.le]
          simp only [a]
          field_simp [(Real.sqrt_pos.2 hK1').ne']
        exact h4.trans (h3.trans h5.le)
      · exact Or.inl ⟨hXM, hG⟩
    have := (measureReal_mono hs (μ := mu p)).trans (measureReal_union_le _ _)
    simpa only [measureReal_def] using this
  have hbad : (mu p (Jn M \ Ghat M A)).toReal ≤ q * (mu p (Jn M)).toReal := by
    have s1 := real_split (p := p) (Jn M) (Ghat M A) (depOn_Ghat M A).measurableSet
    have := hm3 n
    linarith
  have hgood : (mu p (C ∩ {X | Q (window X (-((K * M : ℕ) : ℤ)) (-(M : ℤ) - 1))})).toReal ≤
      (mu p (Jn M)).toReal * ((nuZ P' B p (K2 (kk (2 * a)))).toReal + σ) := by
    rw [meas_inter_C hKM hCdep Q, ENNReal.toReal_mul]
    have hUeq : {X | Q (wL X (K * M - M))} = UpW (K * M - M) (kk a) := rfl
    rw [hUeq]
    have h1 : (mu p C).toReal ≤ (mu p (Jn M)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have h2 : (mu p (UpW (K * M - M) (kk a))).toReal ≤ (nuZ P' B p (K2 (kk (2 * a)))).toReal + σ := by
      rw [eL]; exact hn
    have h3 : 0 ≤ (mu p (UpW (K * M - M) (kk a))).toReal := ENNReal.toReal_nonneg
    calc (mu p C).toReal * (mu p (UpW (K * M - M) (kk a))).toReal
        ≤ (mu p (Jn M)).toReal * (mu p (UpW (K * M - M) (kk a))).toReal :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
  have : (mu p (Jn (K * M))).toReal ≤
      (q + (nuZ P' B p (K2 (kk (2 * a)))).toReal + σ) * (mu p (Jn M)).toReal := by
    nlinarith
  exact this

end upper

/-! ### Identification of the exponent -/

lemma exponent_eq {α μ c0 Cu cs a0 : ℝ} (hα : 0 ≤ α) (hc0 : 0 < c0) (hCu : 0 ≤ Cu)
    (hcs : 0 < cs) (ha0 : 0 < a0)
    (h1 : ∀ N : ℕ, 2 ≤ N → c0 * (N : ℝ) ^ (-μ) ≤ (N : ℝ) ^ (-α))
    (h2 : ∀ K : ℕ, 2 ≤ K → ∀ q : ℝ, 0 < q → q < 1 / 2 →
      2 * (cs * Real.log q⁻¹ / √((K : ℝ) - 1)) < a0 →
      (K : ℝ) ^ (-α) ≤ q + Cu * (2 * (cs * Real.log q⁻¹ / √((K : ℝ) - 1))) ^ (2 * μ)) :
    α = μ := by
  rcases lt_trichotomy α μ with hlt | heq | hgt
  · exfalso
    set β := (α + μ) / 2
    have hβ : 0 < β := by simp only [β]; linarith
    have hαβ : α < β := by simp only [β]; linarith
    have hβμ : β < μ := by simp only [β]; linarith
    have hμ : 0 < μ := by linarith
    set D := 2 * cs * β * √2
    have hD : 0 < D := by positivity
    -- asymptotics in a real variable
    have tq : Tendsto (fun x : ℝ => x ^ (-β)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hβ
    have tL : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      rw [Real.rpow_one]
    have tG : Tendsto (fun x : ℝ => Real.log x ^ (2 * μ) / x ^ (μ - α)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (2 * μ) (by linarith)).tendsto_div_nhds_zero
    have t3 : Tendsto (fun x : ℝ => x ^ (α - β)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < β - α by linarith)
      refine this.congr' (Eventually.of_forall fun x => ?_)
      simp only [neg_sub]
    have tsum : Tendsto (fun x : ℝ => x ^ (α - β) + Cu * D ^ (2 * μ) *
        (Real.log x ^ (2 * μ) / x ^ (μ - α))) atTop (𝓝 0) := by
      have := t3.add (tG.const_mul (Cu * D ^ (2 * μ)))
      simpa using this
    have ev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ x ^ (-β) < 1 / 2 ∧
        D * (Real.log x / x ^ (1 / 2 : ℝ)) < a0 ∧
        x ^ (α - β) + Cu * D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ (μ - α)) < 1 := by
      refine (eventually_ge_atTop 2).and ((tq.eventually (gt_mem_nhds (by norm_num))).and
        (((tL.const_mul D).eventually (gt_mem_nhds (by simpa using ha0))).and
          (tsum.eventually (gt_mem_nhds (by norm_num)))))
    obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ev)
    obtain ⟨hK2, hq, ha, hsum⟩ := hK (max K 2) (le_max_left _ _)
    set x : ℝ := ((max K 2 : ℕ) : ℝ)
    have hx2 : 2 ≤ x := hK2
    have hx0 : 0 < x := by linarith
    set q := x ^ (-β)
    have hq0 : 0 < q := by positivity
    have hlogq : Real.log q⁻¹ = β * Real.log x := by
      rw [Real.log_inv, Real.log_rpow hx0]; ring
    have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    -- `a ≤ D log x / √x`
    have hsx : √x / √2 ≤ √(x - 1) := by
      rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsx0 : 0 < √x / √2 := by positivity
    set a := 2 * (cs * Real.log q⁻¹ / √(x - 1))
    have ha0' : 0 ≤ a := by
      simp only [a]; rw [hlogq]
      exact mul_nonneg (by norm_num) (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    have hsqrt : √x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have haD : a ≤ D * (Real.log x / x ^ (1 / 2 : ℝ)) := by
      simp only [a, D]
      rw [hlogq, ← hsqrt]
      have h1 : cs * (β * Real.log x) / √(x - 1) ≤ cs * (β * Real.log x) / (√x / √2) :=
        div_le_div_of_nonneg_left (by positivity) hsx0 hsx
      have h2 : cs * (β * Real.log x) / (√x / √2) = cs * β * √2 * (Real.log x / √x) := by
        field_simp
      nlinarith
    have hlt' : a < a0 := haD.trans_lt ha
    have hmain := h2 (max K 2) (le_max_right _ _) q hq0 hq hlt'
    -- `a^{2μ} ≤ D^{2μ} (log x)^{2μ} / x^μ`
    have hapow : a ^ (2 * μ) ≤ D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ μ) := by
      have h1 := Real.rpow_le_rpow ha0' haD (by linarith : 0 ≤ 2 * μ)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hD.le (by positivity), Real.div_rpow hlx (by positivity),
        ← Real.rpow_mul hx0.le]
      congr 3; ring
    -- multiply by `x^α`
    have hxa : 0 < x ^ α := by positivity
    have e1 : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx0]; simp
    have e2 : q * x ^ α = x ^ (α - β) := by
      simp only [q]; rw [← Real.rpow_add hx0]; ring_nf
    have e3 : Real.log x ^ (2 * μ) / x ^ μ * x ^ α = Real.log x ^ (2 * μ) / x ^ (μ - α) := by
      rw [Real.rpow_sub hx0]; field_simp
    have key : 1 ≤ x ^ (α - β) + Cu * D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ (μ - α)) := by
      have m1 := mul_le_mul_of_nonneg_right hmain hxa.le
      rw [e1, add_mul, e2] at m1
      have m2a : Cu * a ^ (2 * μ) * x ^ α ≤
          Cu * (D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ μ)) * x ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hapow hCu) hxa.le
      have m2b : Cu * (D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ μ)) * x ^ α =
          Cu * D ^ (2 * μ) * (Real.log x ^ (2 * μ) / x ^ (μ - α)) := by rw [← e3]; ring
      have m2 := m2a.trans_eq m2b
      simp only [a, x] at m1 m2 ⊢
      linarith
    linarith
  · exact heq
  · exfalso
    have t : Tendsto (fun N : ℕ => (N : ℝ) ^ (μ - α)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < α - μ by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' (Eventually.of_forall fun N => ?_)
      simp only [Function.comp_apply, neg_sub]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hc0))
    have hN2 := hN (max N 2) (le_max_left _ _)
    have h := h1 (max N 2) (le_max_right _ _)
    set y : ℝ := ((max N 2 : ℕ) : ℝ)
    have hy2 : (2 : ℝ) ≤ y := by simp only [y]; exact_mod_cast le_max_right N 2
    have hy : 0 < y := by linarith
    have e : y ^ (-α) * y ^ μ = y ^ (μ - α) := by rw [← Real.rpow_add hy]; ring_nf
    have e' : y ^ (-μ) * y ^ μ = 1 := by rw [← Real.rpow_add hy]; simp
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ y ^ μ)
    rw [mul_assoc, e', mul_one, e] at this
    linarith

/-! ### The theorem -/

/-- The ratio limit with the exponent identified: along any filter with `n → ∞` and
`L/n → c − 1`, `P(J > n + L)/P(J > n) → c^{−μ}`. -/
theorem J_ratio_limit (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c)
    {ι : Type} (l : Filter ι) (n L : ι → ℕ) (hn : Tendsto n l atTop)
    (hL : Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1))) :
    Tendsto (fun i => (mu p (Jn (n i + L i))).toReal / (mu p (Jn (n i))).toReal) l
      (𝓝 (c ^ (-coneMu p))) := by
  obtain ⟨f, hf01, hf⟩ := ratio_limit Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  have hpos := Jp_pos Shi Shi2 B hB hind p hp0 hp
  obtain ⟨c0, hc0, hJC⟩ := J_compare B hB hind p hp Shi Shi2 Sup NotMin MU MC hp0
  have hlow := f_lower hf hJC hpos
  have fpos : ∀ c, 1 < c → 0 < f c := fun c hc => by
    set N := max 2 ⌈c⌉₊
    have hN : 2 ≤ N := le_max_left _ _
    have hcN : c ≤ N := (Nat.le_ceil c).trans (by exact_mod_cast le_max_right _ _)
    have h1 := hlow N hN
    have h2 := f_anti hf hc hcN
    have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 < c0 * (N : ℝ) ^ (-coneMu p) := by
      have : (0 : ℝ) < N := by linarith
      positivity
    linarith
  obtain ⟨α, hα0, hα⟩ := power_of_mult fpos (fun c _ => (hf01 c).2)
    (fun c c' hc hcc' => f_anti hf hc hcc') (fun c c' hc hc' => f_mul hf hpos hc hc')
  -- `α = μ`
  have hαμ : α = coneMu p := by
    obtain ⟨cs, hcs, hup⟩ := f_upper hf Shi Shi2 Sup NotMin MU MC B hB hind hp0 hp hpos
    obtain ⟨Cu, hCu, a0, ha0, hu⟩ := u_upper B hB hind p Shi hp0 hp
    refine exponent_eq hα0 hc0 hCu.le hcs ha0 (fun N hN => ?_) (fun K hK q hq0 hq ha => ?_)
    · have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
      rw [← hα N hN1]; exact hlow N hN
    · have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
      rw [← hα K hK1]
      refine (hup K hK q hq0 hq).trans ((add_le_add_iff_left q).2 (hu _ ?_ ha))
      have hlq : 0 < Real.log q⁻¹ :=
        Real.log_pos (by rw [one_lt_inv_iff₀]; constructor <;> linarith)
      have : 0 < √((K : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
      positivity
  rw [← hαμ, ← hα c hc]
  refine (hf c hc l n L hn hL).congr' (Eventually.of_forall fun i => ?_)
  simp only [Jp_prob]

/-- **Proposition `prop-J-reg-var`** (first statement; conditional on the imported results).
`P(J > ca)/P(J > a) → c^{−μ}` as `a → ∞`, for every `c > 1`; here `P(J > x) = P(Jn ⌊x⌋₊)`. -/
theorem J_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun a : ℝ => (mu p (Jn ⌊c * a⌋₊)).toReal / (mu p (Jn ⌊a⌋₊)).toReal) atTop
      (𝓝 (c ^ (-coneMu p))) := by
  refine (J_ratio_limit Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp c hc atTop
    (fun a => ⌊a⌋₊) (fun a => ⌊c * a⌋₊ - ⌊a⌋₊) tendsto_nat_floor_atTop ?_).congr' ?_
  · have t1 := tendsto_nat_floor_mul_div_atTop (show 0 ≤ c by linarith)
    have t2 := tendsto_nat_floor_div_atTop (R := ℝ)
    have t3 := (t1.sub t2).div t2 one_ne_zero
    rw [div_one] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : 0 < a := by linarith
    have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hfl1 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 ha
    rw [Nat.cast_sub hfl]
    show (((⌊c * a⌋₊ : ℝ) / a - (⌊a⌋₊ : ℝ) / a) / ((⌊a⌋₊ : ℝ) / a)) = _
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with a ha
    have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
    show (mu p (Jn (⌊a⌋₊ + (⌊c * a⌋₊ - ⌊a⌋₊)))).toReal / (mu p (Jn ⌊a⌋₊)).toReal = _
    rw [Nat.add_sub_cancel' hfl]

end PS
end GMS
