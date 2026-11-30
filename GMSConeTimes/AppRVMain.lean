import GMSConeTimes.AppRVRatio
import GMSConeTimes.RVMain

/-!
# Appendix A: **Proposition `prop-I-reg-var`** (regular variation of `I`)

With `I` the smallest `i ≥ 1` such that `X(1,i)` contains an order, `{I > k} = JnO k`, and for every
`c > 1`, `P(I > c a)/P(I > a) → c^{−μ}` as `a → ∞` (real `a`).

Proof as for `J_reg_var`, reading forward: `ratio_limitB` (from `ratio_keyB`), multiplicativity,
`f(N) ≥ c₀ N^{−μ}` from `I_compare`, and the upper bound `f_upperB` along the subsequence of
`upper_regB` with `u_upper` for `Bs B`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma hposO (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal := by
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp 1 one_pos
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact lt_of_lt_of_le (by positivity) (hX n hn)

/-- The ratio limit along arbitrary filters. -/
theorem ratio_limitB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ f : ℝ → ℝ, (∀ c, 0 ≤ f c ∧ f c ≤ 1) ∧ ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι)
      (n L : ι → ℕ), Tendsto n l atTop → Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
      Tendsto (fun i => (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal) l
        (𝓝 (f c)) := by
  obtain ⟨Mhat, hMp, hconv⟩ := no_order_conv_cont Shi Shi2 Sup MU MC ML B hB hind p hp0 hp
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  have hG : ∀ b, Continuous (Gb (nuZ P' (Bs B) p) b) := fun b =>
    cont_G (Bs B) (hB_s hB) (hind_s hind) p hp MC b
  set g := fun s => ∫ γ, Tfun (nuZ P' (Bs B) p) hG s γ ∂Mhat
  have hgc : Continuous g := cont_g _ hG Mhat
  refine ⟨fun c => g √((c - 1)⁻¹), fun c => g_mem _ hG Mhat _, fun c hc ι l n L hn hL => ?_⟩
  set s0 := √((c - 1)⁻¹)
  have hs0 : 0 < s0 := Real.sqrt_pos.2 (inv_pos.2 (by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.1 hgc s0 (ε / 2) (by positivity)
  set δ' := min (δ / 2) (s0 / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'2 : δ' ≤ s0 / 2 := min_le_right _ _
  have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set s1 := s0 - δ'
  set s2 := s0 + δ'
  have hs1 : 0 < s1 := by simp only [s1]; linarith
  have hs12 : s1 ≤ s2 := by simp only [s1, s2]; linarith
  have hk := ratio_keyB Shi Shi2 MC B hB hind p hp0 hp hG Mhat hconv hs1 hs12 (η := ε / 2)
    (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hk
  have hsq : Tendsto (fun i => √(n i : ℝ) / √(L i : ℝ)) l (𝓝 s0) := by
    have h1 := (hL.inv₀ (by linarith : c - 1 ≠ 0)).sqrt
    refine h1.congr' (Eventually.of_forall fun i => ?_)
    simp only
    rw [inv_div, Real.sqrt_div' _ (Nat.cast_nonneg _)]
  have hLpos : ∀ᶠ i in l, 1 ≤ L i := by
    filter_upwards [hL.eventually (lt_mem_nhds (show (0 : ℝ) < c - 1 by linarith))] with i hi
    by_contra h
    have : L i = 0 := by omega
    simp [this] at hi
  filter_upwards [hn.eventually_ge_atTop (max N0 1), hLpos,
    hsq.eventually (Icc_mem_nhds (show s1 < s0 by simp only [s1]; linarith)
      (show s0 < s2 by simp only [s2]; linarith))] with i hi hLi hsi
  obtain ⟨lo, up⟩ := hN0 (n i) (le_of_max_le_left hi) (L i) hLi hsi.1 hsi.2
  have hP := hposO Shi Shi2 B hB hind p hp0 hp (n i) (le_of_max_le_right hi)
  have g1 := hgδ s1 (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s1] <;> linarith)
  have g2 := hgδ s2 (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s2] <;> linarith)
  rw [Real.dist_eq, abs_lt] at g1 g2
  rw [Real.dist_eq, abs_lt]
  have r1 : g s1 - ε / 2 ≤ (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal := by
    rw [le_div_iff₀ hP]; exact lo
  have r2 : (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal ≤ g s2 + ε / 2 := by
    rw [div_le_iff₀ hP]; exact up
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]


section propsO

variable {p : unitInterval} {f : ℝ → ℝ}
  (hf : ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι) (n L : ι → ℕ), Tendsto n l atTop →
    Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
    Tendsto (fun i => (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal) l (𝓝 (f c)))

include hf

lemma f_seqO {c : ℝ} (hc : 1 < c) :
    Tendsto (fun i : ℕ => (mu p (JnO (i + ⌊(c - 1) * i⌋₊))).toReal / (mu p (JnO i)).toReal) atTop
      (𝓝 (f c)) :=
  hf c hc atTop id (fun i => ⌊(c - 1) * i⌋₊) tendsto_id (floor_seq (by linarith))

lemma f_antiO {c c' : ℝ} (hc : 1 < c) (hcc' : c ≤ c') : f c' ≤ f c := by
  refine le_of_tendsto_of_tendsto' (f_seqO hf (by linarith : 1 < c')) (f_seqO hf hc) fun i => ?_
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (JnO_sub ?_))
  have : ⌊(c - 1) * i⌋₊ ≤ ⌊(c' - 1) * i⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  omega

lemma f_mulO (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal) {c c' : ℝ} (hc : 1 < c)
    (hc' : 1 < c') : f (c * c') = f c * f c' := by
  set L1 : ℕ → ℕ := fun i => ⌊(c - 1) * i⌋₊
  set N1 : ℕ → ℕ := fun i => i + L1 i
  set L2 : ℕ → ℕ := fun i => ⌊(c' - 1) * (N1 i : ℝ)⌋₊
  have hN1 : Tendsto N1 atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i _) tendsto_id
  have t1 : Tendsto (fun i => (mu p (JnO (N1 i + L2 i))).toReal / (mu p (JnO (N1 i))).toReal) atTop
      (𝓝 (f c')) := hf c' hc' atTop N1 L2 hN1 ((floor_seq (by linarith)).comp hN1)
  have t2 := f_seqO hf hc
  have hL1 : Tendsto (fun i : ℕ => (L1 i : ℝ) / i) atTop (𝓝 (c - 1)) := floor_seq (by linarith)
  have hN1r : Tendsto (fun i : ℕ => (N1 i : ℝ) / i) atTop (𝓝 c) := by
    have := hL1.const_add 1
    rw [show 1 + (c - 1) = c by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [N1]; push_cast; field_simp
  have hL2 : Tendsto (fun i : ℕ => (L2 i : ℝ) / N1 i) atTop (𝓝 (c' - 1)) :=
    (floor_seq (by linarith)).comp hN1
  have t3 : Tendsto (fun i => (mu p (JnO (i + (L1 i + L2 i)))).toReal / (mu p (JnO i)).toReal) atTop
      (𝓝 (f (c * c'))) := by
    refine hf (c * c') (by nlinarith) atTop id (fun i => L1 i + L2 i) tendsto_id ?_
    have := hL1.add (hL2.mul hN1r)
    rw [show c - 1 + (c' - 1) * c = c * c' - 1 by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have h0 : (0 : ℝ) < i := by exact_mod_cast hi
    have h1 : (0 : ℝ) < N1 i := by
      have : 1 ≤ N1 i := by simp only [N1]; omega
      exact_mod_cast this
    simp only [id]; push_cast
    field_simp
    try ring
  have t4 := t1.mul t2
  refine tendsto_nhds_unique t3 ?_
  rw [mul_comm (f c)]
  refine t4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hP : 0 < (mu p (JnO (N1 i))).toReal := hpos _ (by simp only [N1]; omega)
  rw [show i + (L1 i + L2 i) = N1 i + L2 i by simp only [N1]; ring, div_mul_div_comm,
    mul_comm ((mu p (JnO (N1 i))).toReal), mul_div_mul_right _ _ hP.ne']

lemma f_lowerO {c0 : ℝ}
    (hJC : ∀ N : ℕ, 2 ≤ N → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (c0 * (N : ℝ) ^ (-coneMu p) - η) * (mu p (JnO n)).toReal ≤ (mu p (JnO (N * n))).toReal)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal) (N : ℕ) (hN : 2 ≤ N) :
    c0 * (N : ℝ) ^ (-coneMu p) ≤ f N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have t := hf N hN1 atTop id (fun i => (N - 1) * i) tendsto_id (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [id]; push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; field_simp)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have hlow : c0 * (N : ℝ) ^ (-coneMu p) - η / 2 ≤ f N := by
    refine ge_of_tendsto t ?_
    filter_upwards [hJC N hN (η / 2) (by positivity), eventually_ge_atTop 1] with i hi hi1
    have hP := hpos i hi1
    simp only [id]
    rw [le_div_iff₀ hP, show i + (N - 1) * i = N * i by
      rcases N with _ | N
      · omega
      · simp only [Nat.add_sub_cancel]; ring]
    exact hi
  linarith

end propsO

section upperO

variable {p : unitInterval} {f : ℝ → ℝ}
  (hf : ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι) (n L : ι → ℕ), Tendsto n l atTop →
    Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
    Tendsto (fun i => (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal) l (𝓝 (f c)))

include hf

theorem f_upperB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ K : ℕ, 2 ≤ K → ∀ q : ℝ, 0 < q → q < 1 / 2 →
      f K ≤ q + (nuZ P' (Bs B) p (K2 (kk (2 * (cs * Real.log q⁻¹ / √((K : ℝ) - 1)))))).toReal := by
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  obtain ⟨N0, hUR⟩ := upper_regB Shi Shi2 Sup MU MC B hB hind p hp0 hp
  obtain ⟨cs, hcs, hU⟩ := hUR (max N0 1) (le_max_left _ _)
  refine ⟨cs, hcs, fun K hK q hq0 hq => ?_⟩
  set A := cs * Real.log q⁻¹
  have hlq : 0 < Real.log q⁻¹ := Real.log_pos (by rw [one_lt_inv_iff₀]; constructor <;> linarith)
  have hA : 0 < A := by positivity
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK1' : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  set a := A / √((K : ℝ) - 1)
  have ha : 0 < a := div_pos hA (Real.sqrt_pos.2 hK1')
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
  have hT2 := T2B' (p := p) hp B hB hind (kk a) ha hσ
  rw [kk_add, show a + a = 2 * a by ring] at hT2
  have hL : Tendsto (fun n => (K - 1) * m n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by omega)) htend
  refine le_of_tendsto t ?_
  filter_upwards [hL.eventually hT2] with n hn
  set M := m n
  have hM1 : 1 ≤ M := hm0 n
  have hKM : M ≤ K * M := Nat.le_mul_of_pos_left _ (by omega)
  have eL : K * M - M = (K - 1) * M := by rw [Nat.sub_one_mul]
  have hP : 0 < (mu p (JnO M)).toReal := hpos M hM1
  rw [div_le_iff₀ hP, show M + (K - 1) * M = K * M by rw [← eL]; omega]
  set C := JnO M ∩ GhatO M A
  have hCdep : DepOn (Finset.Icc (1 : ℤ) M) C := by
    intro X X' h
    refine and_congr (depOn_window (a := 1) (b := (M : ℤ)) (fun r => r.orders = []) X X' h) ?_
    simp only [GhatO, Set.mem_ofPred_eq]
    exact forall₂_congr fun j hj => by
      rw [window_eq_of_agree (a := 1) (b := (j : ℤ)) fun i hi => h i (by
        simp only [Finset.mem_Icc] at hi hj ⊢; omega)]
  have hsplit : (mu p (JnO (K * M))).toReal ≤ (mu p (JnO M \ GhatO M A)).toReal +
      (mu p (C ∩ {X | tr (M : ℤ) X ∈ UpWB (K * M - M) (kk a)})).toReal := by
    have hs : JnO (K * M) ⊆ (JnO M \ GhatO M A) ∪
        (C ∩ {X | tr (M : ℤ) X ∈ UpWB (K * M - M) (kk a)}) := by
      intro X hX
      have hXM : X ∈ JnO M := JnO_sub hKM hX
      by_cases hG : X ∈ GhatO M A
      · refine Or.inr ⟨⟨hXM, hG⟩, fun b => ?_⟩
        have hX' : (window X 1 ((K * M : ℕ) : ℤ)).orders = [] := hX
        rw [window_splitO X hKM] at hX'
        have h1 := noOrd_uv _ _ hX' b
        rw [show reduce (segment X ((M : ℤ) + 1) ((K * M : ℕ) : ℤ)) =
          window (tr (M : ℤ) X) 1 ((K * M - M : ℕ) : ℤ) from (fut_window X hKM).symm] at h1
        have h2 := cB_add_cO_add_cF_le (window X 1 (M : ℤ)) b
        have h3 := hG M (Finset.mem_Icc.2 ⟨hM1, le_rfl⟩)
        have h4 : (cO (window (tr (M : ℤ) X) 1 ((K * M - M : ℕ) : ℤ)) b : ℝ) ≤
            (window X 1 (M : ℤ)).length := by
          have : cO (window (tr (M : ℤ) X) 1 ((K * M - M : ℕ) : ℤ)) b ≤
              (window X 1 (M : ℤ)).length := le_trans h1 (by
                show cB (window X 1 (M : ℤ)) b ≤ _; omega)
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
  have hbad : (mu p (JnO M \ GhatO M A)).toReal ≤ q * (mu p (JnO M)).toReal := by
    have s1 := PS.real_split (p := p) (JnO M) (GhatO M A) (measurableSet_GhatO M A)
    have := hm3 n
    linarith
  have hgood : (mu p (C ∩ {X | tr (M : ℤ) X ∈ UpWB (K * M - M) (kk a)})).toReal ≤
      (mu p (JnO M)).toReal * ((nuZ P' (Bs B) p (K2 (kk (2 * a)))).toReal + σ) := by
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) M) (Finset.Icc ((M : ℤ) + 1) ((M : ℤ) + (K * M - M : ℕ))) :=
      disj_near_far M (K * M - M)
    rw [indep_inter p hdisj hCdep (depOn_tr (depOn_UpWB (K * M - M) (kk a)) M),
      measure_tr_eq p _ (measurableSet_UpWB _ _), ENNReal.toReal_mul]
    have h1 : (mu p C).toReal ≤ (mu p (JnO M)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have h2 : (mu p (UpWB (K * M - M) (kk a))).toReal ≤
        (nuZ P' (Bs B) p (K2 (kk (2 * a)))).toReal + σ := by
      rw [eL]; exact hn
    have h3 : 0 ≤ (mu p (UpWB (K * M - M) (kk a))).toReal := ENNReal.toReal_nonneg
    calc (mu p C).toReal * (mu p (UpWB (K * M - M) (kk a))).toReal
        ≤ (mu p (JnO M)).toReal * (mu p (UpWB (K * M - M) (kk a))).toReal :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
  have : (mu p (JnO (K * M))).toReal ≤
      (q + (nuZ P' (Bs B) p (K2 (kk (2 * a)))).toReal + σ) * (mu p (JnO M)).toReal := by
    nlinarith
  exact this

end upperO

/-! ### The theorem -/

/-- The ratio limit with the exponent identified: along any filter with `n → ∞` and
`L/n → c − 1`, `P(I > n + L)/P(I > n) → c^{−μ}`. -/
theorem I_ratio_limit (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c)
    {ι : Type} (l : Filter ι) (n L : ι → ℕ) (hn : Tendsto n l atTop)
    (hL : Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1))) :
    Tendsto (fun i => (mu p (JnO (n i + L i))).toReal / (mu p (JnO (n i))).toReal) l
      (𝓝 (c ^ (-coneMu p))) := by
  obtain ⟨f, hf01, hf⟩ := ratio_limitB Shi Shi2 Sup MU MC ML B hB hind p hp0 hp
  have hpos := hposO Shi Shi2 B hB hind p hp0 hp
  obtain ⟨c0, hc0, hJC⟩ := I_compare B hB hind p hp Shi Shi2 Sup MU MC hp0
  have hlow := f_lowerO hf hJC hpos
  have fpos : ∀ c, 1 < c → 0 < f c := fun c hc => by
    set N := max 2 ⌈c⌉₊
    have hN : 2 ≤ N := le_max_left _ _
    have hcN : c ≤ N := (Nat.le_ceil c).trans (by exact_mod_cast le_max_right _ _)
    have h1 := hlow N hN
    have h2 := f_antiO hf hc hcN
    have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 < c0 * (N : ℝ) ^ (-coneMu p) := by
      have : (0 : ℝ) < N := by linarith
      positivity
    linarith
  obtain ⟨α, hα0, hα⟩ := power_of_mult fpos (fun c _ => (hf01 c).2)
    (fun c c' hc hcc' => f_antiO hf hc hcc') (fun c c' hc hc' => f_mulO hf hpos hc hc')
  -- `α = μ`
  have hαμ : α = coneMu p := by
    obtain ⟨cs, hcs, hup⟩ := f_upperB hf Shi Shi2 Sup MU MC B hB hind hp0 hp hpos
    obtain ⟨Cu, hCu, a0, ha0, hu⟩ := u_upper (Bs B) (hB_s hB) (hind_s hind) p Shi hp0 hp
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
  exact hf c hc l n L hn hL

/-- **Proposition `prop-I-reg-var`** (conditional on the imported results).
`P(I > ca)/P(I > a) → c^{−μ}` as `a → ∞`, for every `c > 1`; here `P(I > x) = P(JnO ⌊x⌋₊)`. -/
theorem I_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun a : ℝ => (mu p (JnO ⌊c * a⌋₊)).toReal / (mu p (JnO ⌊a⌋₊)).toReal) atTop
      (𝓝 (c ^ (-coneMu p))) := by
  refine (I_ratio_limit Shi Shi2 Sup MU MC ML B hB hind p hp0 hp c hc atTop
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
    show (mu p (JnO (⌊a⌋₊ + (⌊c * a⌋₊ - ⌊a⌋₊)))).toReal / (mu p (JnO ⌊a⌋₊)).toReal = _
    rw [Nat.add_sub_cancel' hfl]

/-- **Lemma `prop-P-reg-var`** (conditional on the imported results): with `P` the smallest
`j ≥ 1` such that `X(−j,−1)` contains no orders, the law of `P` is regularly varying with
exponent `1 − μ`: `P(P > ca)/P(P > a) → c^{μ−1}`. From `I_reg_var` and `P_reg_var_of_I`. -/
theorem P_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun a : ℝ => (mu p (Pgt ⌊c * a⌋₊)).toReal / (mu p (Pgt ⌊a⌋₊)).toReal) atTop
      (𝓝 (c ^ (coneMu p - 1))) := by
  have hpos : ∀ k : ℕ, 0 < (mu p (NoOrdE 1 k)).toReal := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : NoOrdE 1 ((0 : ℕ) : ℤ) = Set.univ := by
        ext X
        simp only [NoOrdE, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [PS.window_empty X (by norm_num)]
        rfl
      rw [e, measure_univ]; norm_num
    · exact hposO Shi Shi2 B hB hind p hp0 hp k hk
  exact P_reg_var_of_I (p := p) RT (coneMu_pos hp0) (coneMu_lt_one hp0) hpos
    (fun c hc => I_reg_var Shi Shi2 Sup MU MC ML B hB hind p hp0 hp c hc) c hc

end AO
end GMS
