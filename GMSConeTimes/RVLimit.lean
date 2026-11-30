import GMSConeTimes.RVRatio

/-!
# §6.1: the limit `f(c)` and its multiplicativity (Proposition `prop-J-reg-var`)

* `ratio_limit`: there is `f` with `P(J'_{n+L})/P(J'_n) → f(c)` whenever `n → ∞` and
  `L/n → c − 1` (`c > 1`), along any filter. (`f(c) = E[Φ_c(Z̃(1))]` in the paper's notation.)
* `f_anti`, `f_mul`, `f_lower`: `f` is antitone, `f(cc') = f(c) f(c')`, and
  `f(N) ≥ c₀ N^{−μ}` (Lemma `prop-J-compare`).
* `power_of_mult`: an antitone multiplicative `f : (1,∞) → (0,1]` is `c^{−α}`, `α ≥ 0`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma floor_seq {a : ℝ} (ha : 0 ≤ a) : Tendsto (fun i : ℕ => (⌊a * i⌋₊ : ℝ) / i) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

lemma cont_g (ν : Measure PathT) [IsProbabilityMeasure ν] (hG : ∀ b, Continuous (Gb ν b))
    (Mhat : Measure PathT) [IsProbabilityMeasure Mhat] :
    Continuous fun s => ∫ γ, Tfun ν hG s γ ∂Mhat := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun s => (Tfun ν hG s).continuous.aestronglyMeasurable)
    (fun s => Eventually.of_forall fun γ => ?_) (integrable_const 1)
    (Eventually.of_forall fun γ => ?_)
  · rw [Tfun_apply, Real.norm_eq_abs, abs_of_nonneg (Hq_nonneg ν _)]; exact Hq_le_one ν _
  · simp only [Tfun_apply]
    exact (Hq_cont ν hG).comp (continuous_id.smul continuous_const)

lemma g_mem (ν : Measure PathT) [IsProbabilityMeasure ν] (hG : ∀ b, Continuous (Gb ν b))
    (Mhat : Measure PathT) [IsProbabilityMeasure Mhat] (s : ℝ) :
    0 ≤ ∫ γ, Tfun ν hG s γ ∂Mhat ∧ ∫ γ, Tfun ν hG s γ ∂Mhat ≤ 1 := by
  constructor
  · exact integral_nonneg fun γ => by rw [Tfun_apply]; exact Hq_nonneg ν _
  · calc ∫ γ, Tfun ν hG s γ ∂Mhat ≤ ∫ _γ, (1 : ℝ) ∂Mhat :=
          integral_mono ((Tfun ν hG s).integrable Mhat) (integrable_const 1)
            fun γ => by rw [Tfun_apply]; exact Hq_le_one ν _
      _ = 1 := by simp

/-- The ratio limit along arbitrary filters. -/
theorem ratio_limit (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ f : ℝ → ℝ, (∀ c, 0 ≤ f c ∧ f c ≤ 1) ∧ ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι)
      (n L : ι → ℕ), Tendsto n l atTop → Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
      Tendsto (fun i => (mu p (Jp (n i + L i))).toReal / (mu p (Jp (n i))).toReal) l
        (𝓝 (f c)) := by
  obtain ⟨Mhat, hMp, hconv⟩ := no_burger_conv_cont Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  have hν := nuZ_prob (p := p) B hB
  have hG : ∀ b, Continuous (Gb (nuZ P' B p) b) := fun b => cont_G B hB hind p hp MC b
  set g := fun s => ∫ γ, Tfun (nuZ P' B p) hG s γ ∂Mhat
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
  have hk := ratio_key Shi Shi2 MC B hB hind p hp0 hp hG Mhat hconv hs1 hs12 (η := ε / 2)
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
  have hP := Jp_pos Shi Shi2 B hB hind p hp0 hp (n i) (le_of_max_le_right hi)
  have g1 := hgδ s1 (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s1] <;> linarith)
  have g2 := hgδ s2 (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s2] <;> linarith)
  rw [Real.dist_eq, abs_lt] at g1 g2
  rw [Real.dist_eq, abs_lt]
  have r1 : g s1 - ε / 2 ≤ (mu p (Jp (n i + L i))).toReal / (mu p (Jp (n i))).toReal := by
    rw [le_div_iff₀ hP]; exact lo
  have r2 : (mu p (Jp (n i + L i))).toReal / (mu p (Jp (n i))).toReal ≤ g s2 + ε / 2 := by
    rw [div_le_iff₀ hP]; exact up
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

section props

variable {p : unitInterval} {f : ℝ → ℝ}
  (hf : ∀ c : ℝ, 1 < c → ∀ {ι : Type} (l : Filter ι) (n L : ι → ℕ), Tendsto n l atTop →
    Tendsto (fun i => (L i : ℝ) / n i) l (𝓝 (c - 1)) →
    Tendsto (fun i => (mu p (Jp (n i + L i))).toReal / (mu p (Jp (n i))).toReal) l (𝓝 (f c)))

include hf

lemma f_seq {c : ℝ} (hc : 1 < c) :
    Tendsto (fun i : ℕ => (mu p (Jp (i + ⌊(c - 1) * i⌋₊))).toReal / (mu p (Jp i)).toReal) atTop
      (𝓝 (f c)) :=
  hf c hc atTop id (fun i => ⌊(c - 1) * i⌋₊) tendsto_id (floor_seq (by linarith))

lemma f_anti {c c' : ℝ} (hc : 1 < c) (hcc' : c ≤ c') : f c' ≤ f c := by
  refine le_of_tendsto_of_tendsto' (f_seq hf (by linarith : 1 < c')) (f_seq hf hc) fun i => ?_
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Jp_mono ?_))
  have : ⌊(c - 1) * i⌋₊ ≤ ⌊(c' - 1) * i⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  omega

lemma f_mul (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (Jp n)).toReal) {c c' : ℝ} (hc : 1 < c)
    (hc' : 1 < c') : f (c * c') = f c * f c' := by
  set L1 : ℕ → ℕ := fun i => ⌊(c - 1) * i⌋₊
  set N1 : ℕ → ℕ := fun i => i + L1 i
  set L2 : ℕ → ℕ := fun i => ⌊(c' - 1) * (N1 i : ℝ)⌋₊
  have hN1 : Tendsto N1 atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i _) tendsto_id
  have t1 : Tendsto (fun i => (mu p (Jp (N1 i + L2 i))).toReal / (mu p (Jp (N1 i))).toReal) atTop
      (𝓝 (f c')) := hf c' hc' atTop N1 L2 hN1 ((floor_seq (by linarith)).comp hN1)
  have t2 := f_seq hf hc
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
  have t3 : Tendsto (fun i => (mu p (Jp (i + (L1 i + L2 i)))).toReal / (mu p (Jp i)).toReal) atTop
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
  have hP : 0 < (mu p (Jp (N1 i))).toReal := hpos _ (by simp only [N1]; omega)
  rw [show i + (L1 i + L2 i) = N1 i + L2 i by simp only [N1]; ring, div_mul_div_comm,
    mul_comm ((mu p (Jp (N1 i))).toReal), mul_div_mul_right _ _ hP.ne']

lemma f_lower {c0 : ℝ}
    (hJC : ∀ N : ℕ, 2 ≤ N → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (c0 * (N : ℝ) ^ (-coneMu p) - η) * (mu p (Jn n)).toReal ≤ (mu p (Jn (N * n))).toReal)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (Jp n)).toReal) (N : ℕ) (hN : 2 ≤ N) :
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
    rw [le_div_iff₀ hP, Jp_prob, Jp_prob, show i + (N - 1) * i = N * i by
      rcases N with _ | N
      · omega
      · simp only [Nat.add_sub_cancel]; ring]
    exact hi
  linarith

end props

/-! ### Multiplicative functions -/

lemma power_of_mult {f : ℝ → ℝ} (hpos : ∀ c, 1 < c → 0 < f c) (hle : ∀ c, 1 < c → f c ≤ 1)
    (hanti : ∀ c c', 1 < c → c ≤ c' → f c' ≤ f c)
    (hmul : ∀ c c', 1 < c → 1 < c' → f (c * c') = f c * f c') :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ c, 1 < c → f c = c ^ (-α) := by
  set g : ℝ → ℝ := fun t => -Real.log (f (Real.exp t))
  have hexp : ∀ t, 0 < t → 1 < Real.exp t := fun t ht => by simpa using Real.exp_lt_exp.2 ht
  have hadd : ∀ s t, 0 < s → 0 < t → g (s + t) = g s + g t := fun s t hs ht => by
    simp only [g]
    rw [Real.exp_add, hmul _ _ (hexp s hs) (hexp t ht),
      Real.log_mul (hpos _ (hexp s hs)).ne' (hpos _ (hexp t ht)).ne']
    ring
  have hmono : ∀ s t, 0 < s → s ≤ t → g s ≤ g t := fun s t hs hst => by
    simp only [g, neg_le_neg_iff]
    exact Real.log_le_log (hpos _ (hexp t (hs.trans_le hst)))
      (hanti _ _ (hexp s hs) (Real.exp_le_exp.2 hst))
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun t ht => by
    simp only [g, neg_nonneg]
    exact Real.log_nonpos (hpos _ (hexp t ht)).le (hle _ (hexp t ht))
  set α := g 1
  have hnat : ∀ (k : ℕ) (t : ℝ), 0 < t → g ((k + 1 : ℕ) * t) = (k + 1 : ℕ) * g t := by
    intro k t ht
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 + 1 : ℕ) : ℝ) * t = ((k + 1 : ℕ) : ℝ) * t + t by push_cast; ring,
        hadd _ _ (by positivity) ht, ih]
      push_cast; ring
  have hrat : ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → g (m / k) = m / k * α := by
    intro m k hm hk
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk0 : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    have h1 := hnat k' (((m' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) (by positivity)
    rw [mul_div_cancel₀ _ hk0.ne'] at h1
    have h2 := hnat m' 1 one_pos
    rw [mul_one] at h2
    rw [h2] at h1
    field_simp
    linarith
  have hlin : ∀ t, 0 < t → g t = α * t := by
    intro t ht
    have hα : 0 ≤ α := hg0 1 one_pos
    have key : ∀ k : ℕ, 1 ≤ k → |g t - α * t| ≤ α / k := by
      intro k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      set m := ⌊t * k⌋₊
      have hm1 : (m : ℝ) ≤ t * k := Nat.floor_le (by positivity)
      have hm2 : t * k < m + 1 := Nat.lt_floor_add_one _
      have hup : g t ≤ (m + 1 : ℕ) / k * α := by
        rw [← hrat (m + 1) k (by omega) hk]
        refine hmono _ _ ht ?_
        rw [le_div_iff₀ hk0]; push_cast; linarith
      have hlo : (m : ℝ) / k * α ≤ g t := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos'
        · rw [h0]; simp only [Nat.cast_zero, zero_div, zero_mul]; exact hg0 t ht
        · rw [← hrat m k hpos' hk]
          refine hmono _ _ (by positivity) ?_
          rw [div_le_iff₀ hk0]; linarith
      push_cast at hup
      have e1 : (m : ℝ) / k * α ≤ α * t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk0]; nlinarith
      have e2 : α * t ≤ ((m : ℝ) + 1) / k * α := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk0]; nlinarith
      have e3 : ((m : ℝ) + 1) / k * α - (m : ℝ) / k * α = α / k := by field_simp; ring
      rw [abs_le]; constructor <;> linarith
    have hlim : Tendsto (fun k : ℕ => α / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have : |g t - α * t| ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with k hk using key k hk
    have := abs_nonpos_iff.1 this
    linarith
  refine ⟨α, hg0 1 one_pos, fun c hc => ?_⟩
  have hlc : 0 < Real.log c := Real.log_pos hc
  have h1 := hlin (Real.log c) hlc
  simp only [g, Real.exp_log (by linarith : (0 : ℝ) < c)] at h1
  have h2 : Real.log (f c) = -α * Real.log c := by linarith
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (hpos c hc), h2]
  ring_nf

end PS
end GMS
