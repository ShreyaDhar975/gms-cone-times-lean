import GMSConeTimes.JCompare

/-!
# §5.1: Lemma `prop-F-pos`

**Lemma `prop-F-pos`.** There are `b > 0` and `N_*` such that for `N ≥ N_*` and every `n`,
`P(∃ i ∈ [n, Nn] with X(1,i) free of burgers) ≥ b`.

Proof as in the paper: second moment of `B_n = #{i ∈ [n+1, Nn] : X(1,i)` has no burgers`}`,
using the renewal identity `P(E_i ∩ E_j) = P(E_i) P(E_{j−i})` (`renewal_Ev`), the comparison
`P(J > Ni) ≥ (c/2) N^{−μ} P(J > i)` (`J_compare`), monotonicity of `i ↦ P(J > i)`, and a
second-moment (Paley–Zygmund) inequality (`second_moment`, proved here). Small `n` are handled
by `P(E_n) > 0`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### A second-moment inequality -/

lemma second_moment {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (I : Finset ι) (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i)) :
    (∑ i ∈ I, μ.real (E i)) ^ 2 ≤
      μ.real (⋃ i ∈ I, E i) * ∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j) := by
  set A := ⋃ i ∈ I, E i
  have hA : MeasurableSet A := Finset.measurableSet_biUnion I fun i _ => hE i
  set S1 := ∑ i ∈ I, μ.real (E i)
  set S2 := ∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j)
  set f : α → ℝ := fun x => ∑ i ∈ I, (E i).indicator 1 x
  set g : α → ℝ := A.indicator 1
  have hint : ∀ s, MeasurableSet s → Integrable (s.indicator (1 : α → ℝ)) μ :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  have hf : Integrable f μ := integrable_finsetSum _ fun i _ => hint _ (hE i)
  have hg : Integrable g μ := hint _ hA
  have hfg : ∀ x, f x * g x = f x := by
    intro x
    by_cases hx : x ∈ A
    · simp [g, Set.indicator_of_mem hx]
    · have : f x = 0 := Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (fun h => hx (Set.mem_biUnion hi h)) _
      simp [this]
  have hgg : ∀ x, g x * g x = g x := by
    intro x; by_cases hx : x ∈ A <;> simp [g, hx]
  have hff : (fun x => f x * f x) = fun x => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (1 : α → ℝ) x := by
    funext x
    simp only [f, Finset.sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
  have hff_int : Integrable (fun x => f x * f x) μ := by
    rw [hff]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hint _ ((hE i).inter (hE j))
  have I1 : ∫ x, f x ∂μ = S1 := by
    simp only [f]
    rw [integral_finsetSum _ (fun i _ => hint _ (hE i))]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hE i)
  have I2 : ∫ x, f x * f x ∂μ = S2 := by
    rw [hff, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      hint _ ((hE i).inter (hE j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint _ ((hE i).inter (hE j)))]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hE i).inter (hE j))
  have I3 : ∫ x, g x ∂μ = μ.real A := integral_indicator_one hA
  have key : ∀ t : ℝ, 0 ≤ S2 - 2 * t * S1 + t ^ 2 * μ.real A := by
    intro t
    have hpt : ∀ x, f x * f x - 2 * t * f x + t ^ 2 * g x = (f x - t * g x) ^ 2 := by
      intro x
      have h1 := hfg x; have h2 := hgg x
      have : (f x - t * g x) ^ 2 = f x * f x - 2 * t * (f x * g x) + t ^ 2 * (g x * g x) := by ring
      rw [this, h1, h2]
    have hnn : 0 ≤ ∫ x, (f x * f x - 2 * t * f x + t ^ 2 * g x) ∂μ :=
      integral_nonneg fun x => by rw [hpt x]; positivity
    have hi1 : Integrable (fun x => f x * f x - 2 * t * f x) μ := hff_int.sub (hf.const_mul (2 * t))
    have hi2 : Integrable (fun x => t ^ 2 * g x) μ := hg.const_mul _
    have hi3 : Integrable (fun x => 2 * t * f x) μ := hf.const_mul (2 * t)
    rw [integral_add hi1 hi2, integral_sub hff_int hi3, integral_const_mul, integral_const_mul,
      I1, I2, I3] at hnn
    linarith
  have hPa : 0 ≤ μ.real A := measureReal_nonneg
  rcases hPa.lt_or_eq with hpos | h0
  · have := key (S1 / μ.real A)
    have e : S2 - 2 * (S1 / μ.real A) * S1 + (S1 / μ.real A) ^ 2 * μ.real A =
        S2 - S1 ^ 2 / μ.real A := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hpos] at this
    linarith
  · have hS1 : S1 = 0 := by
      refine Finset.sum_eq_zero fun i hi => le_antisymm ?_ measureReal_nonneg
      rw [h0]
      exact measureReal_mono (Set.subset_biUnion_of_mem (u := E) hi) (measure_ne_top _ _)
    rw [hS1, ← h0]; simp

/-! ### The events `E_i = {X(1,i)` has no burgers`}` -/

variable {p : unitInterval}

def Ev (i : ℕ) : Set Seq := {X | (window X 1 i).burgers = []}

lemma measurableSet_Ev (i : ℕ) : MeasurableSet (Ev i) :=
  (depOn_window (a := 1) (b := (i : ℤ)) (fun r => r.burgers = [])).measurableSet

lemma prob_Ev (i : ℕ) : (mu p (Ev i)).toReal = (mu p (Jn i)).toReal := by
  have := measure_window_shift (p := p) (fun r => r.burgers = []) 1 i (-(i : ℤ) - 1)
  rw [show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring,
    show (i : ℤ) + (-(i : ℤ) - 1) = -1 by ring] at this
  simp only [Ev, Jn]
  rw [this]

lemma renewal_Ev {i j : ℕ} (hij : i < j) :
    mu p (Ev i ∩ Ev j) = mu p (Ev i) * mu p (Ev (j - i)) := by
  have e : Ev i ∩ Ev j = Ev i ∩ {X | (window X ((i : ℤ) + 1) j).burgers = []} := by
    ext X
    simp only [Ev, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hw : window X 1 j = reduce (segment X 1 i ++ segment X ((i : ℤ) + 1) j) := by
      unfold window
      rw [Sheffield.Proved.segment_append X 1 i j (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hw, reduce_append_noBurgers h1] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hw, reduce_append_noBurgers h1]
      exact h2
  have hdisj : Disjoint (Finset.Icc 1 (i : ℤ)) (Finset.Icc ((i : ℤ) + 1) j) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy
    omega
  have hind : mu p (Ev i ∩ {X | (window X ((i : ℤ) + 1) j).burgers = []}) =
      mu p (Ev i) * mu p {X | (window X ((i : ℤ) + 1) j).burgers = []} :=
    indep_inter p hdisj (depOn_window (fun r => r.burgers = []))
      (depOn_window (fun r => r.burgers = []))
  rw [e, hind]
  · congr 1
    have := measure_window_shift (p := p) (fun r => r.burgers = []) 1 ((j - i : ℕ) : ℤ) i
    rw [show (1 : ℤ) + i = i + 1 by ring,
      show ((j - i : ℕ) : ℤ) + i = j by push_cast [Nat.cast_sub hij.le]; ring] at this
    exact this

/-! ### Sums of a decreasing sequence -/

section sums

variable (e : ℕ → ℝ)

/-- `∑_{j ∈ (a, a+ℓ]} e_j`. -/
def Sm (a ℓ : ℕ) : ℝ := ∑ l ∈ Finset.range ℓ, e (a + 1 + l)

lemma Sm_add (a ℓ₁ ℓ₂ : ℕ) : Sm e a (ℓ₁ + ℓ₂) = Sm e a ℓ₁ + Sm e (a + ℓ₁) ℓ₂ := by
  simp only [Sm, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1; ring

variable {e}

lemma Sm_nonneg (he0 : ∀ i, 0 ≤ e i) (a ℓ : ℕ) : 0 ≤ Sm e a ℓ :=
  Finset.sum_nonneg fun _ _ => he0 _

lemma Sm_shift (hanti : ∀ i j, i ≤ j → e j ≤ e i) {a b : ℕ} (hab : b ≤ a) (ℓ : ℕ) :
    Sm e a ℓ ≤ Sm e b ℓ :=
  Finset.sum_le_sum fun l _ => hanti _ _ (by omega)

lemma Sm_mul_le (hanti : ∀ i j, i ≤ j → e j ≤ e i) (a ℓ : ℕ) :
    ∀ k : ℕ, Sm e a (k * ℓ) ≤ k * Sm e a ℓ
  | 0 => by simp [Sm]
  | k + 1 => by
    rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, Sm_add]
    have := Sm_mul_le hanti a ℓ k
    have h2 := Sm_shift hanti (show a ≤ a + k * ℓ by omega) ℓ
    push_cast; linarith

lemma Sm_blocks_ge (hanti : ∀ i j, i ≤ j → e j ≤ e i) (N : ℕ) :
    ∀ M : ℕ, (N : ℝ) * ∑ k ∈ Finset.range M, e (N * (k + 1)) ≤ Sm e 0 (N * M)
  | 0 => by simp [Sm]
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, show N * (M + 1) = N * M + N by ring, Sm_add, zero_add]
    have ih := Sm_blocks_ge hanti N M
    have h2 : (N : ℝ) * e (N * M + N) ≤ Sm e (N * M) N := by
      have : ∀ l ∈ Finset.range N, e (N * M + N) ≤ e (N * M + 1 + l) := fun l hl => by
        have := Finset.mem_range.1 hl
        exact hanti _ _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
      have := Finset.sum_le_sum this
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact this
    linarith

lemma Icc_sum_eq (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc (a + 1) b, e i = Sm e a (b - a) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Sm]
  rw [show b + 1 - (a + 1) = b - a by omega]

end sums

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-F-pos`** (conditional on the imported results). -/
theorem F_pos (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ b : ℝ, 0 < b ∧ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ n : ℕ,
      b ≤ (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X 1 i).burgers = []}).toReal := by
  set e : ℕ → ℝ := fun i => (mu p (Jn i)).toReal
  have he0 : ∀ i, 0 ≤ e i := fun i => ENNReal.toReal_nonneg
  have he1 : ∀ i, e i ≤ 1 := fun i => by
    simp only [e]; rw [← measureReal_def]; exact measureReal_le_one
  have hanti : ∀ i j, i ≤ j → e j ≤ e i := fun i j hij =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Jn_sub_Jm hij))
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  obtain ⟨c, hc, hJC⟩ := J_compare B hB hind p hp Shi Shi2 Sup NotMin MU MC hp0
  -- choose `N₀`: `(2/c) N^{μ−1} ≤ 1/2`
  have hpow : Tendsto (fun N : ℕ => (2 / c) * (N : ℝ) ^ (μ - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 - μ) (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub] using this.const_mul (2 / c)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hpow.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N := max N1 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1' := hN1 N (le_max_left _ _)
  -- the comparison at ratio `N`
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hJC N hN2 (c * (N : ℝ) ^ (-μ) / 2) (by positivity))
  have hcmp : ∀ i, e i ≤ (if i < i0 then 1 else 0) + (2 / c) * (N : ℝ) ^ μ * e (N * i) := by
    intro i
    by_cases hi : i < i0
    · simp only [hi, ite_true]
      have : 0 ≤ (2 / c) * (N : ℝ) ^ μ * e (N * i) := by have := he0 (N * i); positivity
      linarith [he1 i]
    · simp only [hi, ite_false, zero_add]
      have h := hi0 i (by omega)
      have e1 : c * (N : ℝ) ^ (-μ) - c * (N : ℝ) ^ (-μ) / 2 = c * (N : ℝ) ^ (-μ) / 2 := by ring
      rw [e1] at h
      have hNp : 0 < (N : ℝ) ^ μ := by positivity
      have e2 : (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2) = 1 := by
        rw [Real.rpow_neg (by positivity)]; field_simp
      calc e i = (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2) * e i := by rw [e2, one_mul]
        _ = (2 / c) * (N : ℝ) ^ μ * (c * (N : ℝ) ^ (-μ) / 2 * e i) := by ring
        _ ≤ (2 / c) * (N : ℝ) ^ μ * e (N * i) :=
            mul_le_mul_of_nonneg_left h (by positivity)
  set K := 16 / c * (N : ℝ) ^ μ
  have hK : 0 < K := by positivity
  -- lower bound for `S₁ = E B_n`, which tends to infinity
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp ((1 - μ) / 2)
    (by linarith)
  -- main estimate for large `n`
  have hS1big : ∀ᶠ n : ℕ in atTop, 1 + 4 * (i0 : ℝ) ≤ Sm e n (N * n - n) := by
    have hlim : Tendsto (fun n : ℕ => cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2))
        atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop (1 + 4 * (i0 : ℝ)), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hNn : 1 ≤ N * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    -- `S₁ ≥ (N − 1) n e(Nn) ≥ n e(Nn)`
    have h1 : (n : ℝ) * e (N * n) ≤ Sm e n (N * n - n) := by
      have hlen : n ≤ N * n - n := by
        have : 2 * n ≤ N * n := Nat.mul_le_mul_right n hN2
        omega
      have : ∀ l ∈ Finset.range (N * n - n), e (N * n) ≤ e (n + 1 + l) := fun l hl => by
        have := Finset.mem_range.1 hl; exact hanti _ _ (by omega)
      have h := Finset.sum_le_sum this
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      have : (n : ℝ) * e (N * n) ≤ ((N * n - n : ℕ) : ℝ) * e (N * n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (he0 _)
      exact this.trans h
    have h2 := hX (N * n) hNn
    have h3 : ((N * n : ℕ) : ℝ) ^ (-μ - (1 - μ) / 2) = (N : ℝ) ^ (-μ - (1 - μ) / 2) *
        (n : ℝ) ^ (-μ - (1 - μ) / 2) := by
      push_cast; exact Real.mul_rpow (by positivity) hn0.le
    have h4 : (n : ℝ) * (n : ℝ) ^ (-μ - (1 - μ) / 2) = (n : ℝ) ^ ((1 - μ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; congr 1; ring
    have : cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2) ≤ (n : ℝ) * e (N * n) := by
      calc cX * N ^ (-μ - (1 - μ) / 2) * (n : ℝ) ^ ((1 - μ) / 2)
          = (n : ℝ) * (cX * ((N * n : ℕ) : ℝ) ^ (-μ - (1 - μ) / 2)) := by
            rw [h3, ← h4]; push_cast; ring
        _ ≤ (n : ℝ) * e (N * n) := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 (hS1big.and (eventually_ge_atTop 1))
  set b1 := 1 / (1 + K)
  have hb1 : 0 < b1 := by positivity
  have he_pos : 0 < e n2 := by
    have := hX n2 (hn2 n2 le_rfl).2
    have hn2pos : (0 : ℝ) < n2 := by exact_mod_cast (hn2 n2 le_rfl).2
    exact lt_of_lt_of_le (mul_pos hcX (Real.rpow_pos_of_pos hn2pos _)) this
  refine ⟨min b1 (e n2), lt_min hb1 he_pos, N, fun N' hN' n => ?_⟩
  -- monotonicity in `N`
  have hmonoN : (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X 1 i).burgers = []}).toReal ≤
      (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N' * n ∧ (window X 1 i).burgers = []}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨i, h1, h2, h3⟩ =>
      ⟨i, h1, h2.trans (Nat.mul_le_mul_right n hN'), h3⟩)
  refine le_trans ?_ hmonoN
  by_cases hsmall : n < n2
  · -- small `n`: the event contains `E_n`
    have h1 : e n2 ≤ e n := hanti _ _ hsmall.le
    have h2 : (mu p (Ev n)).toReal ≤
        (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X 1 i).burgers = []}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        ⟨n, le_rfl, Nat.le_mul_of_pos_left n (by omega), hX⟩)
    rw [prob_Ev] at h2
    exact (min_le_right _ _).trans (h1.trans h2)
  · push Not at hsmall
    obtain ⟨hS1, hn1⟩ := hn2 n hsmall
    refine (min_le_left _ _).trans ?_
    set I := Finset.Icc (n + 1) (N * n)
    have hNn : n ≤ N * n := Nat.le_mul_of_pos_left n (by omega)
    set S1 := ∑ i ∈ I, (mu p).real (Ev i)
    have hS1e : S1 = Sm e n (N * n - n) := by
      rw [← Icc_sum_eq n (N * n) hNn]
      exact Finset.sum_congr rfl fun i _ => by rw [measureReal_def, prob_Ev]
    set T := Sm e 0 (N * n)
    -- the second moment
    have hpair : ∀ i ∈ I, ∀ j ∈ I, (mu p).real (Ev i ∩ Ev j) ≤
        (if i = j then e i else 0) + (if i < j then e i * e (j - i) else 0) +
          (if j < i then e j * e (i - j) else 0) := by
      intro i _ j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp only [h, ite_true, h.ne, ite_false, not_lt.2 h.le, zero_add, add_zero]
        rw [measureReal_def, renewal_Ev h, ENNReal.toReal_mul, prob_Ev, prob_Ev]
      · simp only [ite_true, lt_irrefl, ite_false, add_zero, Set.inter_self]
        rw [measureReal_def, prob_Ev]
      · simp only [h, ite_true, h.ne', ite_false, not_lt.2 h.le, zero_add]
        rw [Set.inter_comm, measureReal_def, renewal_Ev h, ENNReal.toReal_mul, prob_Ev, prob_Ev]
    have hinner : ∀ i ∈ I, ∑ j ∈ I, (if i < j then e i * e (j - i) else 0) ≤ e i * T := by
      intro i hi
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (he0 i)
      have hinj : Set.InjOn (fun j => j - i) (I.filter (fun j => i < j) : Set ℕ) := by
        intro j1 h1 j2 h2 h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
        simp only at h; omega
      rw [← Finset.sum_image (f := e) hinj]
      have hsub : (I.filter (fun j => i < j)).image (fun j => j - i) ⊆ Finset.Icc 1 (N * n) := by
        intro k hk
        simp only [Finset.mem_image, Finset.mem_filter, I, Finset.mem_Icc] at hk ⊢
        obtain ⟨j, ⟨⟨_, hj2⟩, hij⟩, rfl⟩ := hk
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => he0 k).trans (le_of_eq ?_)
      rw [show Finset.Icc 1 (N * n) = Finset.Icc (0 + 1) (N * n) from rfl, Icc_sum_eq 0 (N * n)
        (Nat.zero_le _), Nat.sub_zero]
    have hS2 : ∑ i ∈ I, ∑ j ∈ I, (mu p).real (Ev i ∩ Ev j) ≤ S1 + 2 * S1 * T := by
      have h1 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)
      simp only [Finset.sum_add_distrib] at h1
      have hA : ∑ i ∈ I, ∑ j ∈ I, (if i = j then e i else 0) = S1 := by
        rw [hS1e, ← Icc_sum_eq n (N * n) hNn]
        exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, if_pos hi]
      have hB' : ∑ i ∈ I, ∑ j ∈ I, (if i < j then e i * e (j - i) else 0) ≤ S1 * T := by
        refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, hS1e, ← Icc_sum_eq n (N * n) hNn]
      have hC' : ∑ i ∈ I, ∑ j ∈ I, (if j < i then e j * e (i - j) else 0) ≤ S1 * T := by
        rw [Finset.sum_comm]; exact hB'
      linarith
    -- the bound on `T`
    have hT : T ≤ 2 * i0 + 8 / c * (N : ℝ) ^ μ * S1 := by
      have hb : T ≤ i0 + (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) := by
        have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N * n)) => hcmp (k + 1)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
        have hcnt : ∑ k ∈ Finset.range (N * n), (if k + 1 < i0 then (1 : ℝ) else 0) ≤ i0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ((Finset.range (N * n)).filter (fun k => k + 1 < i0)) ⊆ Finset.range i0 :=
            fun k hk => by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
          have := Finset.card_le_card this
          rw [Finset.card_range] at this
          exact_mod_cast this
        simp only [T, Sm, zero_add, add_comm 1] at this ⊢
        linarith
      have hc' := Sm_blocks_ge hanti N (N * n)
      have hd : Sm e 0 (N * (N * n)) ≤ T + (N + 1) * S1 := by
        have hsplit : N * (N * n) = n + (N + 1) * (N * n - n) := by
          have h2n : n ≤ N * n := hNn
          zify [h2n, Nat.mul_le_mul_left N h2n]
          ring
        rw [hsplit, Sm_add, zero_add]
        have h1 := Sm_mul_le hanti n (N * n - n) (N + 1)
        have h2 : Sm e 0 n ≤ T := by
          simp only [T]
          rw [show N * n = n + (N * n - n) by omega, Sm_add]
          linarith [Sm_nonneg he0 (0 + n) (N * n - n)]
        rw [← hS1e] at h1
        push_cast at h1
        linarith
      have hN0 : (0 : ℝ) < N := by linarith
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) :=
        Finset.sum_nonneg fun _ _ => he0 _
      have hsumb : ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) ≤ (T + (N + 1) * S1) / N := by
        rw [le_div_iff₀ hN0, mul_comm]; exact hc'.trans hd
      have hNμ : (N : ℝ) ^ μ = N * (N : ℝ) ^ (μ - 1) := by
        rw [Real.rpow_sub hN0, Real.rpow_one]; field_simp
      have hk1 : (2 / c) * (N : ℝ) ^ (μ - 1) ≤ 1 / 2 := hN1'
      have hS10 : 0 ≤ S1 := by rw [hS1e]; exact Sm_nonneg he0 _ _
      have hT0 : 0 ≤ T := Sm_nonneg he0 _ _
      have key : (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1)) ≤
          (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) := by
        calc (2 / c) * (N : ℝ) ^ μ * ∑ k ∈ Finset.range (N * n), e (N * (k + 1))
            ≤ (2 / c) * (N : ℝ) ^ μ * ((T + (N + 1) * S1) / N) :=
              mul_le_mul_of_nonneg_left hsumb (by positivity)
          _ = (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) := by
              rw [hNμ]; field_simp
      have hk2 : (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1) ≤ 4 / c * (N : ℝ) ^ μ * S1 := by
        rw [hNμ]
        have : (N + 1 : ℝ) ≤ 2 * N := by linarith
        have hpos : 0 ≤ (2 / c) * (N : ℝ) ^ (μ - 1) := by positivity
        calc (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1)
            ≤ (2 / c) * (N : ℝ) ^ (μ - 1) * ((2 * N) * S1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hS10) hpos
          _ = 4 / c * (N * (N : ℝ) ^ (μ - 1)) * S1 := by ring
      have hk3 : (2 / c) * (N : ℝ) ^ (μ - 1) * T ≤ T / 2 := by nlinarith
      have hk4 : 0 ≤ 4 / c * (N : ℝ) ^ μ * S1 := by positivity
      have hsplit2 : (2 / c) * (N : ℝ) ^ (μ - 1) * (T + (N + 1) * S1) =
          (2 / c) * (N : ℝ) ^ (μ - 1) * T + (2 / c) * (N : ℝ) ^ (μ - 1) * ((N + 1) * S1) := by ring
      have h88 : 8 / c * (N : ℝ) ^ μ * S1 = 2 * (4 / c * (N : ℝ) ^ μ * S1) := by ring
      linarith
    -- Paley–Zygmund
    have hPZ := second_moment (mu p) I Ev measurableSet_Ev
    have hsubA : (⋃ i ∈ I, Ev i) ⊆ {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X 1 i).burgers = []} := by
      intro X hX
      simp only [Set.mem_iUnion, I, Finset.mem_Icc] at hX
      obtain ⟨i, ⟨h1, h2⟩, h3⟩ := hX
      exact ⟨i, by omega, h2, h3⟩
    have hPA : (mu p).real (⋃ i ∈ I, Ev i) ≤
        (mu p {X | ∃ i : ℕ, n ≤ i ∧ i ≤ N * n ∧ (window X 1 i).burgers = []}).toReal := by
      rw [measureReal_def]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubA)
    set PA := (mu p).real (⋃ i ∈ I, Ev i)
    have hPA0 : 0 ≤ PA := measureReal_nonneg
    have hS1pos : 0 < S1 := by rw [hS1e]; linarith [(Nat.cast_nonneg i0 : (0 : ℝ) ≤ i0)]
    -- `S₁² ≤ PA (S₁ + 2 S₁ T) ≤ PA S₁ (1 + 4 i₀ + K S₁)` and `1 + 4 i₀ ≤ S₁`
    have h1 : S1 ^ 2 ≤ PA * (S1 + 2 * S1 * T) :=
      hPZ.trans (mul_le_mul_of_nonneg_left hS2 hPA0)
    have h2 : S1 + 2 * S1 * T ≤ S1 * ((1 + 4 * i0) + K * S1) := by
      have : 2 * S1 * T ≤ 2 * S1 * (2 * i0 + 8 / c * (N : ℝ) ^ μ * S1) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have r1 : 2 * S1 * (2 * i0 + 8 / c * (N : ℝ) ^ μ * S1) = 4 * i0 * S1 + K * S1 * S1 := by
        simp only [K]; ring
      have r2 : S1 * ((1 + 4 * i0) + K * S1) = S1 + 4 * i0 * S1 + K * S1 * S1 := by ring
      linarith
    have h3 : S1 * ((1 + 4 * i0) + K * S1) ≤ S1 * (S1 * (1 + K)) := by
      rw [← hS1e] at hS1
      have : (1 + 4 * i0) + K * S1 ≤ S1 * (1 + K) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hS1pos.le
    have h4 : S1 ^ 2 ≤ PA * (S1 ^ 2 * (1 + K)) := by
      have := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hPA0)
      nlinarith
    have h5 : b1 ≤ PA := by
      simp only [b1]
      rw [div_le_iff₀ (by positivity)]
      have hs2 : 0 < S1 ^ 2 := by positivity
      nlinarith
    exact h5.trans hPA

end PS
end GMS
