import GMSConeTimes.XAsympReg2
import GMSConeTimes.KReg

/-!
# Lemma `prop-X-asymp'`, eq. `eqn-X-order-asymp'`: the event `(R'_n)^*(C)`

`(R'_n)^*(C)` is the event that
1. `X(−j,−1)` contains a hamburger or a cheeseburger order for each `j ∈ [1,n]`;
2. `X(−n,−1)` contains at least `C⁻¹ n^{1/2}` burgers of each type and at most `C n^{1/2}` burgers;
3. `|X(−n,−1)| ≤ C n^{1/2}`.

`X_asymp'_star`: there is `C₀` such that for every `C ≥ C₀`, `P((R'_n)^*(C)) ≥ n^{−μ'+o(1)}`.

ROUTE. The paper says the estimate "is proven similarly, but with the word `X` read in the
reverse direction". Here:
* The events are moved to the window `X(1,n)` by stationarity. Condition 1 becomes: every suffix
  `X(i,n)` contains an `H`/`C` order.
* Multi-scale part (`QS`, `SS`). The block `[1, L]` comes first and the recursion `[L+1, N]` after
  it, so the small scales sit near the end of the window, i.e. near `−1`. A suffix of the block
  followed by the recursion word keeps an `H`/`C` order. Either the block suffix has one, or it has
  fewer `b`-burgers than the recursion word has `b`-orders (`cO_uv_ge`).
* Block estimate on the negative side `X(1−L, 0)`, as for `R_n(C)`. The negative half of `Z` stays
  in the `η`-neighbourhood of the `3π/2`-cone and ends in the first quadrant (Lemma
  `prop-bm-cone-asymp`, `σ = −1`, for the path built from `B ∘ σ`).
* One more ingredient, not in the paper: the suffix windows `X(1−j, 0)` must have few `F`'s,
  uniformly in `j ≤ L`. Their probability of having `≥ η L^{1/2}` `F`'s is bounded by a union bound
  over `j`, using the stretched form of Lemma `prop-few-F` (`few_F_of_shimura`) with an exponent
  `ν ∈ (μ', 1/2)`. Here `μ' < 1/2` (`coneMu'_lt_half`).
* Condition 2's lower bound comes from one extra block at the far end (`X(−n, ·)`). Its path dips
  below `−A` in each coordinate, as in `XAsympReg2.lean`, and it uses the support theorem.

FAITHFULNESS: for every `C ≥ C₀` and all large `n`, as for `R'_n(C)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

namespace GMS
namespace XA

/-! ### Walk bound for burgers -/

section walk

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

/-- Burgers are at most the total increase plus the orders and `F`'s. -/
theorem cB_le_walk_add (b : Burger) (a : ℤ) (m : ℕ) :
    (cB (window X a (a + m - 1)) b : ℝ) ≤ ((dB X b (a + m - 1) - dB X b (a - 1) : ℤ) : ℝ) +
      cO (window X a (a + m - 1)) b + cF (window X a (a + m - 1)) := by
  have h1 := cO_Y_le_window X a (a + m - 1) b
  have h2 := cB_sub_cO b _ (flex_not_mem_seg X hX a (a + m - 1))
  rw [sum_seg] at h2
  rw [cB_window_Y]
  have : (cB (reduce (segment (Y X) a (a + m - 1))) b : ℤ) ≤
      (dB X b (a + m - 1) - dB X b (a - 1)) + (cO (window X a (a + m - 1)) b : ℤ) +
        cF (window X a (a + m - 1)) := by
    have : ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) ≤
        ((cO (window X a (a + m - 1)) b + cF (window X a (a + m - 1)) : ℕ) : ℤ) := by
      exact_mod_cast h1
    push_cast at this
    linarith
  exact_mod_cast this

end walk

/-! ### The `3π/2`-cone functional on a general time range -/

/-- `sup_t min(U⁻, V⁻)` over the range of `ρ`. -/
def NMr (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) (γ : PathT) : ℝ :=
  ‖minNeg.comp (γ.comp ρ)‖

lemma continuous_NMr (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) : Continuous (NMr ρ) :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp minNeg).comp
    (ContinuousMap.continuous_precomp ρ))

lemma NMr_lt {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {γ : PathT} {η : ℝ}
    (h : NMr ρ γ < η) (t : Set.Icc (-1 : ℝ) 1) : ∃ b, -η < crd b (γ (ρ t)) := by
  have h1 := (ContinuousMap.norm_coe_le_norm (minNeg.comp (γ.comp ρ)) t).trans_lt h
  simp only [ContinuousMap.comp_apply, minNeg, ContinuousMap.coe_mk, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (le_min (le_max_left _ _) (le_max_left _ _)), min_lt_iff, max_lt_iff,
    max_lt_iff] at h1
  rcases h1 with h1 | h1
  · exact ⟨.H, by change -η < (γ (ρ t)).1; linarith [h1.2]⟩
  · exact ⟨.C, by change -η < (γ (ρ t)).2; linarith [h1.2]⟩

lemma NMr_le {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {γ : PathT} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, -c ≤ (γ (ρ t)).1 ∨ -c ≤ (γ (ρ t)).2) : NMr ρ γ ≤ c := by
  refine (ContinuousMap.norm_le _ hc).2 fun t => ?_
  simp only [ContinuousMap.comp_apply, minNeg, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_min (le_max_left _ _) (le_max_left _ _))]
  rcases h t with h1 | h1
  · exact (min_le_left _ _).trans (max_le hc (by linarith))
  · exact (min_le_right _ _).trans (max_le hc (by linarith))

/-- `max(NMr ρ₋ γ, ‖γ ∘ ρ₋‖ − K)`. -/
def NMUn (K : ℝ) (γ : PathT) : ℝ := max (NMr rhoN γ) (‖γ.comp rhoN‖ - K)

lemma continuous_NMUn (K : ℝ) : Continuous (NMUn K) :=
  (continuous_NMr rhoN).max
    ((continuous_norm.comp (ContinuousMap.continuous_precomp rhoN)).sub continuous_const)

lemma NMUn_lt {K η : ℝ} {γ : PathT} (h : NMUn K γ < η) :
    NMr rhoN γ < η ∧ ∀ t b, |crd b (γ (rhoN t))| < K + η := by
  refine ⟨lt_of_le_of_lt (le_max_left _ _) h, fun t b => ?_⟩
  have h2 : ‖γ.comp rhoN‖ < K + η := by
    have := lt_of_le_of_lt (le_max_right _ _) h; linarith
  have h3 := (ContinuousMap.norm_coe_le_norm (γ.comp rhoN) t).trans_lt h2
  simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at h3
  cases b
  · exact h3.2
  · exact h3.1

lemma NMUn_le {K c : ℝ} {γ : PathT} (hK : 0 ≤ K) (h1 : NMr rhoN γ ≤ c)
    (h2 : ∀ t, |(γ (rhoN t)).1| ≤ K ∧ |(γ (rhoN t)).2| ≤ K) (hc : 0 ≤ c) : NMUn K γ ≤ c := by
  refine max_le h1 ?_
  have : ‖γ.comp rhoN‖ ≤ K := by
    refine (ContinuousMap.norm_le _ hK).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (h2 t).1 (h2 t).2
  linarith

lemma rhoN_nonpos (t : Set.Icc (-1 : ℝ) 1) : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 :=
  min_le_right _ _

/-! ### Few `F`'s in all suffix windows -/

/-- Some suffix window `X(1−j, 0)`, `j ≤ L`, has at least `η L^{1/2}` `F`'s. -/
def BadS (η : ℝ) (L : ℕ) : Set Seq :=
  ⋃ j ∈ Finset.Icc 1 L, {X | η * √(L : ℝ) ≤ (cF (window X (1 - (j : ℤ)) 0) : ℝ)}

lemma measurableSet_BadS (η : ℝ) (L : ℕ) : MeasurableSet (BadS η L) :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    (depOn_window (fun r => η * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet

lemma cF_le_seg (X : Seq) (a : ℤ) (m : ℕ) : cF (window X a (a + m - 1)) ≤ m := by
  have h1 : cF (window X a (a + m - 1)) ≤ (window X a (a + m - 1)).orders.length :=
    List.count_le_length
  have h2 := Sheffield.Proved.Frac.reduce_length_le (segment X a (a + m - 1))
  rw [length_seg] at h2
  unfold Reduced.length at h2
  unfold window at h1 ⊢
  omega

section badS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- `P(BadS η L) → 0`. -/
theorem tendsto_badS (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun L => (mu p (BadS η L)).toReal) atTop (𝓝 0) := by
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  have hμ2 : coneMu' p < 1 / 2 := KR.coneMu'_lt_half hp0 hp
  set ν := (coneMu' p + 1 / 2) / 2
  have hν1 : coneMu' p < ν := by simp only [ν]; linarith
  have hν2 : ν < 1 / 2 := by simp only [ν]; linarith
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨C, hC⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hν1 4
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  -- eventually `L^ν ≤ η L^{1/2}`
  have hpow : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ ν ≤ η * √(L : ℝ) := by
    have h := (tendsto_rpow_neg_atTop (y := 1 / 2 - ν) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [(h.eventually (ge_mem_nhds hη)), eventually_ge_atTop 1] with L hL hL1
    simp only [Function.comp_apply] at hL
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have e : (L : ℝ) ^ ν = (L : ℝ) ^ (-(1 / 2 - ν)) * √(L : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL0]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)
  -- the bound
  have hbd : ∀ᶠ L : ℕ in atTop, (mu p (BadS η L)).toReal ≤ C' / η ^ 4 / L := by
    filter_upwards [hpow, eventually_ge_atTop 1] with L hLp hL1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
    have hηs : 0 < η * √(L : ℝ) := by positivity
    have hterm : ∀ j ∈ Finset.Icc 1 L,
        mu p {X | η * √(L : ℝ) ≤ (cF (window X (1 - (j : ℤ)) 0) : ℝ)} ≤
          ENNReal.ofReal (C' * ((η * √(L : ℝ)) ^ 4)⁻¹) := by
      intro j hj
      obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.1 hj
      by_cases hjs : (j : ℝ) < η * √(L : ℝ)
      · have : {X : Seq | η * √(L : ℝ) ≤ (cF (window X (1 - (j : ℤ)) 0) : ℝ)} = ∅ := by
          ext X
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have := cF_le_seg X (1 - (j : ℤ)) j
          rw [show (1 - (j : ℤ)) + j - 1 = 0 by ring] at this
          have : (cF (window X (1 - (j : ℤ)) 0) : ℝ) ≤ j := by exact_mod_cast this
          linarith
        rw [this, measure_empty]; exact bot_le
      · push Not at hjs
        have hj0 : (0 : ℝ) < j := lt_of_lt_of_le hηs hjs
        have e := measure_window_shift (p := p) (fun r => η * √(L : ℝ) ≤ (cF r : ℝ)) 1 j (-(j : ℤ))
        rw [show (1 : ℤ) + -(j : ℤ) = 1 - j by ring, show (j : ℤ) + -(j : ℤ) = 0 by ring] at e
        rw [e]
        have hjν : (j : ℝ) ^ ν ≤ η * √(L : ℝ) :=
          (Real.rpow_le_rpow hj0.le (by exact_mod_cast hjL) hν0).trans hLp
        calc mu p {X | η * √(L : ℝ) ≤ (cF (window X 1 j) : ℝ)}
            ≤ mu p {X | ∃ i ≥ j, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} :=
              measure_mono fun X hX => ⟨j, le_rfl, hjν.trans hX⟩
          _ ≤ ENNReal.ofReal (C * (j : ℝ) ^ (-((4 : ℕ) : ℝ))) := hC j hj1
          _ ≤ ENNReal.ofReal (C' * ((η * √(L : ℝ)) ^ 4)⁻¹) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h4 : (j : ℝ) ^ (-((4 : ℕ) : ℝ)) = ((j : ℝ) ^ 4)⁻¹ := by
                rw [Real.rpow_neg hj0.le, Real.rpow_natCast]
              rw [h4]
              have hpos : 0 ≤ ((j : ℝ) ^ 4)⁻¹ := by positivity
              calc C * ((j : ℝ) ^ 4)⁻¹ ≤ C' * ((j : ℝ) ^ 4)⁻¹ :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
                _ ≤ C' * ((η * √(L : ℝ)) ^ 4)⁻¹ := by
                    refine mul_le_mul_of_nonneg_left ?_ hC'
                    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hηs.le hjs 4)
    have hsum := (measure_biUnion_finset_le (Finset.Icc 1 L)
      (fun j => {X : Seq | η * √(L : ℝ) ≤ (cF (window X (1 - (j : ℤ)) 0) : ℝ)})).trans
      (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hfin : (L : ℝ≥0∞) * ENNReal.ofReal (C' * ((η * √(L : ℝ)) ^ 4)⁻¹) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have := ENNReal.toReal_mono hfin hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, show √(L : ℝ) ^ 4 = (L : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hL0.le]]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (C' / η ^ 4)) (Eventually.of_forall fun _ =>
      ENNReal.toReal_nonneg) hbd

/-- `block_of_limit` with a general bad event. -/
lemma block_of_limit_bad (p : unitInterval)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) {η κ : ℝ}
    (S Bad : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L)) (hBad : ∀ L, MeasurableSet (Bad L))
    (hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0))
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Phi hN e η κ (ZnPath L X 1) → X ∉ Bad L → X ∈ S L)
    {v : ℝ} (hv : 0 < v) (hI : v ≤ ∫ ω, Phi hN e η κ (Zlimit B p 1 ω) ∂P') :
    ∀ᶠ L in atTop, v / 2 ≤ (mu p (S L)).toReal := by
  have hlim := burger_limit p 1 one_pos P' B hB hind (Phi hN e η κ)
  have h := eventually_lower (p := p) (Phi hN e η κ) (fun γ => (PhiF_mem _ _ _ _ _).1)
    (fun γ => (PhiF_mem _ _ _ _ _).2) S Bad hS hBad hincl hBad0 hlim (lt_of_lt_of_le hv hI)
  filter_upwards [h] with L hL
  linarith

end badS

/-! ### Events -/

/-- Block event for `(R'_n)^*`: every suffix `X(i,L)` has an `H`/`C` order or few `b`-burgers for
some `b`, and `X(1,L)` has at least `θ(2L)^{1/2}` orders of each type. -/
def SS (θ δ : ℝ) (L : ℕ) : Set Seq :=
  {X | (∀ i : ℕ, 1 ≤ i → i ≤ L → 0 < cO (window X i L) .H + cO (window X i L) .C ∨
      ∃ b, (cB (window X i L) b : ℝ) + 1 ≤ θ * √(δ * L / 2)) ∧
    ∀ b, θ * √(2 * L) ≤ cO (window X 1 L) b}

def SSU (θ δ K : ℝ) (L : ℕ) : Set Seq :=
  {X | X ∈ SS θ δ L ∧ (lenR (window X 1 L) : ℝ) ≤ K * √(L : ℝ)}

/-- Recursion event: every suffix `X(i,N)` has an `H`/`C` order, and `X(1,N)` has at least
`⌊θ N^{1/2}⌋` orders of each type. -/
def QS (θ : ℝ) (N : ℕ) : Set Seq :=
  {X | (∀ i : ℕ, 1 ≤ i → i ≤ N → 0 < cO (window X i N) .H + cO (window X i N) .C) ∧
    ∀ b, ⌊θ * √(N : ℝ)⌋₊ ≤ cO (window X 1 N) b}

def QSU (θ K : ℝ) (N : ℕ) : Set Seq :=
  {X | X ∈ QS θ N ∧ (lenR (window X 1 N) : ℝ) ≤ K * √(N : ℝ)}

lemma win_agree {X X' : Seq} {N : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 (N : ℤ), X i = X' i) {i : ℕ} (hi : 1 ≤ i) :
    window X i N = window X' i N :=
  window_eq_of_agree fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)

lemma depOn_SS (θ δ : ℝ) (L : ℕ) : Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (SS θ δ L) := by
  intro X X' h
  simp only [SS, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => imp_congr_right fun _ => ?_) ?_
  · rw [win_agree h hi]
  · have := win_agree h (i := 1) le_rfl
    simp only [Nat.cast_one] at this
    rw [this]

lemma depOn_SSU (θ δ K : ℝ) (L : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (SSU θ δ K L) := by
  intro X X' h
  have h1 := depOn_SS θ δ L X X' h
  have h2 := win_agree h (i := 1) le_rfl
  simp only [Nat.cast_one] at h2
  simp only [SSU, Set.mem_ofPred_eq]
  rw [h2]
  exact and_congr h1 Iff.rfl

lemma depOn_QS (θ : ℝ) (N : ℕ) : Sheffield.Proved.IS.DepOn (Finset.Icc 1 (N : ℤ)) (QS θ N) := by
  intro X X' h
  simp only [QS, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => imp_congr_right fun _ => ?_) ?_
  · rw [win_agree h hi]
  · have := win_agree h (i := 1) le_rfl
    simp only [Nat.cast_one] at this
    rw [this]

lemma depOn_QSU (θ K : ℝ) (N : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (N : ℤ)) (QSU θ K N) := by
  intro X X' h
  have h1 := depOn_QS θ N X X' h
  have h2 := win_agree h (i := 1) le_rfl
  simp only [Nat.cast_one] at h2
  simp only [QSU, Set.mem_ofPred_eq]
  rw [h2]
  exact and_congr h1 Iff.rfl

/-! ### The recursion step -/

lemma win_split (X : Seq) {i L N : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) (hLN : L ≤ N) :
    window X i N = reduce (segment X i L ++ segment X ((L : ℤ) + 1) N) := by
  unfold window
  rw [Sheffield.Proved.segment_append X i L N (by omega) (by exact_mod_cast hLN)]

lemma win_shift_gen (X : Seq) {i L M N : ℕ} (hNL : N = L + M) (hi : L < i) :
    window (fun n => X (n + L)) ((i - L : ℕ) : ℤ) M = window X i N := by
  rw [window_translate]
  congr 1
  · push_cast [Nat.cast_sub hi.le]; ring
  · push_cast [hNL]; ring

theorem stepS_incl {θ δ : ℝ} (hθ : 0 ≤ θ) {N M L : ℕ} (hNL : N = L + M)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (X : Seq) (h1 : X ∈ SS θ δ L)
    (h2 : (fun n => X (n + L)) ∈ QS θ M) : X ∈ QS θ N := by
  obtain ⟨hu1, hu2⟩ := h1
  obtain ⟨hv1, hv2⟩ := h2
  have hvM : window (fun n => X (n + L)) 1 M = window X ((L : ℤ) + 1) N := win_shift X hNL
  refine ⟨fun i hi1 hiN => ?_, fun b => ?_⟩
  · by_cases hiL : i ≤ L
    · rw [win_split X hi1 hiL (by omega)]
      rcases hu1 i hi1 hiL with h | ⟨b, hb⟩
      · have e1 := cO_le_uv (segment X i L) (segment X ((L : ℤ) + 1) N) .H
        have e2 := cO_le_uv (segment X i L) (segment X ((L : ℤ) + 1) N) .C
        unfold window at h
        omega
      · have hvb := hv2 b
        rw [hvM] at hvb
        have hlt : cB (window X i L) b + 1 ≤ cO (window X ((L : ℤ) + 1) N) b := by
          refine (Nat.le_floor ?_).trans hvb
          push_cast
          exact hb.trans (sqrt_mono_mul hθ hM)
        have h3 := cO_uv_ge (segment X i L) (segment X ((L : ℤ) + 1) N) b
        unfold window at hlt
        cases b <;> omega
    · push Not at hiL
      have hv := hv1 (i - L) (by omega) (by omega)
      rwa [win_shift_gen X hNL hiL] at hv
  · have h := cO_le_uv (segment X 1 L) (segment X ((L : ℤ) + 1) N) b
    have hseg := seg_split X (show L ≤ N by omega)
    have hw : window X 1 N = reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) N) := by
      unfold window; rw [hseg]
    rw [hw]
    refine le_trans ?_ h
    exact floor_le_of hθ ((sqrt_mono_mul hθ hN).trans (hu2 b))

theorem stepSU_incl {θ δ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) {N M L : ℕ} (hNL : N = L + M)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (hM4 : 4 * (M : ℝ) ≤ N) (X : Seq)
    (h1 : X ∈ SSU θ δ K L) (h2 : (fun n => X (n + L)) ∈ QSU θ (2 * K) M) :
    X ∈ QSU θ (2 * K) N := by
  refine ⟨stepS_incl hθ hNL hM hN X h1.1 h2.1, ?_⟩
  have h2' := h2.2
  rw [win_shift X hNL] at h2'
  have h1' := h1.2
  have hseg := seg_split X (show L ≤ N by omega)
  have hlen := lenR_uv (segment X 1 L) (segment X ((L : ℤ) + 1) N)
  unfold window at h1' h2' ⊢
  rw [hseg]
  have hLN : √(L : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ N by omega))
  have hMN := two_sqrt_le hM4
  have hlen' : (lenR (reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) N)) : ℝ) ≤
      lenR (reduce (segment X 1 L)) + lenR (reduce (segment X ((L : ℤ) + 1) N)) := by
    exact_mod_cast hlen
  nlinarith [mul_le_mul_of_nonneg_left hLN hK, mul_le_mul_of_nonneg_left hMN hK]

/-! ### Base words -/

lemma reduce_drop_pairsH (j : ℕ) : ∀ k, (reduce ((pairsH j).drop k)).burgers = [] := by
  induction j with
  | zero => intro k; simp [pairsH, reduce, Reduced.empty]
  | succ j ih =>
    intro k
    rcases k with _ | _ | k
    · simp only [List.drop_zero, reduce]
      rw [foldl_pairsH']; rfl
    · rw [pairsH_succ, List.drop_succ_cons, List.drop_zero]
      simp only [reduce, List.foldl_cons]
      rw [foldl_pairsH']
      rfl
    · rw [pairsH_succ, List.drop_succ_cons, List.drop_succ_cons]
      exact ih k

def baseOrdS (θ : ℝ) (N : ℕ) : List Demand :=
  List.replicate (⌊θ * √(N : ℝ)⌋₊ + 1 + (N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) % 2) (.ord .H) ++
    List.replicate ⌊θ * √(N : ℝ)⌋₊ (.ord .C)

def baseS (θ : ℝ) (N : ℕ) : List Sym :=
  if N = 0 then [] else
    pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) / 2) ++ (baseOrdS θ N).map Demand.toSym

lemma baseS_length {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (N : ℕ) : (baseS θ N).length = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [baseS]
  have h := four_floor_le hθ hθ4 hN
  simp only [baseS, show N ≠ 0 by omega, ite_false, baseOrdS, List.length_append,
    List.length_map, List.length_replicate, pairsH_length]
  omega

lemma flex_not_mem_baseS (θ : ℝ) (N : ℕ) : Sym.flex ∉ baseS θ N := by
  unfold baseS
  split_ifs
  · simp
  · simp only [List.mem_append, not_or]
    exact ⟨flex_not_mem_pairsH _, by simp [baseOrdS, Demand.toSym]⟩

lemma reduce_append_noBurger (u v : List Sym) (hu : reduce u = Reduced.empty) :
    reduce (u ++ v) = reduce v := by
  simp only [reduce, List.foldl_append]
  change v.foldl Reduced.step (reduce u) = _
  rw [hu]

lemma cO_ord_pos (os : List Demand) (hne : os ≠ []) (hos : ∀ o ∈ os, o ≠ .flex) :
    0 < os.count (.ord .H) + os.count (.ord .C) := by
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil os hne
  rcases o with b | _
  · cases b
    · have := List.count_pos_iff.2 ho; omega
    · have := List.count_pos_iff.2 ho; omega
  · exact absurd rfl (hos _ ho)

lemma segment_drop (X : Seq) {i N : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    segment X i N = (segment X 1 N).drop (i - 1) := by
  have h := Sheffield.Proved.segment_append X 1 ((i : ℤ) - 1) N (by omega) (by omega)
  have hl := length_seg X 1 (i - 1)
  rw [show (1 : ℤ) + ((i - 1 : ℕ) : ℤ) - 1 = (i : ℤ) - 1 by push_cast [Nat.cast_sub hi]; ring] at hl
  rw [h, show (i : ℤ) - 1 + 1 = i by ring, ← hl, List.drop_left]

lemma baseS_QSU {θ K : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hK : 2 ≤ K) {N : ℕ} (hN : 1 ≤ N)
    {X : Seq} (hX : segment X 1 N = baseS θ N) : X ∈ QSU θ (2 * K) N := by
  have hN0 : N ≠ 0 := by omega
  have h4 := four_floor_le hθ hθ4 hN
  set m := ⌊θ * √(N : ℝ)⌋₊
  set j := (N - 2 * m - 1) / 2
  set os := baseOrdS θ N
  have hX' : segment X 1 N = pairsH j ++ os.map Demand.toSym := by
    rw [hX]; simp only [baseS, hN0, ite_false]; rfl
  have hpe : reduce (pairsH j) = Reduced.empty := by
    simp only [reduce]; rw [foldl_pairsH']
  have hred : window X 1 N = ⟨os, []⟩ := by
    rw [window, hX', reduce_append_noBurger _ _ hpe, reduce_orders]
  have hosne : ∀ o ∈ os, o ≠ .flex := by
    intro o ho; simp only [os, baseOrdS, List.mem_append, List.mem_replicate] at ho
    rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hlenp : (pairsH j).length = 2 * j := pairsH_length j
  have hlenos : os.length = m + 1 + (N - 2 * m - 1) % 2 + m := by
    simp [os, baseOrdS]; try rfl
  have hNe : N = 2 * j + os.length := by rw [hlenos]; omega
  have hm : (m : ℝ) ≤ θ * √(N : ℝ) := Nat.floor_le (by positivity)
  have hs : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  refine ⟨⟨fun i hi1 hiN => ?_, fun b => ?_⟩, ?_⟩
  · rw [window, segment_drop X hi1 hiN, hX']
    by_cases hij : i - 1 < 2 * j
    · rw [List.drop_append_of_le_length (by omega)]
      have h3 := cO_uv_ge ((pairsH j).drop (i - 1)) (os.map Demand.toSym) .H
      have hb0 : cB (reduce ((pairsH j).drop (i - 1))) .H = 0 := by
        simp [cB, reduce_drop_pairsH]
      rw [reduce_orders, hb0] at h3
      have : 0 < cO (⟨os, []⟩ : Reduced) .H := by
        simp only [cO, os, baseOrdS, List.count_append, List.count_replicate]; simp
      omega
    · push Not at hij
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← List.map_drop,
        reduce_orders]
      simp only [cO]
      refine cO_ord_pos _ ?_ fun o ho => hosne o (List.mem_of_mem_drop ho)
      intro h
      have := List.length_drop (l := os) (i := i - 1 - (pairsH j).length)
      rw [h, List.length_nil] at this
      omega
  · rw [hred]
    cases b
    · simp [cO, os, baseOrdS, List.count_replicate]
    · simp [cO, os, baseOrdS, List.count_replicate]; omega
  · rw [hred]
    simp only [lenR, List.length_nil, add_zero]
    rw [hlenos]
    have he : (N - 2 * m - 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have he' : (((N - 2 * m - 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast he
    push_cast
    nlinarith

/-! ### The block estimate on the negative side -/

lemma win_neg (X : Seq) (L : ℕ) (i : ℕ) :
    window (fun n => X (n + -(L : ℤ))) i L = window X ((i : ℤ) - L) 0 := by
  rw [window_translate]; congr 1 <;> ring

lemma win_neg1 (X : Seq) (L : ℕ) :
    window (fun n => X (n + -(L : ℤ))) 1 L = window X (1 - L) 0 := by
  rw [window_translate]; congr 1 <;> ring

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma measure_shift_neg (p : unitInterval) (S : Set Seq) (hS : MeasurableSet S) (L : ℕ) :
    mu p {X | (fun n => X (n + -(L : ℤ))) ∈ S} = mu p S :=
  (RW.mp_translate p (-(L : ℤ))).measure_preimage hS.nullMeasurableSet

/-- The walk part of the negative-side blocks: from the `3π/2`-cone condition on `[−1, 0]`, the
endpoint, the sup bound and few `F`'s in all suffixes, the shifted window is in `SSU`. -/
lemma neg_block_incl {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    {θ δ η κ C : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C)
    (hN : NMr rhoN (ZnPath L X 1) < η)
    (hsup : ∀ t b, |crd b (ZnPath L X 1 (rhoN t))| < C + η)
    (hκb : ∀ b, κ < crd b (ZnPath L X 1 tNeg))
    (hbad : ∀ j : ℕ, 1 ≤ j → j ≤ L → (cF (window X (1 - (j : ℤ)) 0) : ℝ) < η * √(L : ℝ))
    (hbig : 2 * (η * √(L : ℝ)) + 1 ≤ θ * √(δ * L / 2))
    (hκ : θ * √(2 * L) ≤ √(L : ℝ) * (κ - η)) :
    (fun n => X (n + -(L : ℤ))) ∈ SSU θ δ (10 * C + 11) L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
  have hneg : ∀ (m : ℤ) (hm : |m| ≤ L), m ≤ 0 →
      (⟨(m : ℝ) / L, mem_Icc_div hL hm⟩ : Set.Icc (-1 : ℝ) 1) =
        rhoN ⟨(m : ℝ) / L, mem_Icc_div hL hm⟩ := by
    intro m hm hm0
    rw [rhoN_of_nonpos]
    simp only
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) hL0.le
  have hpt : ∀ (m : ℤ) (hm : |m| ≤ L), m ≤ 0 → ∀ b,
      |(dB X b m : ℝ)| ≤ (C + η) * √(L : ℝ) := by
    intro m hm hm0 b
    rw [dB_Zn hL hX hm b, hneg m hm hm0, abs_mul, abs_of_nonneg hsL]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsup _ b).le hsL
  have h0L : (0 : ℤ) = (1 - (L : ℤ)) + L - 1 := by ring
  refine ⟨⟨fun i hi1 hiL => ?_, fun b => ?_⟩, ?_⟩
  · rw [win_neg]
    by_cases hpos : 0 < cO (window X ((i : ℤ) - L) 0) .H + cO (window X ((i : ℤ) - L) 0) .C
    · exact Or.inl hpos
    · right
      push Not at hpos
      have hm : |((i : ℤ) - L - 1)| ≤ L := by rw [abs_le]; constructor <;> omega
      obtain ⟨b, hb⟩ := NMr_lt hN ⟨(((i : ℤ) - L - 1 : ℤ) : ℝ) / L, mem_Icc_div hL hm⟩
      rw [← hneg _ hm (by omega)] at hb
      refine ⟨b, ?_⟩
      have hw := cB_le_walk_add hX b ((i : ℤ) - L) (L - i + 1)
      rw [show (i : ℤ) - L + ((L - i + 1 : ℕ) : ℤ) - 1 = 0 by push_cast [Nat.cast_sub hiL]; ring,
        dB_zero] at hw
      have hO : cO (window X ((i : ℤ) - L) 0) b = 0 := by cases b <;> omega
      rw [hO] at hw
      have hF := hbad (L - i + 1) (by omega) (by omega)
      rw [show (1 : ℤ) - ((L - i + 1 : ℕ) : ℤ) = (i : ℤ) - L by
        push_cast [Nat.cast_sub hiL]; ring] at hF
      rw [show (i : ℤ) - L - 1 = ((i : ℤ) - L - 1 : ℤ) from rfl] at hw
      push_cast at hw
      rw [dB_Zn hL hX hm b] at hw
      have : -(√(L : ℝ) * crd b (ZnPath L X 1 ⟨(((i : ℤ) - L - 1 : ℤ) : ℝ) / L,
          mem_Icc_div hL hm⟩)) ≤ η * √(L : ℝ) := by nlinarith
      linarith
  · rw [win_neg1]
    have hOg := cO_add_cF_ge hX b (1 - L) L
    rw [show (1 - L : ℤ) - 1 = -L by ring, show (1 - L : ℤ) + L - 1 = 0 by ring,
      dB_zero, sub_zero] at hOg
    have hLL : |(-(L : ℤ))| ≤ L := by simp
    rw [dB_Zn hL hX hLL b, pt_neg hL hLL] at hOg
    have hF := hbad L hL le_rfl
    simp only [Nat.cast_one, show (1 : ℤ) - L = (1 : ℕ) - (L : ℤ) by simp] at hF ⊢
    have := hκb b
    have h1 : √(L : ℝ) * κ ≤ √(L : ℝ) * crd b (ZnPath L X 1 tNeg) :=
      mul_le_mul_of_nonneg_left this.le hsL
    push_cast at hOg hF ⊢
    nlinarith
  · rw [win_neg1]
    have hB : ∀ b, (cB (window X (1 - L) 0) b : ℝ) ≤ 2 * ((C + η) * √(L : ℝ)) := by
      intro b
      have h := cB_le_of_walk hX b (1 - L) L (2 * ((C + η) * √(L : ℝ))) (by positivity)
        (fun k hk => by
          rw [show (1 - L : ℤ) + L - 1 = 0 by ring, show (1 - L : ℤ) + k - 1 = k - L by ring]
          push_cast
          have h1 := hpt 0 (by simp) le_rfl b
          have h2 := hpt ((k : ℤ) - L) (int_pt_neg k L hk) (by omega) b
          push_cast at h1 h2
          have := (abs_le.1 h1).2; have := (abs_le.1 h2).1
          linarith)
      rwa [← h0L] at h
    have hO : ∀ b, (cO (window X (1 - L) 0) b : ℝ) ≤ 3 * ((C + η) * √(L : ℝ)) := by
      intro b
      have h1 := cO_le_cB_add hX b (1 - L) L
      rw [← h0L, show (1 - L : ℤ) - 1 = -L by ring, dB_zero, sub_zero] at h1
      have h2 := hpt (-(L : ℤ)) (by simp) (by omega) b
      have := (abs_le.1 h2).2
      have := hB b
      linarith
    have hF := hbad L hL le_rfl
    unfold lenR
    rw [orders_length_eq, burgers_length_eq]
    push_cast
    have := hB .H; have := hB .C; have := hO .H; have := hO .C
    have hη' : η * √(L : ℝ) ≤ √(L : ℝ) := by nlinarith
    have e : (10 * C + 11) * √(L : ℝ) = 10 * (C * √(L : ℝ)) + 11 * √(L : ℝ) := by ring
    have e2 : (C + η) * √(L : ℝ) = C * √(L : ℝ) + η * √(L : ℝ) := by ring
    rw [e]
    linarith

set_option maxHeartbeats 1600000 in
/-- **Block estimate for `(R'_n)^*(C)`**. -/
theorem blockSU (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 2 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu' p ≤ (mu p (SSU θ δ K L)).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 (Bs B) (hB_s hB) (hind_s hind) p hp0 hp (-1) (Or.inr rfl)
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [hne, ite_false] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu' p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, 10 * C + 11, by linarith, b, hb, min_le_left _ _,
    min (1 / 2) (256 * δa / θ ^ 2), lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = θ * √δ / 8 := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 3 * θ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  have hκ : 0 < κ := by rw [hκd]; positivity
  have hC0 : 0 ≤ C := by linarith
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NMUn C) tNeg η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tNeg hη hκ B hB p _
      ((Zlimit_neg B hB p).mono fun ω hneg hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    have hrep : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
        Zlimit B p 1 ω t = Zlimit (Bs B) p 1 ω ⟨-(t : ℝ), neg_mem⟩ := by
      intro t ht
      rw [← hneg _ (by simp only; linarith)]
      congr 1; apply Subtype.ext; simp only [neg_neg]
    have hone : Zlimit B p 1 ω tNeg = Zlimit (Bs B) p 1 ω tOne := by
      rw [hrep tNeg (by simp [tNeg])]; congr 1
    refine ⟨NMUn_le hC0 (NMr_le (by positivity) fun t => ?_) (fun t => ?_) (by positivity), ?_, ?_⟩
    · rw [hrep _ (rhoN_nonpos t)]
      have := hE ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩
        (by simp only; linarith [rhoN_nonpos t])
      rw [sqrt_delta' hθ hδ, ← hηd] at this
      exact this
    · rw [hrep _ (rhoN_nonpos t)]
      exact abs_le_of_sq_add hC0
        (hG.1 ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ (by simp only; linarith [rhoN_nonpos t]))
    · have := hG.2.1; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).1 at this; rw [hone]
      rw [hκd]; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).2 at this; rw [hone]
      rw [hκd]; linarith
  have hev := block_of_limit_bad p B hB hind (continuous_NMUn C) tNeg
    (fun L => {X | (fun n => X (n + -(L : ℤ))) ∈ SSU θ δ (10 * C + 11) L}) (BadS η)
    (fun L => (RW.mp_translate p (-(L : ℤ))).measurable (depOn_SSU θ δ _ L).measurableSet)
    (measurableSet_BadS η) (tendsto_badS Shi Shi2 B hB hind p hp0 hp hη) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    rw [measure_shift_neg p _ (depOn_SSU θ δ _ L).measurableSet] at hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · obtain ⟨L₁, hL₁⟩ := exists_nat_gt (16 / (θ ^ 2 * δ))
    filter_upwards [eventually_ge_atTop (max 1 L₁)] with L hLm
    have hL : 1 ≤ L := (le_max_left _ _).trans hLm
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    obtain ⟨hN, hsup⟩ := NMUn_lt hNU
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hηθ : η ≤ θ := by rw [hηd]; exact eta_le_theta hθ hδ (by linarith)
    have hbad' : ∀ j : ℕ, 1 ≤ j → j ≤ L → (cF (window X (1 - (j : ℤ)) 0) : ℝ) < η * √(L : ℝ) := by
      intro j hj1 hjL
      by_contra hc'
      push Not at hc'
      exact hbad (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hj1, hjL⟩)) hc')
    have hbig : 2 * (η * √(L : ℝ)) + 1 ≤ θ * √(δ * L / 2) := by
      have hLge : 16 / (θ ^ 2 * δ) < L := by
        have : (L₁ : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLm
        linarith
      set A := 2 * (η * √L)
      have hA2 : A ^ 2 = θ ^ 2 * δ * L / 16 := by
        rw [show A = θ / 4 * (√δ * √L) by simp only [A]; rw [hηd]; ring, mul_pow, mul_pow,
          Real.sq_sqrt hδ.le, Real.sq_sqrt hL0.le]; ring
      have hA1 : 1 ≤ A := by
        refine le_of_sq_le' zero_le_one (by positivity) ?_
        rw [hA2, one_pow]
        rw [div_lt_iff₀ (by positivity)] at hLge
        nlinarith
      have h2A : 2 * A ≤ θ * √(δ * L / 2) := by
        refine le_of_sq_le' (by positivity) (by positivity) ?_
        rw [sq_mul_sqrt _ _ (by positivity), mul_pow, hA2]
        nlinarith [mul_pos (mul_pos (pow_pos hθ 2) hδ) hL0]
      linarith
    have hκ' : θ * √(2 * L) ≤ √(L : ℝ) * (κ - η) := by
      have := sqrt_two_le hθ hL0.le 2 (by norm_num) (by norm_num)
      rw [hκd]
      nlinarith [Real.sqrt_nonneg (L : ℝ)]
    have hsup' : ∀ t b, |crd b (ZnPath L X 1 (rhoN t))| < C + η := hsup
    exact neg_block_incl hL hX hθ hη (by linarith) hC0 hN hsup' hκb hbad' hbig hκ'

end blocks

/-! ### The multi-scale estimate -/

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Multi-scale part of `(R'_n)^*(C)`: `P(QSU θ (2K) n) ≥ c n^{−μ'−ε}` for all `n ≥ 1`. -/
theorem X_asymp'_QS (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 2 ≤ K ∧ ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (QSU θ (2 * K) n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, b, hb, hb1, δ₀, hδ₀, hblk⟩ := blockSU Shi Shi2 B hB hind p hp0 hp
  have hK0 : 0 ≤ K := by linarith
  let Blk : ℝ → ℕ → Set Seq := fun δ L => {X | δ ≤ 1 / 4 ∧ X ∈ SSU θ δ K L}
  have key := assemble (p := p) (μ := coneMu' p) coneMu'_nonneg (QSU θ (2 * K)) Blk ?_ ?_ ?_
  · exact ⟨θ, hθ, hθ4, K, hK, key⟩
  · refine ⟨b, hb, hb1, min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun δ hδ hlt => ?_⟩
    filter_upwards [hblk δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))] with L hL
    refine hL.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
    exact ⟨(lt_of_lt_of_le hlt (min_le_right _ _)).le, hX⟩
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    by_cases hδ4 : δ ≤ 1 / 4
    · have hM4 : 4 * (M : ℝ) ≤ N := by
        have := Nat.floor_le (show 0 ≤ δ * N by positivity)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hBlk : Blk δ L = SSU θ δ K L := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, hδ4, true_and]
      rw [hBlk, ← measure_block_inter p (depOn_SSU θ δ K L) (depOn_QSU θ (2 * K) M)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        stepSU_incl hθ.le hK0 (show N = L + M by omega) hM hN2 hM4 X hX.1 hX.2)
    · have h0 : Blk δ L = ∅ := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hδ4
      rw [h0, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact ENNReal.toReal_nonneg
  · intro N₁
    exact base_bound p hp _ (baseS θ) (flex_not_mem_baseS θ) (baseS_length hθ.le hθ4)
      (fun N hN X hX => baseS_QSU hθ.le hθ4 hK hN hX) N₁

end main

end XA
end GMS
