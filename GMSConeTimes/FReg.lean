import GMSConeTimes.PosStack

/-!
# Lemma `prop-F-induct` and Proposition `prop-F-regularity`

With `a_n(ε) = P(E_n(ε) | J > n)`:

* `F_induct` (**Lemma `prop-F-induct`**): for `q, q₀ ∈ (0,1)` and `λ ∈ (0, 1/2)` there is `ε₀ > 0`
  such that for `ε ∈ (0, ε₀]` there is `m_*` with: if `m ≥ m_*`, `λ ≤ m/n ≤ 1 − λ` and
  `a_m(ε) ≥ q₀`, then `a_n(ε) ≥ 1 − q`.
* `F_regularity` (**Proposition `prop-F-regularity`**, `lim_{ε→0} liminf_n a_n(ε) = 1`): for every
  `q > 0` there is `ε₀ > 0` with `a_n(ε) ≥ 1 − q` for all `ε ∈ (0, ε₀]` and all large `n`.

**Simplified proof of `F_induct`** (no intermediate time `m̃`, and Lemma
`prop-empty-burger-ratio` is not needed as a separate statement; its two ingredients are
`PS.top_bound` and `PS.bottom_bound`). Split `{J > n}` according to the past `X(−m,−1)`:
(1) at least `ζ√m` orders of each type and `F_m`: there `E_n(ε)` has conditional probability
`≥ 1 − q/2` (`PS.pos_stack`, `ε ≤ δ₀`); (2) fewer than `ζ√m` orders of some type and `F_m`:
probability `≤ β P(J > m)` (`PS.bottom_bound`); (3) `F_m^c`: superpolynomially small
(`prop-few-F`). And `q₀ P(J > m) ≤ P(E_m(ε)) ≤ P(J > n)/ρ + P(F_m^c)` (`PS.top_bound`).
With `β = q q₀ ρ / 8`, and `P(J > n) ≥ c n^{−μ−1}` (`prop-X-asymp`), this gives
`a_n(ε) ≥ (1 − q/2)(1 − q/4) ≥ 1 − q`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

/-! ### Summing over realizations of the past -/

/-- `X(−m,−1) = r`. -/
def Rr (m : ℕ) (r : Reduced) : Set Seq := {X | window X (-(m : ℤ)) (-1) = r}

/-- `X(−m,−1) ∈ S`. -/
def RS (m : ℕ) (S : Set Reduced) : Set Seq := {X | window X (-(m : ℤ)) (-1) ∈ S}

lemma depOn_Rr (m : ℕ) (r : Reduced) : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (Rr m r) :=
  depOn_window (a := -(m : ℤ)) (b := -1) (fun w => w = r)

lemma measurableSet_Rr (m : ℕ) (r : Reduced) : MeasurableSet (Rr m r) :=
  (depOn_Rr m r).measurableSet

lemma measurableSet_RS (m : ℕ) (S : Set Reduced) : MeasurableSet (RS m S) :=
  (depOn_window (a := -(m : ℤ)) (b := -1) (fun w => w ∈ S)).measurableSet

lemma measure_inter_RS (m : ℕ) (S : Set Reduced) {A : Set Seq} (hA : MeasurableSet A) :
    mu p (A ∩ RS m S) = ∑' r : S, mu p (A ∩ Rr m r) := by
  have e : A ∩ RS m S = ⋃ r : S, A ∩ Rr m r := by
    ext X
    simp only [Set.mem_inter_iff, RS, Rr, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hX, hS⟩; exact ⟨⟨_, hS⟩, hX, rfl⟩
    · rintro ⟨r, hX, hr⟩; exact ⟨hX, hr ▸ r.2⟩
  rw [e]
  refine measure_iUnion (fun r r' hne => Set.disjoint_left.2 fun X h1 h2 => hne ?_)
    (fun r => hA.inter (measurableSet_Rr m r))
  exact Subtype.ext (h1.2.symm.trans h2.2)

lemma sum_compare (m : ℕ) (S : Set Reduced) {A B : Set Seq} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h : ∀ r ∈ S, c1 * (mu p (B ∩ Rr m r)).toReal ≤ c2 * (mu p (A ∩ Rr m r)).toReal) :
    c1 * (mu p (B ∩ RS m S)).toReal ≤ c2 * (mu p (A ∩ RS m S)).toReal := by
  have hE : ENNReal.ofReal c1 * mu p (B ∩ RS m S) ≤ ENNReal.ofReal c2 * mu p (A ∩ RS m S) := by
    rw [measure_inter_RS m S hA, measure_inter_RS m S hB, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    have h1 := ENNReal.ofReal_le_ofReal (h r r.2)
    rwa [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc2, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hE
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc1,
    ENNReal.toReal_ofReal hc2] at this

/-! ### Polynomial bounds -/

lemma poly_small (C c : ℝ) (hc : 0 < c) {μ : ℝ} (hμ : 0 ≤ μ) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : μ + 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-(k : ℝ)) ≤ η * (c * ((m : ℝ) / lam) ^ (-μ - 1)) := by
  set K := η * c * lam ^ (μ + 1)
  have hK : 0 < K := by positivity
  have ht := ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp tendsto_natCast_atTop_atTop).const_mul
    (|C|)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hK), eventually_ge_atTop 1] with m hm hm1
  simp only [Function.comp] at hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have e1 : ((m : ℝ) / lam) ^ (-μ - 1) = (m : ℝ) ^ (-μ - 1) * lam ^ (μ + 1) := by
    rw [Real.div_rpow hm0.le hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le]
    congr 2; ring
  have e2 : (m : ℝ) ^ (-μ - 2) = (m : ℝ) ^ (-μ - 1) * (m : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have h1 : (m : ℝ) ^ (-(k : ℝ)) ≤ (m : ℝ) ^ (-μ - 2) :=
    Real.rpow_le_rpow_of_exponent_le hm1' (by linarith)
  have hpos : 0 ≤ (m : ℝ) ^ (-μ - 1) := by positivity
  calc C * (m : ℝ) ^ (-(k : ℝ)) ≤ |C| * (m : ℝ) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (m : ℝ) ^ (-μ - 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = (|C| * (m : ℝ) ^ (-1 : ℝ)) * (m : ℝ) ^ (-μ - 1) := by rw [e2]; ring
    _ ≤ K * (m : ℝ) ^ (-μ - 1) := mul_le_mul_of_nonneg_right hm.le hpos
    _ = η * (c * ((m : ℝ) / lam) ^ (-μ - 1)) := by rw [e1]; ring

lemma measure_Fbad_le {ν : ℝ} (m : ℕ) :
    mu p {X | (m : ℝ) ^ ν < (cF (window X (-(m : ℤ)) (-1)) : ℝ)} ≤
      mu p {X | ∃ i ≥ m, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} := by
  have e := measure_window_shift (p := p) (fun r => (m : ℝ) ^ ν < (cF r : ℝ)) 1 m (-(m : ℤ) - 1)
  rw [show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring,
    show (m : ℤ) + (-(m : ℤ) - 1) = -1 by ring] at e
  rw [e]
  exact measure_mono fun X hX => ⟨m, le_rfl, hX.le⟩

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-F-induct`** (conditional on the imported results). -/
theorem F_induct (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont) (Sup : Imported.BMSupport)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {q0 q : ℝ} (hq00 : 0 < q0) (hq01 : q0 ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∃ m0 : ℕ, ∀ m n : ℕ, m0 ≤ m →
      lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      q0 * (mu p (Jn m)).toReal ≤ (mu p (En m ε)).toReal →
      (1 - q) * (mu p (Jn n)).toReal ≤ (mu p (En n ε)).toReal := by
  -- `ν ∈ (μ', 1/2)`
  set ν := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hν0 : 0 ≤ ν := by have := coneMu'_nonneg (p := (p : ℝ)); simp only [ν]; linarith
  have hν : ν < 1 / 2 := by simp only [ν]; linarith
  have hνμ : coneMu' p < ν := by simp only [ν]; linarith
  obtain ⟨δ0, hδ0, hpos⟩ := pos_stack B hB hind p hp MU MC Sup (q := q / 2) (by positivity)
    (by linarith) hlam0 hlam hν0 hν
  refine ⟨δ0, hδ0, fun ε hε hεδ => ?_⟩
  obtain ⟨ρ, hρ, hρ1, n1, htop⟩ := top_bound B hB hind p hp MU MC Sup hlam0 hlam hε
  set β := q * q0 * ρ / 8
  have hβ : 0 < β := by positivity
  obtain ⟨ζ, hζ, n2, hbot⟩ := bottom_bound B hB hind p hp MC hβ hlam0 hlam hν0 hν
  obtain ⟨n3, hps⟩ := hpos ε hε hεδ ζ hζ
  -- polynomial bounds
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  set k := ⌈μ⌉₊ + 2
  have hk : μ + 2 ≤ k := by
    have := Nat.le_ceil μ; simp only [k]; push_cast; linarith
  obtain ⟨Cf, hCf⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hνμ k
  obtain ⟨c, hc, hX⟩ := X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp 1 one_pos
  obtain ⟨n4, hn4⟩ := eventually_atTop.1 (poly_small (|Cf|) c hc hμ hlam0 hk (η := q / 16)
    (by positivity))
  refine ⟨max (max n1 n2) (max n3 (max n4 1)), fun m n hm hm1 hm2 ha => ?_⟩
  have hmn1 : n1 ≤ m := le_of_max_le_left (le_of_max_le_left hm)
  have hmn2 : n2 ≤ m := le_of_max_le_right (le_of_max_le_left hm)
  have hmn3 : n3 ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  have hmn4 : n4 ≤ m := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hm))
  have hm1' : 1 ≤ m := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hm))
  obtain ⟨hmn, -, -⟩ := range_facts hlam0 hm1 hm2
  have hn1 : 1 ≤ n := hm1'.trans hmn
  -- the three sets of pasts
  set S1 : Set Reduced := {r | r.burgers = [] ∧ (∀ b, ζ * √(m : ℝ) ≤ cO r b) ∧
    (cF r : ℝ) ≤ (m : ℝ) ^ ν}
  set S2 : Set Reduced := {r | r.burgers = [] ∧ (∃ b, (cO r b : ℝ) < ζ * √(m : ℝ)) ∧
    (cF r : ℝ) ≤ (m : ℝ) ^ ν}
  set S3 : Set Reduced := {r | r.burgers = [] ∧ (∀ b, ε * √(m : ℝ) ≤ cO r b) ∧
    (cF r : ℝ) ≤ (m : ℝ) ^ ν}
  set Fb : Set Seq := {X | (m : ℝ) ^ ν < (cF (window X (-(m : ℤ)) (-1)) : ℝ)}
  have hFbm : MeasurableSet Fb :=
    (depOn_window (a := -(m : ℤ)) (b := -1) (fun r => (m : ℝ) ^ ν < (cF r : ℝ))).measurableSet
  have hRr : ∀ r, ∀ X ∈ Rr m r, window X (-(m : ℤ)) (-1) = r := fun r X hX => hX
  -- (1) good pasts
  have h1 : (1 - q / 2) * (mu p (Jn n ∩ RS m S1)).toReal ≤
      1 * (mu p (En n ε ∩ RS m S1)).toReal :=
    sum_compare m S1 (measurableSet_En n ε) (measurableSet_Jn n) (by linarith) zero_le_one
      fun r ⟨hr0, hrO, hrF⟩ => by
        rw [one_mul, Set.inter_comm, Set.inter_comm (En n ε)]
        rw [Set.inter_comm (Rr m r), Set.inter_comm (Rr m r)]
        exact hps n (hmn3.trans hmn) m hm1 hm2 (Rr m r) (depOn_Rr m r) r (hRr r) hr0 hrO hrF
  -- (2) bad pasts
  have h2 : 1 * (mu p (Jn n ∩ RS m S2)).toReal ≤ β * (mu p (Set.univ ∩ RS m S2)).toReal :=
    sum_compare m S2 MeasurableSet.univ (measurableSet_Jn n) zero_le_one hβ.le
      fun r ⟨_, hrO, hrF⟩ => by
        rw [one_mul, Set.univ_inter]
        exact hbot n (hmn2.trans hmn) m hm1 hm2 (Rr m r) (depOn_Rr m r) r (hRr r) hrF hrO
  -- (3) the past of `E_m(ε)`
  have h3 : ρ * (mu p (Set.univ ∩ RS m S3)).toReal ≤ 1 * (mu p (Jn n ∩ RS m S3)).toReal :=
    sum_compare m S3 (measurableSet_Jn n) MeasurableSet.univ hρ.le zero_le_one
      fun r ⟨hr0, hrO, _⟩ => by
        rw [one_mul, Set.univ_inter]
        exact htop n (hmn1.trans hmn) m hm1 hm2 (Rr m r) (depOn_Rr m r) r (hRr r) hr0 hrO
  -- inclusions
  have hcov : Jn n ⊆ (Jn n ∩ RS m S1) ∪ (Jn n ∩ RS m S2) ∪ Fb := by
    intro X hX
    have hm0 := Jn_sub_Jm hmn hX
    simp only [Jn, Set.mem_ofPred_eq] at hm0
    by_cases hF : (cF (window X (-(m : ℤ)) (-1)) : ℝ) ≤ (m : ℝ) ^ ν
    · by_cases hall : ∀ b, ζ * √(m : ℝ) ≤ cO (window X (-(m : ℤ)) (-1)) b
      · exact Or.inl (Or.inl ⟨hX, hm0, hall, hF⟩)
      · push Not at hall
        exact Or.inl (Or.inr ⟨hX, hm0, hall, hF⟩)
    · exact Or.inr (lt_of_not_ge hF)
  have hS2J : Set.univ ∩ RS m S2 ⊆ Jn m := fun X ⟨_, hX⟩ => hX.1
  have hEm : En m ε ⊆ (Set.univ ∩ RS m S3) ∪ Fb := by
    intro X hX
    by_cases hF : (cF (window X (-(m : ℤ)) (-1)) : ℝ) ≤ (m : ℝ) ^ ν
    · exact Or.inl ⟨trivial, hX.1, hX.2, hF⟩
    · exact Or.inr (lt_of_not_ge hF)
  -- real-valued quantities
  set J := (mu p (Jn n)).toReal
  set Jm := (mu p (Jn m)).toReal
  set E := (mu p (En n ε)).toReal
  set Em := (mu p (En m ε)).toReal
  set a1 := (mu p (Jn n ∩ RS m S1)).toReal
  set a2 := (mu p (Jn n ∩ RS m S2)).toReal
  set s2 := (mu p (Set.univ ∩ RS m S2)).toReal
  set s3 := (mu p (Set.univ ∩ RS m S3)).toReal
  set φ := (mu p Fb).toReal
  have hcovR : J ≤ a1 + a2 + φ := by
    simp only [J, a1, a2, φ, ← measureReal_def]
    refine (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    exact measureReal_union_le _ _
  have hs2 : s2 ≤ Jm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hS2J)
  have hEmR : Em ≤ s3 + φ := by
    simp only [Em, s3, φ, ← measureReal_def]
    exact (measureReal_mono hEm).trans (measureReal_union_le _ _)
  have hs3 : (mu p (Jn n ∩ RS m S3)).toReal ≤ J :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hE1 : (mu p (En n ε ∩ RS m S1)).toReal ≤ E :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  -- `φ ≤ (q/16) J`
  have hφ : φ ≤ q / 16 * J := by
    have hF1 : φ ≤ |Cf| * (m : ℝ) ^ (-(k : ℝ)) := by
      have h1 := (measure_Fbad_le (p := p) (ν := ν) m).trans (hCf m hm1')
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal'] at h2
      have hx : 0 ≤ (m : ℝ) ^ (-(k : ℝ)) := by positivity
      refine h2.trans (max_le ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_abs_self Cf) hx
    have hJ : c * ((m : ℝ) / lam) ^ (-μ - 1) ≤ J := by
      have h1 := hX n hn1
      have hnm : (n : ℝ) ≤ (m : ℝ) / lam := by rw [le_div_iff₀ hlam0]; linarith
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h2 : ((m : ℝ) / lam) ^ (-μ - 1) ≤ (n : ℝ) ^ (-μ - 1) :=
        Real.rpow_le_rpow_of_nonpos hn0 hnm (by linarith)
      calc c * ((m : ℝ) / lam) ^ (-μ - 1) ≤ c * (n : ℝ) ^ (-μ - 1) :=
            mul_le_mul_of_nonneg_left h2 hc.le
        _ = c * (n : ℝ) ^ (-coneMu p - 1) := rfl
        _ ≤ J := h1
    have := hn4 m hmn4
    have hq16 : 0 ≤ q / 16 := by positivity
    calc φ ≤ |Cf| * (m : ℝ) ^ (-(k : ℝ)) := hF1
      _ ≤ q / 16 * (c * ((m : ℝ) / lam) ^ (-μ - 1)) := this
      _ ≤ q / 16 * J := mul_le_mul_of_nonneg_left hJ hq16
  -- algebra
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hφ0 : 0 ≤ φ := ENNReal.toReal_nonneg
  have hJm0 : 0 ≤ Jm := ENNReal.toReal_nonneg
  -- `ρ q₀ Jm ≤ J + ρ φ`
  have k1 : ρ * (q0 * Jm) ≤ J + ρ * φ := by
    have h0 : q0 * Jm ≤ s3 + φ := ha.trans hEmR
    have h3' : ρ * s3 ≤ J := by
      have := h3; rw [one_mul] at this; exact this.trans hs3
    have := mul_le_mul_of_nonneg_left h0 hρ.le
    have e : ρ * (s3 + φ) = ρ * s3 + ρ * φ := by ring
    linarith
  -- `a₂ ≤ (q/8) J + φ/8`
  have k2 : a2 ≤ q / 8 * J + φ / 8 := by
    have h2' : a2 ≤ β * Jm := by
      have := h2; rw [one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hs2 hβ.le)
    have e : β * Jm = q / 8 * (ρ * (q0 * Jm)) := by simp only [β]; ring
    have : q / 8 * (ρ * (q0 * Jm)) ≤ q / 8 * (J + ρ * φ) :=
      mul_le_mul_of_nonneg_left k1 (by positivity)
    have hqr : q / 8 * (ρ * φ) ≤ φ / 8 := by
      have h0 : q * ρ ≤ 1 := by
        calc q * ρ ≤ 1 * 1 := mul_le_mul hq1.le hρ1 hρ.le zero_le_one
          _ = 1 := by ring
      have := mul_le_mul_of_nonneg_right h0 hφ0
      have e2 : q / 8 * (ρ * φ) = q * ρ * φ / 8 := by ring
      linarith
    have e3 : q / 8 * (J + ρ * φ) = q / 8 * J + q / 8 * (ρ * φ) := by ring
    linarith
  have hqJ : 0 ≤ q * J := by positivity
  have k3 : (1 - q / 4) * J ≤ a1 := by
    have e4 : (1 - q / 4) * J = J - q * J / 4 := by ring
    have e5 : q / 8 * J = q * J / 8 := by ring
    have e6 : q / 16 * J = q * J / 16 := by ring
    linarith
  have k4 : (1 - q / 2) * ((1 - q / 4) * J) ≤ E := by
    have h1' : (1 - q / 2) * a1 ≤ E := by
      have := h1; rw [one_mul] at this; exact this.trans hE1
    exact (mul_le_mul_of_nonneg_left k3 (by linarith)).trans h1'
  have e7 : (1 - q / 2) * ((1 - q / 4) * J) = (1 - q) * J + (q / 4 * J + q ^ 2 / 8 * J) := by ring
  have : 0 ≤ q / 4 * J + q ^ 2 / 8 * J := by positivity
  linarith

/-- **Proposition `prop-F-regularity`** (conditional on the imported results):
`lim_{ε → 0} liminf_{n → ∞} a_n(ε) = 1`, in the form: for every `q > 0` there is `ε₀ > 0` such
that `P(E_n(ε)) ≥ (1 − q) P(J > n)` for all `ε ∈ (0, ε₀]` and all large `n`. -/
theorem F_regularity (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {q : ℝ} (hq : 0 < q) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop,
      (1 - q) * (mu p {X | (window X (-(n : ℤ)) (-1)).burgers = []}).toReal ≤
        (mu p {X | Ef n ε (window X (-(n : ℤ)) (-1))}).toReal := by
  obtain ⟨q0, hq0, hq01, εs, hεs, hsub⟩ :=
    F_regularity_subsequence Shi Shi2 Sup NotMin B hB hind p hp0 hp
  set q' := min q ((1 - q0) / 2)
  have hq' : 0 < q' := lt_min hq (by linarith)
  have hq'1 : q' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq'q0 : q0 ≤ 1 - q' := by have := min_le_right q ((1 - q0) / 2); linarith
  obtain ⟨ε1, hε1, hind'⟩ := F_induct Shi Shi2 MU MC Sup B hB hind p hp0 hp hq0 hq01.le hq'
    hq'1 (lam := 1 / 4) (by norm_num) (by norm_num)
  set ε0 := min εs ε1
  have hε0 : 0 < ε0 := lt_min hεs hε1
  refine ⟨ε0, hε0, fun ε hε hεε => ?_⟩
  obtain ⟨m0, hm0⟩ := hind' ε0 hε0 (min_le_right _ _)
  obtain ⟨m, hm, ha⟩ := hsub ε0 hε0 (min_le_left _ _) (max m0 1)
  have hmm0 : m0 ≤ m := le_of_max_le_left hm
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have ha' : q0 * (mu p (Jn m)).toReal ≤ (mu p (En m ε0)).toReal := ha
  -- induction
  have key : ∀ n : ℕ, 4 * m ≤ 3 * n →
      (1 - q') * (mu p (Jn n)).toReal ≤ (mu p (En n ε0)).toReal := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hsmall : n ≤ 4 * m
      · refine hm0 m n hmm0 ?_ ?_ ha'
        · have : (n : ℝ) ≤ 4 * m := by exact_mod_cast hsmall
          linarith
        · have : (4 * m : ℝ) ≤ 3 * n := by exact_mod_cast hn
          linarith
      · push Not at hsmall
        set m' := n / 2
        have hm'1 : 2 * m ≤ m' := by omega
        have hm'n : m' < n := by omega
        have hih := ih m' hm'n (by omega)
        refine hm0 m' n (hmm0.trans (by omega)) ?_ ?_ ?_
        · have : n ≤ 4 * m' := by omega
          have : (n : ℝ) ≤ 4 * m' := by exact_mod_cast this
          linarith
        · have : 4 * m' ≤ 3 * n := by omega
          have : (4 * m' : ℝ) ≤ 3 * n := by exact_mod_cast this
          linarith
        · have h0 : 0 ≤ (mu p (Jn m')).toReal := ENNReal.toReal_nonneg
          exact (mul_le_mul_of_nonneg_right hq'q0 h0).trans hih
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  have h1 := key n (by omega)
  have h2 : (mu p (En n ε0)).toReal ≤ (mu p (En n ε)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (En_anti n hεε))
  have h3 : (1 - q) * (mu p (Jn n)).toReal ≤ (1 - q') * (mu p (Jn n)).toReal :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left q ((1 - q0) / 2)]) ENNReal.toReal_nonneg
  exact h3.trans (h1.trans h2)

end PS
end GMS
