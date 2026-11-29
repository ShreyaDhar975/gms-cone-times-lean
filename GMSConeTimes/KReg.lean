import GMSConeTimes.KRegWalk

/-!
# Lemma `prop-K-regularity`

**Lemma `prop-K-regularity`.** With `K_n` as in Lemma `prop-F-symmetry`, let `G_n(ε)` be the event
that `X(1, K_n)` contains at least `ε √K_n` hamburger orders and at least `ε √K_n` cheeseburger
orders. With `q₀` as in Lemma `prop-F-symmetry`, there are `ε₀ > 0` and `n₀` such that
`P(G_n(ε)) ≥ 2q₀` for `ε ∈ (0, ε₀]` and `n ≥ n₀`.

## Proof (as in the paper, in window language)

On `A_n(ε̃)` (Lemma `prop-F-symmetry`), `φ(K_n) ≤ −ε̃ K_n`. If moreover `X(1,K_n)` has fewer than
`ε√K_n` orders of type `b` and at most `K_n^ν` `F`'s, then the past word `X(1−⌊ε̃K_n⌋, 0)` has
fewer than `ε√K_n + K_n^ν + 1` burgers of type `b` (otherwise one of them would still be present at
time `K_n − 1`, forcing `φ(K_n) > −ε̃ K_n`; `incl_past`). The past is independent of `K_n`, and a
word of length `m` has `< c√m` burgers of a type with small probability
(`few_burgers_small`). The cases `K_n` small and "too many `F`'s" are handled by
`prop-infinite-F` and `prop-few-F`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace KR

open XA FS Sheffield.Proved.IS
open scoped Classical

/-- `G_n(ε)`. -/
def G (n : ℕ) (ε : ℝ) : Set Seq :=
  {X | Kin X 0 n ≠ 0 ∧ ∀ b, ε * √(Kin X 0 n : ℝ) ≤ cO (window X 1 (Kin X 0 n)) b}

/-- The past event: `X(1−⌊ε̃k⌋, 0)` has few burgers of some type. -/
def PB (ε ε' ν : ℝ) (k : ℕ) : Set Seq :=
  {X | ∃ b, (cB (window X (1 - ⌊ε' * k⌋₊) 0) b : ℝ) < ε * √(k : ℝ) + (k : ℝ) ^ ν + 1}

lemma coneMu'_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : coneMu' p < 1 / 2 := by
  unfold coneMu' coneAngle
  have h1 : 0 < √(1 - 2 * p) / p := div_pos (Real.sqrt_pos.2 (by linarith)) hp0
  have h2 : 0 < Real.arctan (√(1 - 2 * p) / p) := Real.arctan_pos.2 h1
  rw [div_lt_iff₀ (by linarith [Real.pi_pos])]
  nlinarith [Real.pi_pos]

/-- `k^ν + 1 ≤ a √k` for large `k`, when `ν < 1/2`. -/
lemma pow_add_one_le {ν a : ℝ} (hν : ν < 1 / 2) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ ν + 1 ≤ a * √(k : ℝ) := by
  have h1 := (tendsto_rpow_neg_atTop (y := 1 / 2 - ν) (by linarith)).comp
    tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have h3 := (h1.add h2).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < a by linarith))
  filter_upwards [h3, eventually_ge_atTop 1] with k hk hk1
  simp only [Function.comp] at hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hs : √(k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have e1 : (k : ℝ) ^ ν = (k : ℝ) ^ (-(1 / 2 - ν)) * √(k : ℝ) := by
    rw [hs, ← Real.rpow_add hk0]; congr 1; ring
  have e2 : (1 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * √(k : ℝ) := by
    rw [hs, ← Real.rpow_add hk0]; simp
  calc (k : ℝ) ^ ν + 1 = ((k : ℝ) ^ (-(1 / 2 - ν)) + (k : ℝ) ^ (-(1 / 2 : ℝ))) * √(k : ℝ) := by
        rw [add_mul, ← e1, ← e2]
    _ ≤ a * √(k : ℝ) := mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _)

lemma cF_le_of_Kin_lt {X : Seq} {n L : ℕ} (hne : Kin X 0 n ≠ 0) (hK : Kin X 0 n < L) :
    cF (window X 1 n) ≤ L := by
  rw [cF_eq_count]
  have hsub : (Finset.Icc (1 : ℤ) n).filter (AppF X 0) ⊆ Finset.Icc 1 (L - 1 : ℤ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have := (Kin_spec hne).2.2.2 j (by omega) (by omega) hj.2
    omega
  refine (Finset.card_le_card hsub).trans ?_
  simp

/-- The deterministic inclusion. -/
lemma incl_past {X : Seq} {n : ℕ} {ε ε' ν : ℝ} (hε' : 0 < ε') (hε'1 : ε' < 1)
    (hA : Aε X n ε' 0) (hG : X ∉ G n ε)
    (hF : (cF (window X 1 (Kin X 0 n)) : ℝ) < (Kin X 0 n : ℝ) ^ ν) :
    X ∈ PB ε ε' ν (Kin X 0 n).toNat := by
  obtain ⟨hA0, hineq⟩ := hA
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0_facts hA0
  set K := Kin X 0 n
  have hK : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg (by omega)
  have hKr : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hK
  simp only [G, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hG
  obtain ⟨b, hb⟩ := hG hA0.1
  change (cO (window X 1 K) b : ℝ) < ε * √(K : ℝ) at hb
  refine ⟨b, ?_⟩
  rw [hKr]
  set m' := ⌊ε' * (K : ℝ)⌋₊
  by_contra hcon
  push Not at hcon
  -- orders and `F`'s of `X(1, K−1)` versus those of `X(1, K)`
  have hsplit := Sheffield.Proved.segment_append X 1 (K - 1) K (by omega) (by omega)
  rw [show K - 1 + 1 = K by ring] at hsplit
  have hO : cO (window X 1 (K - 1)) b ≤ cO (window X 1 K) b := by
    have := cO_le_uv (segment X 1 (K - 1)) (segment X K K) b
    rwa [← hsplit] at this
  have hFF : cF (window X 1 (K - 1)) ≤ cF (window X 1 K) := by
    have := cF_le_uv (segment X 1 (K - 1)) (segment X K K)
    rwa [← hsplit] at this
  have hlt : cO (window X 1 (K - 1)) b + cF (window X 1 (K - 1)) <
      cB (window X (1 - m') 0) b := by
    have : ((cO (window X 1 (K - 1)) b + cF (window X 1 (K - 1)) : ℕ) : ℝ) <
        cB (window X (1 - m') 0) b := by
      push_cast
      have h1 : (cO (window X 1 (K - 1)) b : ℝ) ≤ cO (window X 1 K) b := by exact_mod_cast hO
      have h2 : (cF (window X 1 (K - 1)) : ℝ) ≤ cF (window X 1 K) := by exact_mod_cast hFF
      linarith
    exact_mod_cast this
  have hcomp := compC (segment X (1 - m') 0) (segment X 1 (K - 1)) (Or.inr ⟨b, hlt⟩)
  have hseg := Sheffield.Proved.segment_append X (1 - m') 0 (K - 1) (by omega) (by omega)
  rw [show (0 : ℤ) + 1 = 1 by ring] at hseg
  rw [← hseg] at hcomp
  obtain ⟨q, hq1, hq2, hq3⟩ := (window_burger_iff' X (by omega)).1 hcomp
  obtain ⟨-, -, hmax⟩ := phiF_spec a5
  have hqφ := hmax q (by omega) hq3
  -- `φ(K) ≤ −ε' K`
  have hφ : (phiF X K : ℝ) ≤ -(ε' * K) := by
    have hφ0 : (phiF X K : ℝ) ≤ 0 := by exact_mod_cast a4
    have : ε' * ((K : ℝ) - phiF X K) ≤ (0 : ℤ) - (phiF X K : ℝ) := hineq
    simp only [Int.cast_zero, zero_sub] at this
    linarith [mul_nonneg hε'.le (neg_nonneg.2 hφ0)]
  have hm' : (m' : ℝ) ≤ ε' * K := Nat.floor_le (by
    have : (0 : ℝ) ≤ K := by exact_mod_cast (show (0 : ℤ) ≤ K by omega)
    positivity)
  have : (1 : ℝ) - m' ≤ phiF X K := by exact_mod_cast (show 1 - (m' : ℤ) ≤ phiF X K by omega)
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-K-regularity`**, conditional on Shimura's results and the imported Brownian
facts. The `q₀` is that of Lemma `prop-F-symmetry`. -/
theorem K_regularity (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 / 3 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ n0 : ℕ, ∀ ε, 0 < ε → ε ≤ ε0 →
      ∀ n, n0 ≤ n → 2 * q0 ≤ (mu p (G n ε)).toReal := by
  obtain ⟨q0, hq0, hq03, εF, hεF, nF, hFS⟩ := F_symmetry Shi Shi2 Sup B hB hind p hp0 hp
  set ε' := min εF (1 / 2)
  have hε' : 0 < ε' := lt_min hεF (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set α := q0 / 3
  have hα : 0 < α := by positivity
  -- few burgers
  obtain ⟨cH, hcH, hH⟩ := few_burgers_small NotMin B hB hind p hp .H (η := α / 4) (by positivity)
  obtain ⟨cC, hcC, hC⟩ := few_burgers_small NotMin B hB hind p hp .C (η := α / 4) (by positivity)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hH.and hC)
  set c := min cH cC
  have hc : 0 < c := lt_min hcH hcC
  -- `ν`
  set ν := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hν1 : ν < 1 / 2 := by simp only [ν]; linarith
  have hν2 : coneMu' p < ν := by simp only [ν]; linarith
  obtain ⟨Cf, hCf⟩ := XA.few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hν2 1
  -- thresholds
  have hpow := pow_add_one_le hν1 (show 0 < c / 2 * √(ε' / 2) by positivity)
  obtain ⟨k2, hk2⟩ := eventually_atTop.1 hpow
  obtain ⟨k0, hk0⟩ := exists_nat_gt (max (Cf / α) (2 / ε' + 2 * M1 / ε' + 2))
  set k1 := max (max k0 k2) 1
  have hk1pos : 1 ≤ k1 := le_max_right _ _
  have hdecay := FS.tendsto_cF_le (XA.infinite_flex_of_shimura Shi Shi2 B hB hind p hp0 hp) k1
  have hdecay' : ∀ᶠ n : ℕ in atTop, (mu p {X | cF (window X 1 n) ≤ k1}).toReal ≤ α := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdecay
    rw [ENNReal.toReal_zero] at this
    exact (this.eventually (gt_mem_nhds hα)).mono fun n hn => hn.le
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 hdecay'
  refine ⟨q0, hq0, hq03, c * √ε' / 4, by positivity, max nF n2, fun ε hε hεε n hn => ?_⟩
  have hnF : nF ≤ n := (le_max_left _ _).trans hn
  have hn2' : n2 ≤ n := (le_max_right _ _).trans hn
  have hAε := hFS ε' hε' (min_le_left _ _) n hnF
  -- the bad events
  set E1 := {X : Seq | cF (window X 1 n) ≤ k1}
  set E2 := {X : Seq | ∃ i ≥ k1, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex}
  set E3 := ⋃ k ∈ Finset.Icc k1 n, ({X : Seq | Kin X 0 n = k} ∩ PB ε ε' ν k)
  have hincl : {X | Aε X n ε' 0} ⊆ G n ε ∪ (E1 ∪ E2 ∪ E3) := by
    intro X hX
    by_cases hXG : X ∈ G n ε
    · exact Or.inl hXG
    right
    have hne := hX.1.1
    obtain ⟨a1, a2, -⟩ := A0_facts hX.1
    by_cases hsmall : Kin X 0 n < k1
    · exact Or.inl (Or.inl (cF_le_of_Kin_lt hne hsmall))
    push Not at hsmall
    set K := Kin X 0 n
    have hK : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg (by omega)
    by_cases hFb : (K : ℝ) ^ ν ≤ cF (window X 1 K)
    · refine Or.inl (Or.inr ⟨K.toNat, by omega, ?_⟩)
      have hKr : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hK
      rw [hKr, hK]; exact hFb
    · push Not at hFb
      refine Or.inr (Set.mem_biUnion (x := K.toNat) ?_ ⟨by simp only [Set.mem_ofPred_eq]; exact hK.symm, incl_past hε' hε'1 hX hXG hFb⟩)
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  -- bounds
  have hE1 : (mu p E1).toReal ≤ α := hn2 n hn2'
  have hE2 : (mu p E2).toReal ≤ α := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCf k1 hk1pos)
    rw [ENNReal.toReal_ofReal'] at h1
    refine h1.trans (max_le ?_ hα.le)
    have hk1 : (k0 : ℝ) ≤ k1 := by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have hk0' : Cf / α < k0 := lt_of_le_of_lt (le_max_left _ _) hk0
    have hk1p : (0 : ℝ) < k1 := by exact_mod_cast hk1pos
    rw [show ((-(1 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
      div_le_iff₀ hk1p]
    rw [div_lt_iff₀ hα] at hk0'
    nlinarith
  -- the past event has small probability
  have hPB : ∀ k : ℕ, k1 ≤ k → (mu p (PB ε ε' ν k)).toReal ≤ α / 2 := by
    intro k hk
    set m' := ⌊ε' * k⌋₊
    have hkk0 : (k0 : ℝ) ≤ k := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have hkk2 : k2 ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have hk0' : 2 / ε' + 2 * M1 / ε' + 2 < k0 := lt_of_le_of_lt (le_max_right _ _) hk0
    have hεk : 2 + 2 * (M1 : ℝ) < ε' * k := by
      have h1 : 2 / ε' + 2 * M1 / ε' < k := by linarith
      rw [← add_div, div_lt_iff₀ hε'] at h1; linarith
    have hm'1 : ε' * k - 1 < m' := by have := Nat.lt_floor_add_one (ε' * k); linarith
    have hm'2 : (m' : ℝ) ≤ ε' * k := Nat.floor_le (by positivity)
    have hm'M : M1 ≤ m' := by
      have : (M1 : ℝ) < m' := by linarith
      exact_mod_cast this.le
    have h2m : ε' * k ≤ 2 * m' := by linarith
    have hk0r : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    -- `thr ≤ c √m'`
    have hthr : ε * √(k : ℝ) + (k : ℝ) ^ ν + 1 ≤ c * √(m' : ℝ) := by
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
      have h2 : (k : ℝ) ^ ν + 1 ≤ c / 2 * √(m' : ℝ) := by
        refine (hk2 k hkk2).trans ?_
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.sqrt_le_sqrt; linarith
      linarith
    -- shift to `X(1, m')`
    have hshift := measure_window_shift (p := p)
      (fun r => ∃ b, (cB r b : ℝ) < ε * √(k : ℝ) + (k : ℝ) ^ ν + 1) 1 m' (-(m' : ℤ))
    rw [show (1 : ℤ) + -(m' : ℤ) = 1 - m' by ring, show (m' : ℤ) + -(m' : ℤ) = 0 by ring]
      at hshift
    change (mu p {X | ∃ b, (cB (window X (1 - (m' : ℤ)) 0) b : ℝ) <
      ε * √(k : ℝ) + (k : ℝ) ^ ν + 1}).toReal ≤ α / 2
    rw [hshift]
    have hsub : {X : Seq | ∃ b, (cB (window X 1 m') b : ℝ) < ε * √(k : ℝ) + (k : ℝ) ^ ν + 1} ⊆
        {X | (cB (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)} ∪
          {X | (cB (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)} := by
      intro X ⟨b, hb⟩
      have hb' := lt_of_lt_of_le hb hthr
      rcases burger_cases b with rfl | rfl
      · left
        exact lt_of_lt_of_le hb' (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
      · right
        exact lt_of_lt_of_le hb' (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    obtain ⟨hHm, hCm⟩ := hM1 m' hm'M
    calc (mu p {X | ∃ b, (cB (window X 1 m') b : ℝ) < ε * √(k : ℝ) + (k : ℝ) ^ ν + 1}).toReal
        ≤ (mu p ({X | (cB (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)} ∪
            {X | (cB (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (mu p {X | (cB (window X 1 m') .H : ℝ) < cH * √(m' : ℝ)}).toReal +
          (mu p {X | (cB (window X 1 m') .C : ℝ) < cC * √(m' : ℝ)}).toReal :=
          measureReal_union_le _ _
      _ ≤ α / 4 + α / 4 := add_le_add hHm hCm
      _ = α / 2 := by ring
  have hE3 : (mu p E3).toReal ≤ α / 2 := by
    have hterm : ∀ k ∈ Finset.Icc k1 n, (mu p ({X : Seq | Kin X 0 n = k} ∩ PB ε ε' ν k)).toReal ≤
        (mu p {X : Seq | Kin X 0 n = k}).toReal * (α / 2) := by
      intro k hk
      have hdisj : Disjoint (Finset.Icc ((0 : ℤ) + 1) (0 + n)) (Finset.Icc (1 - ⌊ε' * k⌋₊ : ℤ) 0) := by
        rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
      have hdep : DepOn (Finset.Icc (1 - ⌊ε' * k⌋₊ : ℤ) 0) (PB ε ε' ν k) :=
        depOn_window (fun r => ∃ b, (cB r b : ℝ) < ε * √(k : ℝ) + (k : ℝ) ^ ν + 1)
      rw [indep_inter p hdisj (depOn_Kin 0 n (fun j => j = (k : ℤ))) hdep, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (hPB k (Finset.mem_Icc.1 hk).1) ENNReal.toReal_nonneg
    have hsum : ∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | Kin X 0 n = k}).toReal ≤ 1 := by
      have := measureReal_biUnion_finset (μ := mu p) (s := Finset.Icc k1 n)
        (f := fun k => {X : Seq | Kin X 0 n = k})
        (fun k _ k' _ hkk => by
          simp only [Function.onFun]
          rw [Set.disjoint_left]; intro X h1 h2
          simp only [Set.mem_ofPred_eq] at h1 h2
          exact hkk (by exact_mod_cast h1.symm.trans h2))
        (fun k _ => (depOn_Kin 0 n (fun j => j = (k : ℤ))).measurableSet)
      simp only [measureReal_def] at this
      rw [← this]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    calc (mu p E3).toReal
        ≤ ∑ k ∈ Finset.Icc k1 n, (mu p ({X : Seq | Kin X 0 n = k} ∩ PB ε ε' ν k)).toReal := by
          have := measureReal_biUnion_finset_le (μ := mu p) (Finset.Icc k1 n)
            (fun k => {X : Seq | Kin X 0 n = k} ∩ PB ε ε' ν k)
          simpa only [measureReal_def] using this
      _ ≤ ∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | Kin X 0 n = k}).toReal * (α / 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc k1 n, (mu p {X : Seq | Kin X 0 n = k}).toReal) * (α / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (α / 2) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = α / 2 := one_mul _
  -- conclusion
  have hU := ENNReal.toReal_mono (measure_ne_top (mu p) _) (measure_mono (μ := mu p) hincl)
  have h1 : (mu p (G n ε ∪ (E1 ∪ E2 ∪ E3))).toReal ≤
      (mu p (G n ε)).toReal + ((mu p E1).toReal + (mu p E2).toReal + (mu p E3).toReal) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measureReal_union_le _ _
  have hα3 : α = q0 / 3 := rfl
  linarith

end KR
end GMS
