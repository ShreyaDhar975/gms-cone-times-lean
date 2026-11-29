import GMSConeTimes.InitialReg

/-!
# §5.3: Lemma `prop-reverse-cond-regularity`

**Lemma `prop-reverse-cond-regularity`.** For `λ ∈ (0,1/2)` and `q ∈ (0,1)` there are `ε > 0` and
`n_*` such that `P(E_m(ε) | J > n) ≥ 1 − q` for `n ≥ n_*` and `λ ≤ m/n ≤ 1 − λ`.

Proof (Bayes, as in the paper, with the two bounds of Lemma `prop-empty-burger-ratio`, i.e.
`PS.top_bound` and `PS.bottom_bound`): pasts with fewer than `ε√m` orders of some type and few
`F`'s contribute `≤ β P(J > m)`; pasts with many `F`'s are superpolynomially rare; and
`P(J > n) ≥ ρ P(E_m(ε₀)) ≥ (ρ/2) P(J > m)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-reverse-cond-regularity`** (conditional on the imported results). -/
theorem reverse_cond_reg (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {lam q : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      (1 - q) * (mu p (Jn n)).toReal ≤ (mu p (En m ε ∩ Jn n)).toReal := by
  set ν := (coneMu' p + 1 / 2) / 2
  have hμ' := coneMu'_lt_half hp0 hp
  have hν0 : 0 ≤ ν := by have := coneMu'_nonneg (p := (p : ℝ)); simp only [ν]; linarith
  have hν : ν < 1 / 2 := by simp only [ν]; linarith
  have hνμ : coneMu' p < ν := by simp only [ν]; linarith
  obtain ⟨ε0, hε0, hreg⟩ := F_regularity Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
    (q := 1 / 2) (by norm_num)
  obtain ⟨m1, hreg1⟩ := eventually_atTop.1 (hreg ε0 hε0 le_rfl)
  obtain ⟨ρ, hρ, hρ1, n1, htop⟩ := top_bound B hB hind p hp MU MC Sup hlam0 hlam hε0
  set β := q * ρ / 8
  have hβ : 0 < β := by positivity
  obtain ⟨ζ, hζ, n2, hbot⟩ := bottom_bound B hB hind p hp MC hβ hlam0 hlam hν0 hν
  refine ⟨ζ, hζ, ?_⟩
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  set k := ⌈μ⌉₊ + 2
  have hk : μ + 2 ≤ k := by
    have := Nat.le_ceil μ; simp only [k]; push_cast; linarith
  obtain ⟨Cf, hCf⟩ := few_F_of_shimura Shi Shi2 B hB hind p hp0 hp ν hνμ k
  obtain ⟨c, hc, hX⟩ := X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp 1 one_pos
  obtain ⟨n4, hn4⟩ := eventually_atTop.1 (poly_small (|Cf|) c hc hμ hlam0 hk (η := q / 4)
    (by positivity))
  -- `m ≥ λ n` is large once `n` is
  have hlarge : ∀ᶠ n : ℕ in atTop, (max (max m1 n4) 1 : ℝ) ≤ lam * n := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlam0
    exact this.eventually_ge_atTop _
  obtain ⟨n5, hn5⟩ := eventually_atTop.1 hlarge
  refine ⟨max (max n1 n2) n5, fun n hn m hm1' hm2' => ?_⟩
  have hnn1 : n1 ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hnn2 : n2 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hnn5 : n5 ≤ n := le_of_max_le_right hn
  have hml : (max (max m1 n4) 1 : ℝ) ≤ m := (hn5 n hnn5).trans hm1'
  have hmm1 : m1 ≤ m := by
    have : (m1 : ℝ) ≤ m := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hml
    exact_mod_cast this
  have hmn4 : n4 ≤ m := by
    have : (n4 : ℝ) ≤ m := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hml
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := (le_max_right _ _).trans hml
    exact_mod_cast this
  obtain ⟨hmn, -, -⟩ := range_facts hlam0 hm1' hm2'
  have hn1 : 1 ≤ n := hm1.trans hmn
  set S2 : Set Reduced := {r | r.burgers = [] ∧ (∃ b, (cO r b : ℝ) < ζ * √(m : ℝ)) ∧
    (cF r : ℝ) ≤ (m : ℝ) ^ ν}
  set S3 : Set Reduced := {r | Ef m ε0 r}
  set Fb : Set Seq := {X | (m : ℝ) ^ ν < (cF (window X (-(m : ℤ)) (-1)) : ℝ)}
  have hRr : ∀ r, ∀ X ∈ Rr m r, window X (-(m : ℤ)) (-1) = r := fun r X hX => hX
  have h2 : 1 * (mu p (Jn n ∩ RS m S2)).toReal ≤ β * (mu p (Set.univ ∩ RS m S2)).toReal :=
    sum_compare m S2 MeasurableSet.univ (measurableSet_Jn n) zero_le_one hβ.le
      fun r ⟨_, hrO, hrF⟩ => by
        rw [one_mul, Set.univ_inter]
        exact hbot n hnn2 m hm1' hm2' (Rr m r) (depOn_Rr m r) r (hRr r) hrF hrO
  have h3 : ρ * (mu p (Set.univ ∩ RS m S3)).toReal ≤ 1 * (mu p (Jn n ∩ RS m S3)).toReal :=
    sum_compare m S3 (measurableSet_Jn n) MeasurableSet.univ hρ.le zero_le_one
      fun r ⟨hr0, hrO⟩ => by
        rw [one_mul, Set.univ_inter]
        exact htop n hnn1 m hm1' hm2' (Rr m r) (depOn_Rr m r) r (hRr r) hr0 hrO
  have hcov : Jn n \ En m ζ ⊆ (Jn n ∩ RS m S2) ∪ Fb := by
    rintro X ⟨hX, hE⟩
    have hm0 := Jn_sub_Jm hmn hX
    simp only [Jn, Set.mem_ofPred_eq] at hm0
    by_cases hF : (cF (window X (-(m : ℤ)) (-1)) : ℝ) ≤ (m : ℝ) ^ ν
    · left
      refine ⟨hX, hm0, ?_, hF⟩
      by_contra hall
      push Not at hall
      exact hE ⟨hm0, hall⟩
    · exact Or.inr (lt_of_not_ge hF)
  have hS2J : Set.univ ∩ RS m S2 ⊆ Jn m := fun X ⟨_, hX⟩ => hX.1
  have hS3 : Set.univ ∩ RS m S3 = En m ε0 := by ext X; simp [RS, S3, En]
  set J := (mu p (Jn n)).toReal
  set Jm := (mu p (Jn m)).toReal
  set φ := (mu p Fb).toReal
  have hbad : (mu p (Jn n \ En m ζ)).toReal ≤ β * Jm + φ := by
    have h1 : (mu p (Jn n \ En m ζ)).toReal ≤ (mu p (Jn n ∩ RS m S2)).toReal + φ := by
      simp only [φ, ← measureReal_def]
      exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
    have h4 : (mu p (Set.univ ∩ RS m S2)).toReal ≤ Jm :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hS2J)
    have := mul_le_mul_of_nonneg_left h4 hβ.le
    rw [one_mul] at h2
    linarith
  have hJ : ρ * (1 / 2 * Jm) ≤ J := by
    have hEm : 1 / 2 * Jm ≤ (mu p (En m ε0)).toReal := by
      have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [← e]; exact hreg1 m hmm1
    rw [hS3, one_mul] at h3
    have h5 : (mu p (Jn n ∩ RS m S3)).toReal ≤ J :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have := mul_le_mul_of_nonneg_left hEm hρ.le
    linarith
  have hφ : φ ≤ q / 4 * J := by
    have hF1 : φ ≤ |Cf| * (m : ℝ) ^ (-(k : ℝ)) := by
      have h1 := (measure_Fbad_le (p := p) (ν := ν) m).trans (hCf m hm1)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal'] at h2
      have hx : 0 ≤ (m : ℝ) ^ (-(k : ℝ)) := by positivity
      refine h2.trans (max_le ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_abs_self Cf) hx
    have hJ' : c * ((m : ℝ) / lam) ^ (-μ - 1) ≤ J := by
      have h1 := hX n hn1
      have hnm : (n : ℝ) ≤ (m : ℝ) / lam := by rw [le_div_iff₀ hlam0]; linarith
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h2 : ((m : ℝ) / lam) ^ (-μ - 1) ≤ (n : ℝ) ^ (-μ - 1) :=
        Real.rpow_le_rpow_of_nonpos hn0 hnm (by linarith)
      calc c * ((m : ℝ) / lam) ^ (-μ - 1) ≤ c * (n : ℝ) ^ (-μ - 1) :=
            mul_le_mul_of_nonneg_left h2 hc.le
        _ = c * (n : ℝ) ^ (-coneMu p - 1) := rfl
        _ ≤ J := h1
    calc φ ≤ |Cf| * (m : ℝ) ^ (-(k : ℝ)) := hF1
      _ ≤ q / 4 * (c * ((m : ℝ) / lam) ^ (-μ - 1)) := hn4 m hmn4
      _ ≤ q / 4 * J := mul_le_mul_of_nonneg_left hJ' (by positivity)
  have hsplit := real_split (p := p) (Jn n) (En m ζ) (measurableSet_En m ζ)
  have hinter : (mu p (Jn n ∩ En m ζ)).toReal = (mu p (En m ζ ∩ Jn n)).toReal := by
    rw [Set.inter_comm]
  have hβJ : β * Jm ≤ q / 4 * J := by
    have e : β * Jm = q / 4 * (ρ * (1 / 2 * Jm)) := by simp only [β]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left hJ (by positivity)
  have hqJ : 0 ≤ q * J := by positivity
  linarith

end PS
end GMS
