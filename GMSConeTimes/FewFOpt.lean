import GMSConeTimes.JTilde

/-!
# **Corollary `prop-few-F-optimal`**

Lemma `prop-few-F` holds with `1 − μ` in place of `μ'`: for `ν > 1 − μ`,
`P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν) = o^∞(n)`.

Proof (the paper's: Lemma `prop-few-renewal` for the renewal times `{X(1,i)` has no burgers`}`).
`few_renewals` needs the lower bound `P(K₁ > n) ≥ n^{−(1−μ)+o(1)}` for the first renewal `K₁`.
The paper obtains it from `P(E_i) = i^{−μ+o(1)}`; here it is derived from the exact last-renewal
identity `Σ_{k≤N} u_k v_{N−k} = 1` (`renewal_sum_eq`, `u_k = P(J > k)`, `v_j = P(K₁ > j)`) with
`N = Kn`: `1 ≤ v_n U(N) + u_{N−n} Σ_{j<n} v_j`, `v_j ≤ 1/((j+1)u_j)`, and a Potter-type bound
`u_m ≤ 2^s (j/m)^s u_j` (`potter`, from Proposition `prop-J-reg-var`, `s < μ`) makes the second
term `≤ 1/4` for large `K`.
-/

open MeasureTheory ProbabilityTheory Filter Finset Real Topology
open Sheffield Sheffield.Proved.IS
open scoped NNReal

noncomputable section

namespace GMS

lemma coneMu_pos {p : ℝ} (hp : 0 < p) : 0 < coneMu p := by
  unfold coneMu coneAngle
  have h1 : Real.arctan (√(1 - 2 * p) / p) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have : 0 < Real.pi - Real.arctan (√(1 - 2 * p) / p) := by linarith [Real.pi_pos]
  positivity

namespace RW.IntervalEvents

open scoped Classical

variable {p : unitInterval} (E : IntervalEvents p)

lemma mem_shift_noRen {X : Seq} {k M : ℕ} (hX : X ∈ E.Ev 0 k) :
    E.T k X ∈ E.noRen M ↔ ∀ j ∈ Finset.Icc 1 M, X ∉ E.Ev 0 (k + j) := by
  simp only [noRen, Set.mem_iInter, Set.mem_compl_iff]
  refine forall₂_congr fun j _ => not_congr ?_
  rw [E.concat X k j hX, E.shift k j]; rfl

lemma measure_last (k M : ℕ) :
    mu p (E.Ev 0 k ∩ E.T k ⁻¹' E.noRen M) = mu p (E.Ev 0 k) * mu p (E.noRen M) := by
  have hdep : DepOn (E.D k M) (E.T k ⁻¹' E.noRen M) := by
    have : E.T k ⁻¹' E.noRen M = ⋂ j ∈ Finset.Icc 1 M, (E.Ev k j)ᶜ := by
      ext X
      simp only [noRen, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
      refine forall₂_congr fun j _ => not_congr ?_
      rw [E.shift k j]; rfl
    rw [this]
    intro X X' h
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    exact forall₂_congr fun j hj => not_congr
      (E.dep k j X X' fun i hi => h i (E.monoK k j M (Finset.mem_Icc.1 hj).2 hi))
  rw [indep_inter p (E.disj k M) (E.dep 0 k) hdep]
  congr 1
  exact (E.mp k).measure_preimage (E.measurableSet_noRen M).nullMeasurableSet

/-- The last-renewal identity `Σ_{k ≤ N} P(E_k) P(K₁ > N − k) = 1`. -/
theorem renewal_sum_eq (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (mu p (E.Ev 0 k)).toReal * (mu p (E.noRen (N - k))).toReal = 1 := by
  set A : ℕ → Set Seq := fun k => E.Ev 0 k ∩ E.T k ⁻¹' E.noRen (N - k)
  have hcov : (⋃ k ∈ Finset.range (N + 1), A k) = Set.univ := by
    refine Set.eq_univ_of_forall fun X => ?_
    set K := Nat.findGreatest (fun k => X ∈ E.Ev 0 k) N
    have h0 : X ∈ E.Ev 0 0 := by rw [E.zero]; trivial
    have hK : X ∈ E.Ev 0 K := Nat.findGreatest_spec (P := fun k => X ∈ E.Ev 0 k) (Nat.zero_le N) h0
    have hKN : K ≤ N := Nat.findGreatest_le N
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨K, by omega, hK, (E.mem_shift_noRen hK).2 fun j hj => ?_⟩
    have hj' := Finset.mem_Icc.1 hj
    exact Nat.findGreatest_is_greatest (P := fun k => X ∈ E.Ev 0 k) (n := N) (by omega) (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) A := by
    intro k hk k' hk' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have := (E.mem_shift_noRen hX.1).1 hX.2 (k' - k) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [show k + (k' - k) = k' by omega] at this
      exact this hX'.1
    · have := (E.mem_shift_noRen hX'.1).1 hX'.2 (k - k') (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [show k' + (k - k') = k by omega] at this
      exact this hX.1
  have hmeas : ∀ k ∈ Finset.range (N + 1), MeasurableSet (A k) := fun k _ =>
    (E.measurableSet_Ev 0 k).inter ((E.measurableSet_noRen _).preimage (E.mp k).measurable)
  have hU := measureReal_biUnion_finset (μ := mu p) hdisj hmeas
  rw [hcov, probReal_univ] at hU
  rw [hU]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [A, measureReal_def]
  rw [E.measure_last, ENNReal.toReal_mul]

end RW.IntervalEvents

/-! ### Two estimates for slowly decaying sequences -/

lemma sum_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1) ≤ (n : ℝ) ^ s / s := by
  intro n
  induction n with
  | zero => simp [Real.zero_rpow hs0.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((n : ℝ) + 1))
      (by rw [neg_div, neg_le_neg_iff, div_le_one hn1]; linarith) hs0.le hs1
    have e1 : 1 + -1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
    rw [e1, Real.div_rpow (Nat.cast_nonneg n) hn1.le] at hb
    have hpow : 0 < ((n : ℝ) + 1) ^ s := by positivity
    have h2 : (n : ℝ) ^ s ≤ ((n : ℝ) + 1) ^ s - s * ((n : ℝ) + 1) ^ (s - 1) := by
      rw [div_le_iff₀ hpow] at hb
      have e2 : ((n : ℝ) + 1) ^ (s - 1) = ((n : ℝ) + 1) ^ s / ((n : ℝ) + 1) := by
        rw [Real.rpow_sub_one hn1.ne']
      rw [e2]
      have : (1 + s * (-1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ s =
          ((n : ℝ) + 1) ^ s - s * (((n : ℝ) + 1) ^ s / ((n : ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    have h3 : (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1)) * s ≤ (n : ℝ) ^ s := by
      have := ih; rwa [le_div_iff₀ hs0] at this
    rw [le_div_iff₀ hs0]
    have e : (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1) + ((n : ℝ) + 1) ^ (s - 1)) * s =
        (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1)) * s + s * ((n : ℝ) + 1) ^ (s - 1) := by ring
    rw [e]
    linarith

/-- Potter-type bound from one-step decay at scale 2. -/
lemma potter {w : ℕ → ℝ} (hw : Antitone w) (hpos : ∀ k, 0 < w k) {s : ℝ} (hs : 0 < s)
    {M0 : ℕ} (hM0 : 1 ≤ M0) (h : ∀ m, M0 ≤ m → w (2 * m) ≤ (2 : ℝ) ^ (-s) * w m) :
    ∀ j m : ℕ, M0 ≤ j → j ≤ m → w m ≤ 2 ^ s * ((j : ℝ) / m) ^ s * w j := by
  have hiter : ∀ (i j : ℕ), M0 ≤ j → w (2 ^ i * j) ≤ ((2 : ℝ) ^ (-s)) ^ i * w j := by
    intro i j hj
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, show 2 ^ i * 2 * j = 2 * (2 ^ i * j) by ring, pow_succ]
      have h1 := h (2 ^ i * j) (le_trans hj (Nat.le_mul_of_pos_left _ (by positivity)))
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-s) := by positivity
      calc w (2 * (2 ^ i * j)) ≤ 2 ^ (-s) * w (2 ^ i * j) := h1
        _ ≤ 2 ^ (-s) * (((2 : ℝ) ^ (-s)) ^ i * w j) := mul_le_mul_of_nonneg_left ih h2
        _ = _ := by ring
  intro j m hj hjm
  have hj1 : 1 ≤ j := hM0.trans hj
  set q := m / j
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hjm
  set i := Nat.log 2 q
  have hi1 : 2 ^ i ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hi2 : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hm1 : 2 ^ i * j ≤ m := le_trans (Nat.mul_le_mul_right j hi1) (Nat.div_mul_le_self m j)
  have hm2 : m < 2 ^ (i + 1) * j := by
    have := Nat.lt_mul_div_succ m (show 0 < j by omega)
    calc m < j * (m / j + 1) := this
      _ ≤ j * 2 ^ (i + 1) := Nat.mul_le_mul_left j hi2
      _ = 2 ^ (i + 1) * j := mul_comm _ _
  have hw1 := (hw hm1).trans (hiter i j hj)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hj1.trans hjm
                               linarith
  -- `2^{−si} ≤ 2^s (j/m)^s`
  have hkey : ((2 : ℝ) ^ (-s)) ^ i ≤ 2 ^ s * ((j : ℝ) / m) ^ s := by
    set a : ℝ := (2 : ℝ) ^ s
    have ha : 1 < a := Real.one_lt_rpow (by norm_num) hs
    have hpc : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ s = a ^ k := fun k => by
      simp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have hm2' : (m : ℝ) < 2 ^ (i + 1) * j := by exact_mod_cast hm2
    have hlt1 : (1 : ℝ) / 2 ^ (i + 1) < (j : ℝ) / m := by
      rw [div_lt_div_iff₀ (by positivity) hm0]; linarith
    have h2 : ((1 : ℝ) / 2 ^ (i + 1)) ^ s ≤ ((j : ℝ) / m) ^ s :=
      Real.rpow_le_rpow (by positivity) hlt1.le hs.le
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, hpc] at h2
    have e1 : ((2 : ℝ) ^ (-s)) ^ i = (a ^ i)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), inv_pow]
    rw [e1]
    have hai : 0 < a ^ i := by positivity
    calc (a ^ i)⁻¹ = a * (1 / a ^ (i + 1)) := by rw [pow_succ]; field_simp
      _ ≤ a * ((j : ℝ) / m) ^ s := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc w m ≤ ((2 : ℝ) ^ (-s)) ^ i * w j := hw1
    _ ≤ 2 ^ s * ((j : ℝ) / m) ^ s * w j := mul_le_mul_of_nonneg_right hkey (hpos j).le

/-! ### The corollary -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

open RW.IntervalEvents in
/-- The tail of the first no-burger time `K₁ = min {i ≥ 1 : X(1,i)` has no burgers`}`:
`P(K₁ > n) ≥ n^{−(1−μ)+o(1)}`. -/
theorem noRen_lower (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 - coneMu p) - ε) ≤ (mu p ((noBurgerEvents p).noRen n)).toReal := by
  intro ε hε
  set E := noBurgerEvents p
  set μ := coneMu p
  have hμ0 : 0 < μ := coneMu_pos hp0
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  set ε' := min ε (μ / 2)
  have hε' : 0 < ε' := lt_min hε (by positivity)
  set s := μ - ε'
  have hs0 : 0 < s := by have : ε' ≤ μ / 2 := min_le_right _ _
                         simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  -- `u_k = P(J > k)`
  set u : ℕ → ℝ := fun k => (mu p (PS.Jn k)).toReal
  have hu_eq : ∀ k, (mu p (E.Ev 0 k)).toReal = u k := fun k => by
    have : E.Ev 0 k = {X | (window X 1 k).burgers = []} := by ext X; exact mem_nb0 p X k
    simp only [u, PS.Jn, this]
    rw [measure_window_back p (fun r => r.burgers = []) k]
  have hu : Antitone u := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (PS.Jn_sub_Jm hab))
  have hupos1 : ∀ k, 1 ≤ k → 0 < u k := fun k hk => by
    have := PS.Jp_pos Shi Shi2 B hB hind p hp0 hp k hk
    rwa [PS.Jp_prob] at this
  have hupos : ∀ k, 0 < u k := fun k => by
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · rw [h0]; exact (hupos1 1 le_rfl).trans_le (hu (Nat.zero_le 1))
    · exact hupos1 k hk
  set v : ℕ → ℝ := fun j => (mu p (E.noRen j)).toReal
  have hv : Antitone v := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (E.noRen_anti hab))
  have hv0 : ∀ j, 0 ≤ v j := fun j => ENNReal.toReal_nonneg
  have hid : ∀ N, ∑ k ∈ Finset.range (N + 1), u k * v (N - k) = 1 := fun N => by
    have := E.renewal_sum_eq N
    simpa only [hu_eq] using this
  -- `v_j ≤ 1/((j+1) u_j)`
  have hvj : ∀ j, v j ≤ 1 / (((j : ℝ) + 1) * u j) := fun j => by
    have h1 : ((j : ℝ) + 1) * u j * v j ≤ 1 := by
      calc ((j : ℝ) + 1) * u j * v j = ∑ k ∈ Finset.range (j + 1), u j * v j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ k ∈ Finset.range (j + 1), u k * v (j - k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := Finset.mem_range.1 hk
            exact mul_le_mul (hu (by omega)) (hv (Nat.sub_le j k)) (hv0 _) (hupos k).le
        _ = 1 := hid j
    have : 0 < ((j : ℝ) + 1) * u j := mul_pos (by positivity) (hupos j)
    rw [le_div_iff₀ this]; linarith
  -- one-step decay from Proposition `prop-J-reg-var`
  have hRV := PS.J_reg_var Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp 2 one_lt_two
  have hlt : (2 : ℝ) ^ (-μ) < 2 ^ (-s) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simp only [s]; linarith)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 ((hRV.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hlt))
  set M0 := max M1 1
  have hM0 : 1 ≤ M0 := le_max_right _ _
  have hstep : ∀ m, M0 ≤ m → u (2 * m) ≤ (2 : ℝ) ^ (-s) * u m := fun m hm => by
    have h1 := hM1 m ((le_max_left _ _).trans hm)
    simp only [Function.comp_apply, Nat.floor_natCast] at h1
    rw [show ⌊(2 : ℝ) * m⌋₊ = 2 * m by exact_mod_cast Nat.floor_natCast (2 * m)] at h1
    rw [div_lt_iff₀ (hupos m)] at h1
    exact h1.le
  have hP := potter hu hupos hs0 hM0 hstep
  -- decay `u_m ≤ Cp m^{−s}`
  set Cp := 2 ^ s * (M0 : ℝ) ^ s * u M0
  have hCp : 0 < Cp := mul_pos (by positivity) (hupos M0)
  have hudecay : ∀ m, M0 ≤ m → u m ≤ Cp * (m : ℝ) ^ (-s) := fun m hm => by
    have := hP M0 m le_rfl hm
    have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hM0.trans hm
                                 linarith
    rw [Real.div_rpow (Nat.cast_nonneg _) hm0.le] at this
    calc u m ≤ 2 ^ s * ((M0 : ℝ) ^ s / (m : ℝ) ^ s) * u M0 := this
      _ = Cp * (m : ℝ) ^ (-s) := by
          simp only [Cp]; rw [Real.rpow_neg hm0.le]; field_simp
  -- the constant `K`
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((2 ^ s * 8 / s) ^ (1 / s))
  set K := K0 + 2
  have hK2 : 2 ≤ K := by omega
  have hKs : 2 ^ s * ((K : ℝ) - 1) ^ (-s) / s ≤ 1 / 8 := by
    have hK1 : (2 ^ s * 8 / s) ^ (1 / s) < (K : ℝ) - 1 := by
      have : (K0 : ℝ) + 1 = (K : ℝ) - 1 := by simp only [K]; push_cast; ring
      linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hK1 hs0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one] at h1
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hpos' : 0 < ((K : ℝ) - 1) ^ s := by
      have : (0 : ℝ) < (K : ℝ) - 1 := by linarith
      positivity
    rw [div_lt_iff₀ hs0] at h1
    rw [Real.rpow_neg (by linarith), div_le_iff₀ hs0]
    rw [← div_eq_mul_inv, div_le_iff₀ hpos']
    linarith
  -- large `n`
  have hmt : Tendsto (fun n : ℕ => (K - 1) * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ_of_le (Nat.le_mul_of_pos_left n (by omega)))
      tendsto_id
  have hsmall : Tendsto (fun n : ℕ => (M0 : ℝ) * u ((K - 1) * n + 1) / u M0) atTop (𝓝 0) := by
    have hD : 0 ≤ (M0 : ℝ) / u M0 := div_nonneg (Nat.cast_nonneg _) (hupos M0).le
    have h1 : Tendsto (fun n : ℕ => ((M0 : ℝ) / u M0 * Cp) *
        (((K - 1) * n + 1 : ℕ) : ℝ) ^ (-s)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hs0).comp (tendsto_natCast_atTop_atTop.comp hmt)).const_mul
        ((M0 : ℝ) / u M0 * Cp)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hupos _).le) (hupos M0).le) ?_ h1
    filter_upwards [hmt.eventually_ge_atTop M0] with n hn
    have := hudecay _ hn
    calc (M0 : ℝ) * u ((K - 1) * n + 1) / u M0 = (M0 : ℝ) / u M0 * u ((K - 1) * n + 1) := by ring
      _ ≤ (M0 : ℝ) / u M0 * (Cp * (((K - 1) * n + 1 : ℕ) : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left this hD
      _ = _ := by ring
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by
    norm_num)))
  -- the main inequality for `n ≥ n2`
  set n2 := max n1 M0
  have hmain : ∀ n, n2 ≤ n → 3 / 4 ≤ v n * ∑ k ∈ Finset.range (K * n + 1), u k := by
    intro n hn
    have hnM0 : M0 ≤ n := (le_max_right _ _).trans hn
    have hn1' : n1 ≤ n := (le_max_left _ _).trans hn
    have hn0 : 1 ≤ n := hM0.trans hnM0
    set N := K * n
    have hNdef : N = K * n := rfl
    have hN2 : 2 * n ≤ N := Nat.mul_le_mul_right n hK2
    have hNn : n ≤ N := by omega
    -- split the identity
    have hsplit := hid N
    rw [← Finset.sum_range_add_sum_Ico _ (show N - n + 1 ≤ N + 1 by omega)] at hsplit
    have hA : ∑ k ∈ Finset.range (N - n + 1), u k * v (N - k) ≤
        v n * ∑ k ∈ Finset.range (K * n + 1), u k := by
      calc ∑ k ∈ Finset.range (N - n + 1), u k * v (N - k)
          ≤ ∑ k ∈ Finset.range (N - n + 1), u k * v n := Finset.sum_le_sum fun k hk => by
            have := Finset.mem_range.1 hk
            exact mul_le_mul_of_nonneg_left (hv (by omega)) (hupos k).le
        _ ≤ ∑ k ∈ Finset.range (K * n + 1), u k * v n := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le _ _))) fun k _ _ => mul_nonneg (hupos k).le (hv0 n)
        _ = v n * ∑ k ∈ Finset.range (K * n + 1), u k := by rw [← Finset.sum_mul, mul_comm]
    have hB' : ∑ k ∈ Finset.Ico (N - n + 1) (N + 1), u k * v (N - k) ≤ 1 / 4 := by
      have hNn1 : N - n + 1 = (K - 1) * n + 1 := by
        simp only [N]; rw [Nat.sub_one_mul]
      -- reindex by `j = N − k`
      have h1 : ∑ k ∈ Finset.Ico (N - n + 1) (N + 1), u k * v (N - k) ≤
          ∑ k ∈ Finset.Ico (N - n + 1) (N + 1), u (N - n + 1) * v (N - k) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
          (hu (Finset.mem_Ico.1 hk).1) (hv0 _)
      have h2 : ∑ k ∈ Finset.Ico (N - n + 1) (N + 1), u (N - n + 1) * v (N - k) =
          ∑ j ∈ Finset.range n, u (N - n + 1) * v j := by
        rw [Finset.sum_Ico_eq_sum_range]
        rw [show N + 1 - (N - n + 1) = n by omega]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        congr 2; omega
      have h3 : ∑ j ∈ Finset.range n, u (N - n + 1) * v j ≤
          ∑ j ∈ Finset.range n, u (N - n + 1) / (((j : ℝ) + 1) * u j) :=
        Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (hvj j) (hupos (N - n + 1)).le
          rwa [mul_one_div] at this
      -- small `j`
      have h4 : ∑ j ∈ Finset.range n, u (N - n + 1) / (((j : ℝ) + 1) * u j) ≤
          ∑ j ∈ Finset.range M0, u (N - n + 1) / u M0 +
            ∑ j ∈ Finset.range n, 2 ^ s * (((N - n + 1 : ℕ) : ℝ)) ^ (-s) * ((j : ℝ) + 1) ^ (s - 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ hnM0]
        refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
        · have hjM : j < M0 := Finset.mem_range.1 hj
          refine div_le_div_of_nonneg_left (hupos _).le (hupos M0) ?_
          have := hu (show j ≤ M0 by omega)
          nlinarith [hupos M0, show (1 : ℝ) ≤ (j : ℝ) + 1 by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]]
        · refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
            fun j _ _ => by positivity)
          have hj := Finset.mem_Ico.1 hj
          have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hjpos : (0 : ℝ) < j := by have : (1 : ℝ) ≤ j := by exact_mod_cast hM0.trans hj.1
                                         linarith
          have hNpos : (0 : ℝ) < ((N - n + 1 : ℕ) : ℝ) := by positivity
          have hpj := hP j (N - n + 1) hj.1 (by omega)
          rw [div_le_iff₀ (mul_pos hj0 (hupos j))]
          rw [Real.div_rpow hjpos.le hNpos.le] at hpj
          have hjj : (j : ℝ) ^ s ≤ ((j : ℝ) + 1) ^ s := Real.rpow_le_rpow hjpos.le (by linarith) hs0.le
          have e1 : ((j : ℝ) + 1) ^ (s - 1) * ((j : ℝ) + 1) = ((j : ℝ) + 1) ^ s := by
            rw [Real.rpow_sub_one hj0.ne']; field_simp
          have e2 : (((N - n + 1 : ℕ) : ℝ)) ^ (-s) = 1 / (((N - n + 1 : ℕ) : ℝ)) ^ s := by
            rw [Real.rpow_neg hNpos.le, one_div]
          rw [e2]
          calc u (N - n + 1) ≤ 2 ^ s * ((j : ℝ) ^ s / ((N - n + 1 : ℕ) : ℝ) ^ s) * u j := hpj
            _ ≤ 2 ^ s * (((j : ℝ) + 1) ^ s / ((N - n + 1 : ℕ) : ℝ) ^ s) * u j := by
                gcongr
            _ = 2 ^ s * (1 / ((N - n + 1 : ℕ) : ℝ) ^ s) * ((j : ℝ) + 1) ^ (s - 1) *
                  (((j : ℝ) + 1) * u j) := by rw [← e1]; ring
      have h5 : ∑ j ∈ Finset.range M0, u (N - n + 1) / u M0 < 1 / 8 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have := hn1 n hn1'
        rw [hNn1]
        rwa [mul_div_assoc] at this
      have h6 : ∑ j ∈ Finset.range n, 2 ^ s * (((N - n + 1 : ℕ) : ℝ)) ^ (-s) *
          ((j : ℝ) + 1) ^ (s - 1) ≤ 1 / 8 := by
        rw [← Finset.mul_sum]
        have hsum := sum_rpow_le hs0 hs1.le n
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hNge : ((K : ℝ) - 1) * n ≤ ((N - n + 1 : ℕ) : ℝ) := by
          rw [hNn1]; push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; linarith
        have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
          have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
          linarith
        have hpw : (((N - n + 1 : ℕ) : ℝ)) ^ (-s) ≤ (((K : ℝ) - 1) * n) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hNge (by linarith)
        rw [Real.mul_rpow hK1.le hn0'.le] at hpw
        calc 2 ^ s * (((N - n + 1 : ℕ) : ℝ)) ^ (-s) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (s - 1)
            ≤ 2 ^ s * (((K : ℝ) - 1) ^ (-s) * (n : ℝ) ^ (-s)) * ((n : ℝ) ^ s / s) := by
              gcongr
          _ = 2 ^ s * ((K : ℝ) - 1) ^ (-s) / s * ((n : ℝ) ^ (-s) * (n : ℝ) ^ s) := by ring
          _ = 2 ^ s * ((K : ℝ) - 1) ^ (-s) / s := by
              rw [← Real.rpow_add hn0', neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ 1 / 8 := hKs
      linarith
    linarith
  -- `U(N) ≤ C n^{1−s}`
  set CU : ℝ := M0 + Cp * (K : ℝ) ^ (1 - s) / (1 - s)
  have hCU : 0 < CU := by
    have : 0 < 1 - s := by linarith
    positivity
  have hU : ∀ n, 1 ≤ n → ∑ k ∈ Finset.range (K * n + 1), u k ≤ CU * (n : ℝ) ^ (1 - s) := by
    intro n hn
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ∀ k, u k ≤ 1 := fun k => by
      have := prob_le_one (μ := mu p) (s := PS.Jn k)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact this)
    have hb : ∀ k ∈ Finset.range (K * n + 1), u k ≤
        (if k < M0 then 1 else 0) + Cp * ((k : ℝ)) ^ (-s) * (if M0 ≤ k then 1 else 0) := by
      intro k _
      by_cases hk : k < M0
      · simp only [hk, ite_true, show ¬ M0 ≤ k by omega, ite_false, mul_zero, add_zero]
        exact h1 k
      · simp only [hk, ite_false, show M0 ≤ k by omega, ite_true, mul_one, zero_add]
        exact hudecay k (by omega)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_add_distrib]
    have hs1' : 0 < 1 - s := by linarith
    have e1 : ∑ k ∈ Finset.range (K * n + 1), (if k < M0 then (1 : ℝ) else 0) ≤ M0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.range (K * n + 1)).filter (fun k => k < M0) ⊆ Finset.range M0 := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M0).le
    have e2 : ∑ k ∈ Finset.range (K * n + 1), Cp * (k : ℝ) ^ (-s) * (if M0 ≤ k then (1 : ℝ) else 0) ≤
        Cp * ((K * n : ℕ) : ℝ) ^ (1 - s) / (1 - s) := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      have hsum := sum_rpow_le hs1' (by linarith) (K * n)
      rw [show 1 - s - 1 = -s by ring] at hsum
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) hCp.le
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one]
      have : (0 : ℕ) < M0 := by omega
      simp only [Nat.cast_zero, show ¬ M0 ≤ 0 by omega, ite_false, mul_zero, add_zero]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs <;> simp <;> positivity
    have e3 : ((K * n : ℕ) : ℝ) ^ (1 - s) = (K : ℝ) ^ (1 - s) * (n : ℝ) ^ (1 - s) := by
      push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hn1s : (1 : ℝ) ≤ (n : ℝ) ^ (1 - s) := Real.one_le_rpow hn0 hs1'.le
    calc _ ≤ (M0 : ℝ) + Cp * ((K * n : ℕ) : ℝ) ^ (1 - s) / (1 - s) := add_le_add e1 e2
      _ = (M0 : ℝ) + Cp * (K : ℝ) ^ (1 - s) / (1 - s) * (n : ℝ) ^ (1 - s) := by rw [e3]; ring
      _ ≤ CU * (n : ℝ) ^ (1 - s) := by
          simp only [CU]; nlinarith [show (0 : ℝ) ≤ M0 from Nat.cast_nonneg _]
  -- conclusion
  have hv2 : 0 < v n2 := by
    have := hmain n2 le_rfl
    by_contra h
    push Not at h
    have hv0' : v n2 = 0 := le_antisymm h (hv0 _)
    rw [hv0', zero_mul] at this
    linarith
  refine ⟨min (3 / (4 * CU)) (v n2), lt_min (by positivity) hv2, fun n hn => ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpw : (n : ℝ) ^ (-(1 - μ) - ε) ≤ (n : ℝ) ^ (-(1 - s)) :=
    Real.rpow_le_rpow_of_exponent_le hn0 (by
      have : ε' ≤ ε := min_le_left _ _
      simp only [s]; linarith)
  by_cases hn2 : n2 ≤ n
  · have h1 := hmain n hn2
    have h2 := hU n hn
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 - s) := by positivity
    have h3 : 3 / (4 * CU) * (n : ℝ) ^ (-(1 - s)) ≤ v n := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 (hv0 n)
      nlinarith
    calc min (3 / (4 * CU)) (v n2) * (n : ℝ) ^ (-(1 - μ) - ε)
        ≤ 3 / (4 * CU) * (n : ℝ) ^ (-(1 - s)) :=
          mul_le_mul (min_le_left _ _) hpw (by positivity) (by positivity)
      _ ≤ v n := h3
  · push Not at hn2
    have h1 : (n : ℝ) ^ (-(1 - μ) - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn0 (by linarith)
    calc min (3 / (4 * CU)) (v n2) * (n : ℝ) ^ (-(1 - μ) - ε) ≤ v n2 * 1 :=
          mul_le_mul (min_le_right _ _) h1 (by positivity) (hv0 _)
      _ = v n2 := mul_one _
      _ ≤ v n := hv hn2.le

/-- **Corollary `prop-few-F-optimal`** (conditional on the imported results): for `ν > 1 − μ`,
`P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν) = o^∞(n)`. -/
theorem few_F_optimal (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (ν : ℝ)
    (hν : 1 - coneMu p < ν) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  set E := noBurgerEvents p
  have hlow := noRen_lower Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp
  have hβ : 0 ≤ 1 - coneMu p := by linarith [coneMu_lt_one hp0]
  obtain ⟨C, hC⟩ := RW.IntervalEvents.few_renewals E (1 - coneMu p) ν hβ hν
    (fun ε hε => by
      obtain ⟨c, hc, h⟩ := hlow ε hε
      exact ⟨c, hc, fun n hn => by simpa [sub_eq_add_neg] using h n hn⟩) k
  refine ⟨C, fun n hn => le_trans (measure_mono ?_) (hC n hn)⟩
  rintro X ⟨i, hi, h⟩
  exact ⟨i, hi, h.trans (by exact_mod_cast count_flex_le_Mc p X i)⟩

end GMS
