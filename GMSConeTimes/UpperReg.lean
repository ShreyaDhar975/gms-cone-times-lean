import GMSConeTimes.FPos

/-!
# §5.2: Lemma `prop-upper-regularity-subsequence`

`Ĝ_m(C) = {sup_{j ∈ [1,m]} |X(−j,−1)| ≤ C√m}`.

**Lemma `prop-upper-regularity-subsequence`.** There is `N_*` such that for each `N ≥ N_*` there
is `c_*(N) > 0` with: for every `q ∈ (0, 1/2)` and every `n ≥ 1` there is `m ∈ [n, Nn]` with
`P(Ĝ_m(c_*(N) log q⁻¹) | J > m) ≥ 1 − q`.

(The paper states this for `m ∈ [N^{k−1}+1, N^k]` and `k ≥ k_*`; the version here holds for every
`n`.) Proof: decompose `{∃ i ∈ [n, Nn] : X(1,i)` has no burgers`}` (probability `≥ b` by
`prop-F-pos`) according to the **last** such `i = m`; the event `{last = m}` is
`{X(1,m)` has no burgers`} ∩ R_m` with `R_m` determined by `X_{m+1} … X_{Nn}` (this replaces the
paper's `K_{N^k}`, and needs no `F`). Sheffield's Lemma 3.13 (`Sheffield.wordlength`, proved in
the Sheffield formalization) bounds the bad part, a pigeonhole gives `m`, and
`prop-reverse-length` plus translation invariance move the estimate to `X(−j,−1)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

/-- `Ĝ_m(C)`. -/
def Ghat (m : ℕ) (C : ℝ) : Set Seq :=
  {X | ∀ j ∈ Finset.Icc 1 m, ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ C * √(m : ℝ)}

lemma depOn_Ghat (m : ℕ) (C : ℝ) : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (Ghat m C) := by
  intro X X' h
  simp only [Ghat, Set.mem_ofPred_eq]
  have hw : ∀ j ∈ Finset.Icc 1 m, window X (-(j : ℤ)) (-1) = window X' (-(j : ℤ)) (-1) :=
    fun j hj => window_eq_of_agree fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi hj ⊢; omega)
  exact ⟨fun H j hj => hw j hj ▸ H j hj, fun H j hj => (hw j hj).symm ▸ H j hj⟩

lemma measurableSet_Ghat (m : ℕ) (C : ℝ) : MeasurableSet (Ghat m C) := (depOn_Ghat m C).measurableSet

/-- A pigeonhole step. -/
lemma exists_good {ι : Type*} (s : Finset ι) (a t : ι → ℝ) (c : ℝ) (ht : ∀ i, 0 ≤ t i)
    (hat : ∀ i, a i ≤ t i) (hpos : 0 < ∑ i ∈ s, t i) (hsum : c * ∑ i ∈ s, t i ≤ ∑ i ∈ s, a i) :
    ∃ i ∈ s, 0 < t i ∧ c * t i ≤ a i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i ∈ s, a i ≤ c * t i := by
    intro i hi
    rcases (ht i).lt_or_eq with h | h
    · exact (hcon i hi h).le
    · have := hat i; rw [← h] at this ⊢; linarith
  obtain ⟨i0, hi0, hti0⟩ : ∃ i ∈ s, 0 < t i := by
    by_contra h; push Not at h
    have : ∑ i ∈ s, t i ≤ 0 := Finset.sum_nonpos h
    linarith
  have h2 : ∑ i ∈ s, a i < ∑ i ∈ s, c * t i :=
    Finset.sum_lt_sum h1 ⟨i0, hi0, hcon i0 hi0 hti0⟩
  rw [← Finset.mul_sum] at h2
  linarith

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-upper-regularity-subsequence`** (conditional on the imported results). -/
theorem upper_reg (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∃ cs : ℝ, 0 < cs ∧ ∀ q : ℝ, 0 < q → q < 1 / 2 → ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, n ≤ m ∧ m ≤ N * n ∧
        (1 - q) * (mu p (Jn m)).toReal ≤
          (mu p (Jn m ∩ Ghat m (cs * Real.log q⁻¹))).toReal := by
  obtain ⟨b, hb, N0, hFpos⟩ := F_pos Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
  obtain ⟨C1, C2, hC1, hC2, hwl⟩ := Sheffield.wordlength p
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set ℓ := |Real.log (C1 / b)|
  set cs0 := √(N : ℝ) / C2 * (1 + ℓ / Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcs0 : 0 < cs0 := by positivity
  refine ⟨2 * cs0, by positivity, fun q hq0 hq n hn1 => ?_⟩
  set C := cs0 * Real.log q⁻¹
  have hlq : Real.log 2 < Real.log q⁻¹ :=
    Real.log_lt_log (by norm_num) (by
      have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [lt_inv_comm₀ (by norm_num) hq0, h2]; exact hq)
  have hC : 0 < C := mul_pos hcs0 (by linarith)
  -- the tail estimate
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have htail : C1 * Real.exp (-C2 * (C / √(N : ℝ))) ≤ q * b := by
    have e1 : C2 * (C / √(N : ℝ)) = (1 + ℓ / Real.log 2) * Real.log q⁻¹ := by
      simp only [C, cs0]; field_simp
    have h1 : Real.log (C1 / b) + Real.log q⁻¹ ≤ (1 + ℓ / Real.log 2) * Real.log q⁻¹ := by
      have h3 : ℓ ≤ ℓ / Real.log 2 * Real.log q⁻¹ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
        exact mul_le_mul_of_nonneg_left hlq.le (abs_nonneg _)
      have := le_abs_self (Real.log (C1 / b))
      have e2 : (1 + ℓ / Real.log 2) * Real.log q⁻¹ = Real.log q⁻¹ + ℓ / Real.log 2 * Real.log q⁻¹ := by
        ring
      linarith
    have h2 : Real.log (C1 / b) + Real.log q⁻¹ = Real.log (C1 / (q * b)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have hX : Real.log (C1 / (q * b)) ≤ C2 * (C / √(N : ℝ)) := by rw [e1, ← h2]; exact h1
    have h4 : Real.exp (-(C2 * (C / √(N : ℝ)))) ≤ Real.exp (-Real.log (C1 / (q * b))) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h4
    rw [neg_mul]
    calc C1 * Real.exp (-(C2 * (C / √(N : ℝ)))) ≤ C1 * (q * b / C1) :=
          mul_le_mul_of_nonneg_left h4 hC1.le
      _ = q * b := by field_simp
  set M := N * n
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnM : n ≤ M := Nat.le_mul_of_pos_left n (by omega)
  set A : Set Seq := {X | ∃ i : ℕ, n ≤ i ∧ i ≤ M ∧ (window X 1 i).burgers = []}
  have hA : b ≤ (mu p A).toReal := hFpos N (le_of_max_le_left hN) n
  set R : ℕ → Set Seq := fun m =>
    {X | ∀ i ∈ Finset.Icc (m + 1) M, (window X ((m : ℤ) + 1) i).burgers ≠ []}
  have hRdep : ∀ m : ℕ, DepOn (Finset.Icc ((m : ℤ) + 1) M) (R m) := by
    intro m X X' h
    simp only [R, Set.mem_ofPred_eq]
    have hw : ∀ i ∈ Finset.Icc (m + 1) M, window X ((m : ℤ) + 1) i = window X' ((m : ℤ) + 1) i :=
      fun i hi => window_eq_of_agree fun k hk => h k (by
        simp only [Finset.mem_Icc] at hi hk ⊢; omega)
    exact ⟨fun H i hi => hw i hi ▸ H i hi, fun H i hi => (hw i hi).symm ▸ H i hi⟩
  set T : ℕ → Set Seq := fun m => Ev m ∩ R m
  set Gp : ℕ → Set Seq := fun m =>
    {X | ∀ i ∈ Finset.Icc 1 m, ((window X 1 i).length : ℝ) ≤ C * √(m : ℝ)}
  have hGpdep : ∀ m : ℕ, DepOn (Finset.Icc 1 (m : ℤ)) (Gp m) := by
    intro m X X' h
    simp only [Gp, Set.mem_ofPred_eq]
    have hw : ∀ i ∈ Finset.Icc 1 m, window X 1 i = window X' 1 i :=
      fun i hi => window_eq_of_agree fun k hk => h k (by
        simp only [Finset.mem_Icc] at hi hk ⊢; omega)
    exact ⟨fun H i hi => hw i hi ▸ H i hi, fun H i hi => (hw i hi).symm ▸ H i hi⟩
  have hEvdep : ∀ m : ℕ, DepOn (Finset.Icc 1 (m : ℤ)) (Ev m) := fun m =>
    depOn_window (a := 1) (b := (m : ℤ)) (fun r => r.burgers = [])
  have hTm : ∀ m, MeasurableSet (T m) := fun m =>
    (measurableSet_Ev m).inter (hRdep m).measurableSet
  have hGm : ∀ m, MeasurableSet (Gp m) := fun m => (hGpdep m).measurableSet
  -- composition with an empty prefix
  have hcomp : ∀ (X : Seq) (m i : ℕ), m < i → (window X 1 m).burgers = [] →
      (window X 1 i).burgers = (window X ((m : ℤ) + 1) i).burgers := by
    intro X m i hmi h0
    have hw : window X 1 i = reduce (segment X 1 m ++ segment X ((m : ℤ) + 1) i) := by
      unfold window
      rw [Sheffield.Proved.segment_append X 1 m i (by omega) (by omega)]
    rw [hw, reduce_append_noBurgers h0]; rfl
  -- disjointness and covering
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc n M)) T := by
    intro m _ m' _ hne
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have := hX.2 m' (by
        have := Finset.mem_Icc.1 (show m' ∈ Finset.Icc n M from by assumption); simp only
          [Finset.mem_Icc]; omega)
      exact this (by rw [← hcomp X m m' h hX.1]; exact hX'.1)
    · have := hX'.2 m (by
        have := Finset.mem_Icc.1 (show m ∈ Finset.Icc n M from by assumption); simp only
          [Finset.mem_Icc]; omega)
      exact this (by rw [← hcomp X m' m h hX'.1]; exact hX.1)
  have hcov : A = ⋃ m ∈ Finset.Icc n M, T m := by
    ext X
    simp only [A, T, R, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Ev, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi1, hi2, hi3⟩
      set F := (Finset.Icc n M).filter (fun j : ℕ => (window X 1 (j : ℤ)).burgers = [])
      have hF : F.Nonempty := ⟨i, by simp only [F, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, hi2⟩, hi3⟩⟩
      set m := F.max' hF
      have hm : (n ≤ m ∧ m ≤ M) ∧ (window X 1 (m : ℤ)).burgers = [] := by
        have := F.max'_mem hF
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at this
        exact this
      refine ⟨m, hm.1, hm.2, fun j hj h0 => ?_⟩
      have hjF : j ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hj.2⟩, by rw [hcomp X m j (by omega) hm.2]; exact h0⟩
      have := F.le_max' j hjF
      omega
    · rintro ⟨m, ⟨hm1, hm2⟩, hm3, -⟩
      exact ⟨m, hm1, hm2, hm3⟩
  have hsumA : (mu p A).toReal = ∑ m ∈ Finset.Icc n M, (mu p (T m)).toReal := by
    rw [hcov, measure_biUnion_finset hdisj (fun m _ => hTm m),
      ENNReal.toReal_sum (fun m _ => measure_ne_top _ _)]
  -- the bad part
  set Bad : Set Seq := {X | ∃ i ∈ Finset.Icc 1 M, C / √(N : ℝ) * √(M : ℝ) < ((window X 1 i).length : ℝ)}
  have hBad : (mu p Bad).toReal ≤ q * b := by
    have := hwl (C / √(N : ℝ)) (by positivity) M hM1
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this.trans htail
  have hbadsub : (⋃ m ∈ Finset.Icc n M, T m \ Gp m) ⊆ Bad := by
    intro X hX
    simp only [Set.mem_iUnion, Set.mem_sdiff, Finset.mem_Icc] at hX
    obtain ⟨m, ⟨hm1, hm2⟩, -, hG⟩ := hX
    simp only [Gp, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨i, hi, hlen⟩ := hG
    simp only [Finset.mem_Icc] at hi
    refine ⟨i, Finset.mem_Icc.2 ⟨hi.1, hi.2.trans hm2⟩, lt_of_le_of_lt ?_ hlen⟩
    have hMr : √(M : ℝ) = √(N : ℝ) * √(n : ℝ) := by
      simp only [M]; push_cast; exact Real.sqrt_mul (by linarith) _
    rw [hMr, div_mul_eq_mul_div, mul_comm (√(N : ℝ)), ← mul_assoc, mul_div_assoc, div_self hsN.ne',
      mul_one]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm1)) hC.le
  have hdisj2 : Set.PairwiseDisjoint (↑(Finset.Icc n M)) (fun m => T m \ Gp m) :=
    fun m hm m' hm' hne => (hdisj hm hm' hne).mono Set.sdiff_subset Set.sdiff_subset
  have hsumBad : ∑ m ∈ Finset.Icc n M, (mu p (T m \ Gp m)).toReal ≤ q * b := by
    rw [← ENNReal.toReal_sum (fun m _ => measure_ne_top _ _), ← measure_biUnion_finset hdisj2
      (fun m _ => (hTm m).diff (hGm m))]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hbadsub)).trans hBad
  have hsplit : ∀ m, (mu p (T m)).toReal = (mu p (T m ∩ Gp m)).toReal + (mu p (T m \ Gp m)).toReal := by
    intro m
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_diff _ (hGm m)]
  -- pigeonhole
  have hpos : 0 < ∑ m ∈ Finset.Icc n M, (mu p (T m)).toReal := by rw [← hsumA]; linarith
  obtain ⟨m, hmI, hTpos, hgood⟩ := exists_good (Finset.Icc n M) (fun m => (mu p (T m ∩ Gp m)).toReal)
    (fun m => (mu p (T m)).toReal) (1 - q) (fun _ => ENNReal.toReal_nonneg)
    (fun m => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)) hpos (by
      have h1 : ∑ m ∈ Finset.Icc n M, (mu p (T m)).toReal =
          ∑ m ∈ Finset.Icc n M, (mu p (T m ∩ Gp m)).toReal +
            ∑ m ∈ Finset.Icc n M, (mu p (T m \ Gp m)).toReal := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => hsplit m
      have h2 : q * b ≤ q * ∑ m ∈ Finset.Icc n M, (mu p (T m)).toReal := by
        rw [← hsumA]; exact mul_le_mul_of_nonneg_left hA hq0.le
      nlinarith)
  simp only [Finset.mem_Icc] at hmI
  refine ⟨m, hmI.1, hmI.2, ?_⟩
  -- independence of the past and `R_m`
  have hdisjm : Disjoint (Finset.Icc 1 (m : ℤ)) (Finset.Icc ((m : ℤ) + 1) M) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy; omega
  have hT1 : mu p (T m) = mu p (Ev m) * mu p (R m) := indep_inter p hdisjm (hEvdep m) (hRdep m)
  have hT2 : mu p (T m ∩ Gp m) = mu p (Ev m ∩ Gp m) * mu p (R m) := by
    have : T m ∩ Gp m = (Ev m ∩ Gp m) ∩ R m := by
      simp only [T]; ext X; simp only [Set.mem_inter_iff]; tauto
    rw [this]
    exact indep_inter p hdisjm (fun X X' h => by
      simp only [Set.mem_inter_iff]; rw [hEvdep m X X' h, hGpdep m X X' h]) (hRdep m)
  rw [hT1, ENNReal.toReal_mul] at hgood hTpos
  rw [hT2, ENNReal.toReal_mul] at hgood
  have hR : 0 < (mu p (R m)).toReal := by
    by_contra h; push Not at h
    have := le_antisymm h ENNReal.toReal_nonneg
    rw [this, mul_zero] at hTpos; exact lt_irrefl _ hTpos
  have hgood' : (1 - q) * (mu p (Ev m)).toReal ≤ (mu p (Ev m ∩ Gp m)).toReal := by
    have := hgood
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hR
  -- translation and `prop-reverse-length`
  have htr : Ev m ∩ Gp m ⊆ {X | tr ((m : ℤ) + 1) X ∈ Jn m ∩ Ghat m (2 * cs0 * Real.log q⁻¹)} := by
    rintro X ⟨hE, hG⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Jn, Ghat, window_tr]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show -(m : ℤ) + ((m : ℤ) + 1) = 1 by ring, show (-1 : ℤ) + ((m : ℤ) + 1) = m by ring]
      exact hE
    · simp only [Finset.mem_Icc] at hj
      rw [show (-1 : ℤ) + ((m : ℤ) + 1) = m by ring]
      have hGm' := hG m (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      have hC2 : 2 * cs0 * Real.log q⁻¹ * √(m : ℝ) = C * √(m : ℝ) + C * √(m : ℝ) := by
        simp only [C]; ring
      rw [hC2]
      have hCm : 0 ≤ C * √(m : ℝ) := by positivity
      rcases (Nat.lt_or_ge j m) with hjm | hjm
      · set j' := m + 1 - j
        have hj2 : 2 ≤ j' := by omega
        have hrl := reverse_length X m j' hj2 (by omega)
        have e1 : -(j : ℤ) + ((m : ℤ) + 1) = (j' : ℤ) := by simp only [j']; push_cast [Nat.sub_add_comm (by omega : j ≤ m + 1)]; omega
        rw [e1]
        have hG2 := hG (m - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have e2 : ((j' : ℤ) - 1) = ((m - j : ℕ) : ℤ) := by simp only [j']; omega
        have hrl' : ((window X j' m).length : ℝ) ≤ (window X 1 m).length +
            (window X 1 ((m - j : ℕ) : ℤ)).length := by
          rw [← e2]; exact_mod_cast hrl
        have hmj : C * √((m - j : ℕ) : ℝ) ≤ C * √(m : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m j)) hC.le
        linarith
      · have hjm' : j = m := le_antisymm hj.2 hjm
        subst hjm'
        rw [show -(j : ℤ) + ((j : ℤ) + 1) = 1 by ring]
        linarith
  have hmeas : MeasurableSet (Jn m ∩ Ghat m (2 * cs0 * Real.log q⁻¹)) :=
    (measurableSet_Jn m).inter (measurableSet_Ghat m _)
  have hfin : (mu p (Ev m ∩ Gp m)).toReal ≤ (mu p (Jn m ∩ Ghat m (2 * cs0 * Real.log q⁻¹))).toReal := by
    rw [← measure_tr_eq p ((m : ℤ) + 1) hmeas]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono htr)
  rw [prob_Ev] at hgood'
  exact hgood'.trans hfin

end PS
end GMS
