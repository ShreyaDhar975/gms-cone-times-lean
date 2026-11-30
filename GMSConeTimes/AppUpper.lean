import GMSConeTimes.AppFPos
import GMSConeTimes.UpperReg

/-!
# Appendix A: the analogue of Lemma `prop-upper-regularity-subsequence`

`GhatO m C = {sup_{j ∈ [1,m]} |X(1,j)| ≤ C√m}`. **`upper_regB`**: there is `N₀` such that for
`N ≥ N₀` there is `c(N) > 0` with: for `q ∈ (0, 1/2)` and `n ≥ 1` some `m ∈ [n, Nn]` has
`P(GhatO m (c log q⁻¹) | I > m) ≥ 1 − q`.

Proof as for `upper_reg`, reading backward: decompose `{∃ i ∈ [n,Nn], X(−i,−1)` order-free`}`
(`F_posB`) by the last such `i = m`; Sheffield's `wordlength` (translated: suffixes of `X(−M,−1)`
are bounded through `prop-reverse-length`) bounds long windows; a pigeonhole gives `m`, and the
dual length inequality `|𝓡(u)| ≤ |𝓡(uv)| + |𝓡(v)|` (`length_reduce_le'`) and translation move the
estimate to the prefixes of `X(1,m)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {p : unitInterval}

lemma length_burgers (l : List Burger) : l.length = l.count .H + l.count .C := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [List.count_cons, ih] <;> omega

lemma length_fold_ge (os : List Demand) : ∀ s : Reduced,
    s.length ≤ (os.foldl Reduced.fill s).length + os.length := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.length_cons]
    have hih := ih (s.fill o)
    suffices h : s.length ≤ (s.fill o).length + 1 by omega
    rcases XA.fill_cases s o with ⟨y, -, hord, hc⟩ | ⟨-, hord, hb⟩
    · simp only [Reduced.length, hord]
      have h1 := hc .H
      have h2 := hc .C
      have e1 := length_burgers s.burgers
      have e2 := length_burgers (s.fill o).burgers
      simp only [cB] at h1 h2
      rcases burger_cases y with rfl | rfl <;> simp at h1 h2 <;> omega
    · simp only [Reduced.length, hord, hb, List.length_append]; omega

/-- `|𝓡(u)| ≤ |𝓡(uv)| + |𝓡(v)|`. -/
theorem length_reduce_le' (u v : List Sym) :
    (reduce u).length ≤ (reduce (u ++ v)).length + (reduce v).length := by
  rw [reduce_uv]
  have := length_fold_ge (reduce v).orders (reduce u)
  simp only [Reduced.length, List.length_append] at this ⊢
  omega

/-- `Ĝ_m(C)` for prefixes. -/
def GhatO (m : ℕ) (C : ℝ) : Set Seq :=
  {X | ∀ j ∈ Finset.Icc 1 m, ((window X 1 (j : ℤ)).length : ℝ) ≤ C * √(m : ℝ)}

lemma measurableSet_GhatO (m : ℕ) (C : ℝ) : MeasurableSet (GhatO m C) := by
  have : GhatO m C = ⋂ j ∈ Finset.Icc 1 m,
      {X : Seq | ((window X 1 (j : ℤ)).length : ℝ) ≤ C * √(m : ℝ)} := by ext X; simp [GhatO]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => (depOn_window (a := 1) (b := (j : ℤ))
    (fun r => (r.length : ℝ) ≤ C * √(m : ℝ))).measurableSet

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-upper-regularity-subsequence`** (conditional on the imported results). -/
theorem upper_regB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∃ cs : ℝ, 0 < cs ∧ ∀ q : ℝ, 0 < q → q < 1 / 2 → ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, n ≤ m ∧ m ≤ N * n ∧
        (1 - q) * (mu p (JnO m)).toReal ≤
          (mu p (JnO m ∩ GhatO m (cs * Real.log q⁻¹))).toReal := by
  obtain ⟨b, hb, N0, hFpos⟩ := F_posB Shi Shi2 Sup MU MC B hB hind p hp0 hp
  obtain ⟨C1, C2, hC1, hC2, hwl⟩ := Sheffield.wordlength p
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set ℓ := |Real.log (C1 / b)|
  set cs0 := 2 * √(N : ℝ) / C2 * (1 + ℓ / Real.log 2)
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
  have htail : C1 * Real.exp (-C2 * (C / (2 * √(N : ℝ)))) ≤ q * b := by
    have e1 : C2 * (C / (2 * √(N : ℝ))) = (1 + ℓ / Real.log 2) * Real.log q⁻¹ := by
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
    have hX : Real.log (C1 / (q * b)) ≤ C2 * (C / (2 * √(N : ℝ))) := by rw [e1, ← h2]; exact h1
    have h4 : Real.exp (-(C2 * (C / (2 * √(N : ℝ))))) ≤ Real.exp (-Real.log (C1 / (q * b))) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h4
    rw [neg_mul]
    calc C1 * Real.exp (-(C2 * (C / (2 * √(N : ℝ))))) ≤ C1 * (q * b / C1) :=
          mul_le_mul_of_nonneg_left h4 hC1.le
      _ = q * b := by field_simp
  set M := N * n
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnM : n ≤ M := Nat.le_mul_of_pos_left n (by omega)
  set A : Set Seq := {X | ∃ i : ℕ, n ≤ i ∧ i ≤ M ∧ (window X (-(i : ℤ)) (-1)).orders = []}
  have hA : b ≤ (mu p A).toReal := hFpos N (le_of_max_le_left hN) n
  set R : ℕ → Set Seq := fun m =>
    {X | ∀ i ∈ Finset.Icc (m + 1) M, (window X (-(i : ℤ)) (-(m : ℤ) - 1)).orders ≠ []}
  have hRdep : ∀ m : ℕ, DepOn (Finset.Icc (-(M : ℤ)) (-(m : ℤ) - 1)) (R m) := by
    intro m X X' h
    simp only [R, Set.mem_ofPred_eq]
    have hw : ∀ i ∈ Finset.Icc (m + 1) M,
        window X (-(i : ℤ)) (-(m : ℤ) - 1) = window X' (-(i : ℤ)) (-(m : ℤ) - 1) :=
      fun i hi => window_eq_of_agree fun k hk => h k (by
        simp only [Finset.mem_Icc] at hi hk ⊢; omega)
    exact ⟨fun H i hi => hw i hi ▸ H i hi, fun H i hi => (hw i hi).symm ▸ H i hi⟩
  set T : ℕ → Set Seq := fun m => EvO m ∩ R m
  set Gp : ℕ → Set Seq := fun m =>
    {X | ∀ i ∈ Finset.Icc 1 m, ((window X (-(i : ℤ)) (-1)).length : ℝ) ≤ C * √(m : ℝ)}
  have hGpdep : ∀ m : ℕ, DepOn (Finset.Icc (-(m : ℤ)) (-1)) (Gp m) := by
    intro m X X' h
    simp only [Gp, Set.mem_ofPred_eq]
    have hw : ∀ i ∈ Finset.Icc 1 m, window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) :=
      fun i hi => window_eq_of_agree fun k hk => h k (by
        simp only [Finset.mem_Icc] at hi hk ⊢; omega)
    exact ⟨fun H i hi => hw i hi ▸ H i hi, fun H i hi => (hw i hi).symm ▸ H i hi⟩
  have hEvdep : ∀ m : ℕ, DepOn (Finset.Icc (-(m : ℤ)) (-1)) (EvO m) := fun m =>
    depOn_window (a := -(m : ℤ)) (b := -1) (fun r => r.orders = [])
  have hTm : ∀ m, MeasurableSet (T m) := fun m =>
    (measurableSet_EvO m).inter (hRdep m).measurableSet
  have hGm : ∀ m, MeasurableSet (Gp m) := fun m => (hGpdep m).measurableSet
  have hcomp : ∀ (X : Seq) (m i : ℕ), m < i → (window X (-(m : ℤ)) (-1)).orders = [] →
      (window X (-(i : ℤ)) (-1)).orders = (window X (-(i : ℤ)) (-(m : ℤ) - 1)).orders := by
    intro X m i hmi h0
    unfold window
    rw [Sheffield.Proved.segment_append X (-(i : ℤ)) (-(m : ℤ) - 1) (-1) (by omega) (by omega),
      reduce_uv]
    simp only
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
    unfold window at h0
    rw [h0]; rfl
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc n M)) T := by
    intro m hm m' hm' hne
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    simp only [Finset.coe_Icc, Set.mem_Icc] at hm hm'
    rcases lt_or_gt_of_ne hne with h | h
    · exact hX.2 m' (Finset.mem_Icc.2 ⟨by omega, hm'.2⟩)
        (by rw [← hcomp X m m' h hX.1]; exact hX'.1)
    · exact hX'.2 m (Finset.mem_Icc.2 ⟨by omega, hm.2⟩)
        (by rw [← hcomp X m' m h hX'.1]; exact hX.1)
  have hcov : A = ⋃ m ∈ Finset.Icc n M, T m := by
    ext X
    simp only [A, T, R, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, EvO, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi1, hi2, hi3⟩
      set F := (Finset.Icc n M).filter (fun j : ℕ => (window X (-(j : ℤ)) (-1)).orders = [])
      have hF : F.Nonempty := ⟨i, by simp only [F, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, hi2⟩, hi3⟩⟩
      set m := F.max' hF
      have hm : (n ≤ m ∧ m ≤ M) ∧ (window X (-(m : ℤ)) (-1)).orders = [] := by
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
  -- the bad part: long suffixes, via translation to prefixes of `X(1, M)`
  set BadF : Set Seq := {X | ∃ i ∈ Finset.Icc 1 M,
    C / (2 * √(N : ℝ)) * √(M : ℝ) < ((window X 1 i).length : ℝ)}
  set Bad : Set Seq := {X | ∃ i ∈ Finset.Icc 1 M, C / √(N : ℝ) * √(M : ℝ) <
    ((window X (-(i : ℤ)) (-1)).length : ℝ)}
  have hBadFm : MeasurableSet BadF := by
    have : BadF = ⋃ i ∈ Finset.Icc 1 M, {X : Seq | C / (2 * √(N : ℝ)) * √(M : ℝ) <
        ((window X 1 i).length : ℝ)} := by ext X; simp [BadF]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun i _ => (depOn_window (a := 1) (b := (i : ℤ))
      (fun r => C / (2 * √(N : ℝ)) * √(M : ℝ) < (r.length : ℝ))).measurableSet
  have hBadF : (mu p BadF).toReal ≤ q * b := by
    have := hwl (C / (2 * √(N : ℝ))) (by positivity) M hM1
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this.trans htail
  have hsufl : ∀ (Y : Seq) (i : ℕ), 1 ≤ i → i ≤ M →
      (window Y ((M : ℤ) + 1 - i) M).length ≤ (window Y 1 M).length +
        (window Y 1 ((M : ℤ) - i)).length := by
    intro Y i hi1 hi2
    rcases eq_or_lt_of_le hi2 with heq | hlt
    · rw [heq, show ((M : ℤ) + 1 - M) = 1 by ring, show (M : ℤ) - M = 0 by ring,
        PS.window_empty Y (show (0 : ℤ) < 1 by norm_num)]
      simp [Reduced.length, Reduced.empty]
    · have := reverse_length Y M (M + 1 - i) (by omega) (by omega)
      have e : ((M + 1 - i : ℕ) : ℤ) = (M : ℤ) + 1 - i := by omega
      rw [e] at this
      rw [show ((M : ℤ) - i) = (M : ℤ) + 1 - i - 1 by ring]
      exact this
  have hsub : Bad ⊆ {X | tr (-(M : ℤ) - 1) X ∈ BadF} := by
    intro X hX
    obtain ⟨i, hi, hlen⟩ := hX
    simp only [Finset.mem_Icc] at hi
    by_contra hno
    simp only [BadF, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hno
    set Y := tr (-(M : ℤ) - 1) X
    have hw : window X (-(i : ℤ)) (-1) = window Y ((M : ℤ) + 1 - i) M := by
      simp only [Y, window_tr]; congr 1 <;> ring
    have h1 := hno M (Finset.mem_Icc.2 ⟨hM1, le_rfl⟩)
    have h2 : ((window Y 1 ((M : ℤ) - i)).length : ℝ) ≤ C / (2 * √(N : ℝ)) * √(M : ℝ) := by
      rcases Nat.eq_zero_or_pos (M - i) with h0 | hpos
      · rw [show ((M : ℤ) - i) = 0 by omega, PS.window_empty Y (show (0 : ℤ) < 1 by norm_num)]
        simp only [Reduced.length, Reduced.empty, List.length_nil, add_zero, Nat.cast_zero]
        positivity
      · have := hno (M - i) (Finset.mem_Icc.2 ⟨hpos, by omega⟩)
        rwa [show ((M - i : ℕ) : ℤ) = (M : ℤ) - i by push_cast [Nat.cast_sub hi.2]; ring] at this
    have h3 := hsufl Y i hi.1 hi.2
    have h3' : ((window Y ((M : ℤ) + 1 - i) M).length : ℝ) ≤ (window Y 1 M).length +
        (window Y 1 ((M : ℤ) - i)).length := by exact_mod_cast h3
    rw [hw] at hlen
    have : 2 * (C / (2 * √(N : ℝ)) * √(M : ℝ)) = C / √(N : ℝ) * √(M : ℝ) := by
      field_simp
    linarith
  have hBad : (mu p Bad).toReal ≤ q * b := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) ?_
    rw [measure_tr_eq p _ hBadFm]
    exact hBadF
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
  have hdisjm : Disjoint (Finset.Icc (-(m : ℤ)) (-1)) (Finset.Icc (-(M : ℤ)) (-(m : ℤ) - 1)) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy; omega
  have hT1 : mu p (T m) = mu p (EvO m) * mu p (R m) := indep_inter p hdisjm (hEvdep m) (hRdep m)
  have hT2 : mu p (T m ∩ Gp m) = mu p (EvO m ∩ Gp m) * mu p (R m) := by
    have : T m ∩ Gp m = (EvO m ∩ Gp m) ∩ R m := by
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
  have hgood' : (1 - q) * (mu p (EvO m)).toReal ≤ (mu p (EvO m ∩ Gp m)).toReal := by
    have := hgood
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hR
  -- translation to the window `X(1, m)`
  have htr : EvO m ∩ Gp m ⊆ {X | tr (-(m : ℤ) - 1) X ∈ JnO m ∩ GhatO m (2 * cs0 * Real.log q⁻¹)} := by
    rintro X ⟨hE, hG⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, JnO, GhatO, window_tr]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring, show (m : ℤ) + (-(m : ℤ) - 1) = -1 by ring]
      exact hE
    · simp only [Finset.mem_Icc] at hj
      rw [show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring]
      have hC2 : 2 * cs0 * Real.log q⁻¹ * √(m : ℝ) = C * √(m : ℝ) + C * √(m : ℝ) := by
        simp only [C]; ring
      rw [hC2]
      have hGm' := hG m (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      have hseg : Sheffield.segment X (-(m : ℤ)) (-1) = Sheffield.segment X (-(m : ℤ))
          ((j : ℤ) + (-(m : ℤ) - 1)) ++ Sheffield.segment X ((j : ℤ) - m) (-1) := by
        have := Sheffield.Proved.segment_append X (-(m : ℤ)) ((j : ℤ) + (-(m : ℤ) - 1)) (-1)
          (by omega) (by omega)
        rw [this]; congr 2; ring
      have hl := length_reduce_le' (Sheffield.segment X (-(m : ℤ)) ((j : ℤ) + (-(m : ℤ) - 1)))
        (Sheffield.segment X ((j : ℤ) - m) (-1))
      rw [← hseg] at hl
      have hv : ((window X ((j : ℤ) - m) (-1)).length : ℝ) ≤ C * √(m : ℝ) := by
        rcases eq_or_lt_of_le hj.2 with heq | hlt
        · subst heq
          rw [show (j : ℤ) - j = 0 by ring, PS.window_empty X (show (-1 : ℤ) < 0 by norm_num)]
          simp only [Reduced.length, Reduced.empty, List.length_nil, add_zero, Nat.cast_zero]
          positivity
        · have := hG (m - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          rwa [show (-((m - j : ℕ) : ℤ)) = (j : ℤ) - m by push_cast [Nat.cast_sub hlt.le]; ring,
            show C * √((m : ℝ)) = C * √(m : ℝ) from rfl] at this
      have hl' : ((window X (-(m : ℤ)) ((j : ℤ) + (-(m : ℤ) - 1))).length : ℝ) ≤
          (window X (-(m : ℤ)) (-1)).length + (window X ((j : ℤ) - m) (-1)).length := by
        exact_mod_cast hl
      linarith
  have hmeas : MeasurableSet (JnO m ∩ GhatO m (2 * cs0 * Real.log q⁻¹)) :=
    (measurableSet_JnO m).inter (measurableSet_GhatO m _)
  have hfin : (mu p (EvO m ∩ Gp m)).toReal ≤
      (mu p (JnO m ∩ GhatO m (2 * cs0 * Real.log q⁻¹))).toReal := by
    rw [← measure_tr_eq p (-(m : ℤ) - 1) hmeas]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono htr)
  rw [prob_EvO] at hgood'
  exact hgood'.trans hfin

end AO
end GMS
