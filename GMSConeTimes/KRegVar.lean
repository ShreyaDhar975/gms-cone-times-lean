import GMSConeTimes.FewFOpt

/-!
# **Corollary `prop-K-reg-var`**

`K^F`, the smallest `i ∈ ℕ` for which `X(1,i)` contains a flexible order, is regularly varying with
exponent `1 − μ`.

**Imported hypothesis `Imported.RenewalTauberian`** (Karamata's Tauberian theorem for renewal
sequences; e.g. Bingham–Goldie–Teugels, *Regular Variation*, Thms 1.7.1–1.7.2 and §8.6, or
Feller, vol. II, §XIV.3). If `U ≥ 0` is regularly varying with index `−μ`, `μ ∈ (0,1)`, `V` is
nonincreasing and `Σ_{i≤N} U_i V_{N−i} = 1` for all `N`, then `V` is regularly varying with index
`μ − 1`. (Generating functions: `Û(s) V̂(s) = (1−s)^{−1}`; the Abelian theorem for `U` and the
Tauberian theorem for the monotone `V`.) The paper instead uses the converse of the
Dynkin–Lamperti theorem; the content is the same.

Route: `F`-indices (`LateF.lean`) form a renewal sequence; `{K^F > j}` is "no `F`-index `< j`"
(`cF_window_eq`); the last-renewal identity is exact (`renewal_identity_F`); and
`P(F`-index at `k) = κ P(J > k)` is regularly varying with index `−μ` (`prop-J-reg-var`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

noncomputable section

namespace GMS

namespace Imported

/-- Karamata's Tauberian theorem for renewal sequences (see the module docstring). -/
def RenewalTauberian : Prop :=
  ∀ (U V : ℕ → ℝ) (μ : ℝ), 0 < μ → μ < 1 → (∀ k, 0 < U k) →
    (∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => U ⌊c * a⌋₊ / U ⌊a⌋₊) atTop (𝓝 (c ^ (-μ)))) →
    Antitone V → (∀ j, 0 ≤ V j) →
    (∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), U i * V (N - i) = 1) →
    ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => V ⌊c * a⌋₊ / V ⌊a⌋₊) atTop (𝓝 (c ^ (μ - 1)))

end Imported

namespace PS

open XA FS KR Sheffield.Proved.IS

lemma cF_step (r : Reduced) (x : Sym) :
    cF (Reduced.step r x) = cF r + (if r.burgers = [] ∧ x = .flex then 1 else 0) := by
  cases x with
  | burger b => simp [Reduced.step, cF]
  | order b =>
    simp only [reduceCtorEq, and_false, ite_false, add_zero]
    show cF (r.fill (.ord b)) = cF r
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp [cF]
  | flex =>
    simp only [and_true]
    show cF (r.fill .flex) = cF r + _
    rcases fill_cases r .flex with ⟨hf, hnone⟩ | ⟨s', hf⟩
    · have hnil : r.burgers = [] := by
        by_contra hne; exact extractLast_flex_ne_none _ hne hnone
      rw [hf]; simp [cF, hnil]
    · have hne : r.burgers ≠ [] := by
        intro h0
        unfold Reduced.fill at hf
        rw [h0] at hf
        simp [extractLast] at hf
      rw [hf]; simp [cF, hne]

open scoped Classical in
lemma cF_window_eq (X : Seq) (j : ℕ) :
    cF (window X 1 j) = ((Finset.range j).filter (fun k => X ∈ Ft k)).card := by
  classical
  induction j with
  | zero => rw [window_empty X (by norm_num)]; rfl
  | succ j ih =>
    have h := window_succ X j
    rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring, h, cF_step, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hF : X ∈ Ft j
    · have : (window X 1 j).burgers = [] ∧ X ((j : ℤ) + 1) = .flex := hF
      rw [if_pos hF, if_pos this, Finset.card_insert_of_notMem (by simp)]
    · have : ¬ ((window X 1 j).burgers = [] ∧ X ((j : ℤ) + 1) = .flex) := hF
      rw [if_neg hF, if_neg this, add_zero]

/-- `{K^F > j}`: `X(1,j)` contains no flexible order. -/
def KFe (j : ℕ) : Set Seq := {X | cF (window X 1 j) = 0}

lemma KFe_eq (j : ℕ) : KFe j = {X | ∀ k < j, X ∉ Ft k} := by
  classical
  ext X
  have := cF_window_eq X j
  simp only [KFe, Set.mem_ofPred_eq, this, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_range]

lemma depOn_KFe (j : ℕ) : DepOn (Finset.Icc 1 (j : ℤ)) (KFe j) :=
  depOn_window (fun r => cF r = 0)

lemma KFe_anti : Antitone KFe := fun a b hab X hX => by
  rw [KFe_eq] at hX ⊢
  exact fun k hk => hX k (by omega)

variable (p : unitInterval)

lemma measure_Ft_KFe (k j : ℕ) :
    mu p (Ft k ∩ shf (k + 1) ⁻¹' KFe j) = mu p (Ft k) * mu p (KFe j) := by
  have hdep : DepOn (Finset.Icc ((k : ℤ) + 2) ((k : ℤ) + j + 1)) (shf (k + 1) ⁻¹' KFe j) :=
    depOn_translate (depOn_KFe j) ((k + 1 : ℕ) : ℤ) (fun n hn => by
      simp only [Finset.mem_Icc] at hn ⊢; push_cast; omega)
  rw [indep_inter p ?_ (depOn_Ft k) hdep]
  · congr 1
    exact (RW.mp_translate p ((k + 1 : ℕ) : ℤ)).measure_preimage
      (depOn_KFe j).measurableSet.nullMeasurableSet
  · refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy; omega

/-- The exact last-renewal identity for `F`-indices. -/
theorem renewal_identity_F (N : ℕ) :
    (mu p (KFe N)).toReal +
      ∑ k ∈ Finset.range N, (mu p (Ft k)).toReal * (mu p (KFe (N - k - 1))).toReal = 1 := by
  classical
  set A : ℕ → Set Seq := fun k => Ft k ∩ shf (k + 1) ⁻¹' KFe (N - k - 1)
  have hcov : KFe N ∪ (⋃ k ∈ Finset.range N, A k) = Set.univ := by
    refine Set.eq_univ_of_forall fun X => ?_
    by_cases h : X ∈ KFe N
    · exact Or.inl h
    right
    rw [KFe_eq] at h
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨k0, hk0, hXk0⟩ := h
    set K := Nat.findGreatest (fun k => X ∈ Ft k) (N - 1)
    have hK : X ∈ Ft K := Nat.findGreatest_spec (P := fun k => X ∈ Ft k) (by omega) hXk0
    have hKN : K ≤ N - 1 := Nat.findGreatest_le _
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨K, by omega, hK, ?_⟩
    show shf (K + 1) X ∈ KFe (N - K - 1)
    rw [KFe_eq]
    intro j hj hj'
    rw [← Ft_shift_iff hK] at hj'
    exact Nat.findGreatest_is_greatest (P := fun k => X ∈ Ft k) (n := N - 1) (by omega)
      (by omega) hj'
  have hdisjA : Set.PairwiseDisjoint (↑(Finset.range N)) A := by
    intro k hk k' hk' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have hB : shf (k + 1) X ∈ KFe (N - k - 1) := hX.2
      rw [KFe_eq] at hB
      have := hB (k' - k - 1) (by omega)
      rw [← Ft_shift_iff hX.1, show k + 1 + (k' - k - 1) = k' by omega] at this
      exact this hX'.1
    · have hB : shf (k' + 1) X ∈ KFe (N - k' - 1) := hX'.2
      rw [KFe_eq] at hB
      have := hB (k - k' - 1) (by omega)
      rw [← Ft_shift_iff hX'.1, show k' + 1 + (k - k' - 1) = k by omega] at this
      exact this hX.1
  have hdisj : Disjoint (KFe N) (⋃ k ∈ Finset.range N, A k) := by
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hX'
    obtain ⟨k, hk, hXk, -⟩ := hX'
    rw [KFe_eq] at hX
    exact hX k hk hXk
  have hmA : ∀ k ∈ Finset.range N, MeasurableSet (A k) := fun k _ =>
    (depOn_Ft k).measurableSet.inter ((depOn_KFe _).measurableSet.preimage
      (RW.mp_translate p ((k + 1 : ℕ) : ℤ)).measurable)
  have hmU : MeasurableSet (⋃ k ∈ Finset.range N, A k) := Finset.measurableSet_biUnion _ hmA
  have h1 := measureReal_union (μ := mu p) hdisj hmU (measure_ne_top _ _) (measure_ne_top _ _)
  rw [hcov, probReal_univ, measureReal_biUnion_finset hdisjA hmA] at h1
  rw [h1]
  simp only [A, measureReal_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [measure_Ft_KFe, ENNReal.toReal_mul]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Corollary `prop-K-reg-var`** (conditional on the imported results, including
`Imported.RenewalTauberian`): `P(K^F > ca)/P(K^F > a) → c^{−(1−μ)}`. -/
theorem K_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun a : ℝ => (mu p (KFe ⌊c * a⌋₊)).toReal / (mu p (KFe ⌊a⌋₊)).toReal) atTop
      (𝓝 (c ^ (-(1 - coneMu p)))) := by
  have hκ := kappa_pos p hp0
  set κ := (mu p {X : Seq | X 1 = .flex}).toReal
  set w : ℕ → ℝ := fun k => (mu p (Jn k)).toReal
  have hwpos1 : ∀ k, 1 ≤ k → 0 < w k := fun k hk => by
    have := Jp_pos Shi Shi2 B hB hind p hp0 hp k hk
    rwa [Jp_prob] at this
  have hw : Antitone w := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Jn_sub_Jm hab))
  have hwpos : ∀ k, 0 < w k := fun k => by
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · rw [h0]; exact (hwpos1 1 le_rfl).trans_le (hw (Nat.zero_le 1))
    · exact hwpos1 k hk
  set U : ℕ → ℝ := fun i => if i = 0 then 1 else κ * w (i - 1)
  set V : ℕ → ℝ := fun j => (mu p (KFe j)).toReal
  have hUpos : ∀ i, 0 < U i := fun i => by
    simp only [U]; split_ifs
    · exact one_pos
    · exact mul_pos hκ (hwpos _)
  have hUrv : ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => U ⌊c * a⌋₊ / U ⌊a⌋₊) atTop
      (𝓝 (c ^ (-coneMu p))) := by
    intro c hc
    have hn : Tendsto (fun a : ℝ => ⌊a⌋₊ - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop
    have hL : Tendsto (fun a : ℝ => ((⌊c * a⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) / ((⌊a⌋₊ - 1 : ℕ) : ℝ)) atTop
        (𝓝 (c - 1)) := by
      have t1 := tendsto_nat_floor_mul_div_atTop (show 0 ≤ c by linarith)
      have t2 := tendsto_nat_floor_div_atTop (R := ℝ)
      have t3 := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have t4 := (t1.sub t2).div (t2.sub t3) (by norm_num)
      rw [sub_zero, div_one] at t4
      refine t4.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with a ha
      have ha0 : 0 < a := by linarith
      have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
      have hfl1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
      rw [Nat.cast_sub hfl, Nat.cast_sub hfl1]
      simp only [Pi.div_apply]
      field_simp
      norm_num
    refine (J_ratio_limit Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp c hc atTop _ _ hn
      hL).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with a ha
    have ha0 : 0 < a := by linarith
    have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hfl1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
    simp only [U, show ⌊c * a⌋₊ ≠ 0 by omega, show ⌊a⌋₊ ≠ 0 by omega, ite_false]
    rw [mul_div_mul_left _ _ hκ.ne', show ⌊a⌋₊ - 1 + (⌊c * a⌋₊ - ⌊a⌋₊) = ⌊c * a⌋₊ - 1 by omega]
  have hV : Antitone V := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (KFe_anti hab))
  have hV0 : ∀ j, 0 ≤ V j := fun j => ENNReal.toReal_nonneg
  have hid : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), U i * V (N - i) = 1 := fun N => by
    rw [Finset.sum_range_succ']
    have := renewal_identity_F p N
    simp only [U, V, ite_true, one_mul, Nat.sub_zero, add_eq_zero, one_ne_zero, and_false,
      ite_false, Nat.add_sub_cancel]
    rw [add_comm] at this
    convert this using 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [measure_Ft p k, show N - (k + 1) = N - k - 1 by omega]
  have := RT U V (coneMu p) (coneMu_pos hp0) (coneMu_lt_one hp0) hUpos hUrv hV hV0 hid c hc
  rwa [show coneMu p - 1 = -(1 - coneMu p) by ring] at this

end PS
end GMS
