import GMSConeTimes.RVMain

/-!
# **Proposition `prop-late-F`** (macroscopic `F`-excursions)

For `δ > 0`, `E_n(δ)` is the event that some `i ∈ [⌊δn⌋, n]` has `X_i = F` and `φ(i) ≤ 0`.
Since `X_i = F` consumes the most recent burger not yet consumed, `φ(i) ≤ 0` holds iff the reduced
word `X(1, i−1)` contains no burgers; we use this description (`Eset`).
**Statement:** for every `η > 0` there is `δ₀ > 0` such that for `δ ∈ (0, δ₀]`,
`P(E_n(δ)) ≥ 1 − η` for all large `n`; i.e. `lim_{δ→0} liminf_n P(E_n(δ)) = 1`.

**Route (differs from the paper; no Dynkin–Lamperti theorem is needed).** Call `k ≥ 0` an
`F`-index if `X(1,k)` has no burgers and `X_{k+1} = F` (`Ft k`). After an `F`-index `k` the word
`X(1,k+1)` is burger-free, so later `F`-indices are those of the shifted word (`Ft_shift_iff`):
the `F`-indices form a renewal sequence. With `u_k = P(Ft k) = κ P(J > k)` and
`v_N = P(no F-index ≤ N)`:
* last-renewal decomposition: `P(no F-index in [b, n−1]) ≤ v_{n−1} + Σ_{k<b} u_k v_{n−k−2}`;
* disjointness of the last renewal: `v_M Σ_{k≤M} u_k ≤ 1`;
hence `P(E_n(δ)ᶜ) ≤ 1/U(n−1) + U(δn)/U(n/2)`, `U(m) = Σ_{k≤m} u_k`. By Proposition
`prop-J-reg-var` (`μ < 1`), `U(m) ≤ C m u_m` and `U(2m) ≥ γ U(m)` with `γ > 1`, which makes both
terms small.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### `F`-indices -/

/-- `k` is an `F`-index: `X(1,k)` has no burgers and `X_{k+1} = F`. -/
def Ft (k : ℕ) : Set Seq := {X | (window X 1 k).burgers = [] ∧ X ((k : ℤ) + 1) = .flex}

/-- The shift `X ↦ X(· + c)`. -/
def shf (c : ℕ) (X : Seq) : Seq := fun n => X (n + c)

lemma step_flex_burgers {r : Reduced} (h : r.burgers = []) :
    (Reduced.step r .flex).burgers = [] := by
  simp [Reduced.step, Reduced.fill, h, extractLast]

lemma window_Ft {X : Seq} {k : ℕ} (hX : X ∈ Ft k) : (window X 1 ((k : ℤ) + 1)).burgers = [] := by
  rw [window_succ, hX.2]; exact step_flex_burgers hX.1

lemma Ft_window_shift {X : Seq} {k : ℕ} (hX : X ∈ Ft k) (j : ℕ) :
    (window X 1 ((k + 1 + j : ℕ) : ℤ)).burgers = (window (shf (k + 1) X) 1 j).burgers := by
  have hseg := Sheffield.Proved.segment_append X 1 ((k : ℤ) + 1) ((k + 1 + j : ℕ) : ℤ)
    (by omega) (by push_cast; omega)
  have hu : (reduce (Sheffield.segment X 1 ((k : ℤ) + 1))).burgers = [] := window_Ft hX
  have e1 : window X 1 ((k + 1 + j : ℕ) : ℤ) = reduce (Sheffield.segment X 1 ((k : ℤ) + 1) ++
      Sheffield.segment X ((k : ℤ) + 1 + 1) ((k + 1 + j : ℕ) : ℤ)) := by
    unfold window; rw [hseg]
  rw [e1, reduce_append_noBurgers hu]
  unfold window shf
  rw [segment_shift]
  congr 2 <;> push_cast <;> ring

lemma Ft_shift_iff {X : Seq} {k : ℕ} (hX : X ∈ Ft k) (j : ℕ) :
    X ∈ Ft (k + 1 + j) ↔ shf (k + 1) X ∈ Ft j := by
  simp only [Ft, Set.mem_ofPred_eq]
  rw [Ft_window_shift hX j]
  have e : shf (k + 1) X ((j : ℤ) + 1) = X (((k + 1 + j : ℕ) : ℤ) + 1) := by
    simp only [shf]; congr 1; push_cast; ring
  rw [e]

lemma mem_BadN_iff {X : Seq} {N : ℕ} : X ∈ BadN N ↔ ∀ k ≤ N, X ∉ Ft k := by
  simp only [BadN, Ft, Set.mem_ofPred_eq, not_and]

lemma depOn_Ft (k : ℕ) : DepOn (Finset.Icc 1 ((k : ℤ) + 1)) (Ft k) := by
  intro X X' h
  simp only [Ft, Set.mem_ofPred_eq]
  rw [window_congr (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)),
    h ((k : ℤ) + 1) (by simp only [Finset.mem_Icc]; omega)]

lemma depOn_shf_BadN (k M : ℕ) :
    DepOn (Finset.Icc ((k : ℤ) + 2) ((k : ℤ) + M + 2)) (shf (k + 1) ⁻¹' BadN M) :=
  depOn_translate (depOn_BadN M) ((k + 1 : ℕ) : ℤ) (fun n hn => by
    simp only [Finset.mem_Icc] at hn ⊢; push_cast; omega)

variable (p : unitInterval)

lemma measure_Ft_inter (k M : ℕ) :
    mu p (Ft k ∩ shf (k + 1) ⁻¹' BadN M) = mu p (Ft k) * mu p (BadN M) := by
  rw [indep_inter p ?_ (depOn_Ft k) (depOn_shf_BadN k M)]
  · congr 1
    exact (RW.mp_translate p ((k + 1 : ℕ) : ℤ)).measure_preimage
      (measurableSet_BadN M).nullMeasurableSet
  · refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy; omega

/-- `P(Ft k) = κ P(J > k)` with `κ = P(X_1 = F)`. -/
lemma measure_Ft (k : ℕ) :
    (mu p (Ft k)).toReal = (mu p {X : Seq | X 1 = .flex}).toReal * (mu p (Jn k)).toReal := by
  have hA : DepOn (Finset.Icc 1 (k : ℤ)) {X : Seq | (window X 1 k).burgers = []} :=
    depOn_window (fun r => r.burgers = [])
  have hB : DepOn {(k : ℤ) + 1} {X : Seq | X ((k : ℤ) + 1) = .flex} := fun X X' h => by
    simp only [Set.mem_ofPred_eq]; rw [h _ (Finset.mem_singleton_self _)]
  have hi := indep_inter p (Finset.disjoint_left.2 fun x hx hy => by
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega) hA hB
  have e1 : Ft k = {X : Seq | (window X 1 k).burgers = []} ∩ {X | X ((k : ℤ) + 1) = .flex} := rfl
  have e2 : mu p {X : Seq | X ((k : ℤ) + 1) = .flex} = mu p {X : Seq | X 1 = .flex} := by
    have hm : MeasurableSet {X : Seq | X 1 = .flex} := measurableSet_coord {Sym.flex}
    have := (RW.mp_translate p (k : ℤ)).measure_preimage hm.nullMeasurableSet
    rw [← this]
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [add_comm]
  have e3 : mu p {X : Seq | (window X 1 k).burgers = []} = mu p (Jn k) :=
    (measure_window_back p (fun r => r.burgers = []) k).symm
  rw [e1, hi, e2, e3, ENNReal.toReal_mul, mul_comm]

lemma kappa_pos (hp : 0 < (p : ℝ)) : 0 < (mu p {X : Seq | X 1 = .flex}).toReal := by
  have h := measure_flex_ne p hp
  have hc : {X : Seq | X 1 = .flex} = {X : Seq | X 1 ≠ .flex}ᶜ := by ext X; simp
  have hm : MeasurableSet {X : Seq | X 1 ≠ .flex} := measurableSet_coord {s | s ≠ .flex}
  rw [hc, measure_compl hm (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-! ### The two renewal inequalities -/

/-- No `F`-index in `[b, n−1]`. -/
def Gno (n b : ℕ) : Set Seq := {X | ∀ k, b ≤ k → k + 1 ≤ n → X ∉ Ft k}

lemma Gno_subset {n b : ℕ} (hb : b + 1 ≤ n) :
    Gno n b ⊆ BadN (n - 1) ∪ ⋃ k ∈ Finset.range b, (Ft k ∩ shf (k + 1) ⁻¹' BadN (n - k - 2)) := by
  classical
  intro X hX
  by_cases hB : X ∈ BadN (n - 1)
  · exact Or.inl hB
  right
  rw [mem_BadN_iff] at hB
  push Not at hB
  obtain ⟨k0, hk0, hXk0⟩ := hB
  set K := Nat.findGreatest (fun k => X ∈ Ft k) (n - 1)
  have hK : X ∈ Ft K := Nat.findGreatest_spec (P := fun k => X ∈ Ft k) hk0 hXk0
  have hKle : K ≤ n - 1 := Nat.findGreatest_le _
  have hKb : K < b := by
    by_contra h
    exact hX K (by omega) (by omega) hK
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨K, hKb, hK, ?_⟩
  show shf (K + 1) X ∈ BadN (n - K - 2)
  rw [mem_BadN_iff]
  intro j hj hj'
  rw [← Ft_shift_iff hK] at hj'
  exact Nat.findGreatest_is_greatest (P := fun k => X ∈ Ft k) (n := n - 1) (by omega) (by omega) hj'

lemma measure_Gno_le {n b : ℕ} (hb : b + 1 ≤ n) :
    (mu p (Gno n b)).toReal ≤ (mu p (BadN (n - 1))).toReal +
      ∑ k ∈ Finset.range b, (mu p (Ft k)).toReal * (mu p (BadN (n - k - 2))).toReal := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Gno_subset hb))).trans ?_
  have h1 := measureReal_union_le (μ := mu p) (BadN (n - 1))
    (⋃ k ∈ Finset.range b, (Ft k ∩ shf (k + 1) ⁻¹' BadN (n - k - 2)))
  have h2 := measureReal_biUnion_finset_le (μ := mu p) (Finset.range b)
    (fun k => Ft k ∩ shf (k + 1) ⁻¹' BadN (n - k - 2))
  simp only [measureReal_def] at h1 h2
  refine h1.trans (add_le_add_right (h2.trans_eq (Finset.sum_congr rfl fun k _ => ?_)) _)
  rw [measure_Ft_inter, ENNReal.toReal_mul]

lemma renewal_le_one (M : ℕ) :
    (mu p (BadN M)).toReal * ∑ k ∈ Finset.range (M + 1), (mu p (Ft k)).toReal ≤ 1 := by
  set A : ℕ → Set Seq := fun k => Ft k ∩ shf (k + 1) ⁻¹' BadN (M - k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1))) A := by
    intro k hk k' hk' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have hB := (mem_BadN_iff.1 hX.2) (k' - k - 1) (by omega)
      rw [← Ft_shift_iff hX.1, show k + 1 + (k' - k - 1) = k' by omega] at hB
      exact hB hX'.1
    · have hB := (mem_BadN_iff.1 hX'.2) (k - k' - 1) (by omega)
      rw [← Ft_shift_iff hX'.1, show k' + 1 + (k - k' - 1) = k by omega] at hB
      exact hB hX.1
  have hmeas : ∀ k ∈ Finset.range (M + 1), MeasurableSet (A k) := fun k _ =>
    (depOn_Ft k).measurableSet.inter (depOn_shf_BadN k _).measurableSet
  have hU := measureReal_biUnion_finset (μ := mu p) hdisj hmeas
  have h1 : (mu p).real (⋃ k ∈ Finset.range (M + 1), A k) ≤ 1 := measureReal_le_one
  rw [hU] at h1
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h1
  simp only [A, measureReal_def]
  rw [measure_Ft_inter, ENNReal.toReal_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (BadN_anti (Nat.sub_le M k)))

/-! ### Sums of a slowly decaying sequence -/

/-- `W(m) = Σ_{k ≤ m} w_k`. -/
def Wsum (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), w k

lemma Wsum_split (w : ℕ → ℝ) {h m : ℕ} (hhm : h ≤ m) :
    Wsum w m = Wsum w h + ∑ k ∈ Finset.Ico (h + 1) (m + 1), w k := by
  unfold Wsum
  rw [Finset.sum_range_add_sum_Ico _ (by omega : h + 1 ≤ m + 1)]

lemma Wsum_mono {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k) : Monotone (Wsum w) := by
  intro a b hab
  rw [Wsum_split w hab]
  have : 0 ≤ ∑ k ∈ Finset.Ico (a + 1) (b + 1), w k :=
    Finset.sum_nonneg fun k _ => (hpos k).le
  linarith

section analysis

variable {w : ℕ → ℝ} (hw : Antitone w) (hpos : ∀ k, 0 < w k) {ρ : ℝ} (hρ : ρ < 2)
  {M0 : ℕ} (hM0 : 1 ≤ M0) (hρw : ∀ m, M0 ≤ m → w m ≤ ρ * w (2 * m + 1))

include hw hpos hρ hM0 hρw

lemma hρ1 : 1 ≤ ρ := by
  have h := hρw M0 le_rfl
  have h2 : w (2 * M0 + 1) ≤ w M0 := hw (by omega)
  have h3 := hpos (2 * M0 + 1)
  by_contra hc
  push Not at hc
  nlinarith

/-- Karamata-type bound `W(m) ≤ C m w_m`. -/
lemma Wsum_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ m, M0 ≤ m → Wsum w m ≤ C * m * w m := by
  have hρ1' := hρ1 hw hpos hρ hM0 hρw
  -- the constant from the base cases `M0 ≤ m ≤ 2 M0`
  set B := ∑ m ∈ Finset.Icc M0 (2 * M0), Wsum w m / (m * w m)
  set C := max (max 1 B) (ρ / (2 - ρ))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCρ : ρ / (2 - ρ) ≤ C := le_max_right _ _
  have hCρ' : (C + 1) * ρ / 2 ≤ C := by
    have h2 : 0 < 2 - ρ := by linarith
    rw [div_le_iff₀ h2] at hCρ
    nlinarith
  refine ⟨C, hC1, fun m hm => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm1 : 1 ≤ m := hM0.trans hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    by_cases hbase : m ≤ 2 * M0
    · have hmem : m ∈ Finset.Icc M0 (2 * M0) := Finset.mem_Icc.2 ⟨hm, hbase⟩
      have hnn : ∀ i ∈ Finset.Icc M0 (2 * M0), 0 ≤ Wsum w i / (i * w i) := fun i hi => by
        have : 0 ≤ Wsum w i := Finset.sum_nonneg fun k _ => (hpos k).le
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have := hpos i
        positivity
      have h1 : Wsum w m / (m * w m) ≤ B := Finset.single_le_sum hnn hmem
      have h2 : Wsum w m / (m * w m) ≤ C := h1.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hmw : 0 < (m : ℝ) * w m := mul_pos hm0 (hpos m)
      rw [div_le_iff₀ hmw] at h2
      linarith
    · push Not at hbase
      set h := (m - 1 + 1) / 2
      have hh1 : M0 ≤ h := by omega
      have hh2 : h < m := by omega
      have hh3 : m ≤ 2 * h + 1 := by omega
      have hh4 : 2 * h ≤ m := by omega
      have ihh := ih h hh2 hh1
      rw [Wsum_split w hh2.le]
      have hsum : ∑ k ∈ Finset.Ico (h + 1) (m + 1), w k ≤ (m - h : ℕ) * w h := by
        have := Finset.sum_le_card_nsmul (Finset.Ico (h + 1) (m + 1)) w (w h)
          (fun k hk => hw (by have := (Finset.mem_Ico.1 hk).1; omega))
        rw [Nat.card_Ico, nsmul_eq_mul] at this
        convert this using 2
        congr 1; omega
      have hwh : w h ≤ ρ * w m := (hρw h hh1).trans
        (mul_le_mul_of_nonneg_left (hw hh3) (by linarith))
      have hmh : ((m - h : ℕ) : ℝ) = m - h := by rw [Nat.cast_sub hh2.le]
      rw [hmh] at hsum
      have hhm : (2 : ℝ) * h ≤ m := by exact_mod_cast hh4
      have hwm := hpos m
      have hwh0 := hpos h
      have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      -- `W(h) + (m − h) w_h ≤ (C h + m − h) ρ w_m ≤ C m w_m`
      have step1 : Wsum w h + (m - h) * w h ≤ ((C - 1) * h + m) * w h := by nlinarith
      have step2 : ((C - 1) * h + m) * w h ≤ ((C - 1) * h + m) * (ρ * w m) :=
        mul_le_mul_of_nonneg_left hwh (by nlinarith)
      have step3 : ((C - 1) * h + m) * (ρ * w m) ≤ C * m * w m := by
        have : (C - 1) * h + m ≤ (C + 1) * m / 2 := by nlinarith
        have h5 : ((C - 1) * h + m) * ρ ≤ (C + 1) * m / 2 * ρ :=
          mul_le_mul_of_nonneg_right this (by linarith)
        have h6 : (C + 1) * m / 2 * ρ ≤ C * m := by
          have := mul_le_mul_of_nonneg_right hCρ' hm0.le
          linarith [show (C + 1) * m / 2 * ρ = (C + 1) * ρ / 2 * m by ring]
        nlinarith
      linarith

/-- Geometric growth `W(2m) ≥ γ W(m)`. -/
lemma Wsum_growth : ∃ γ : ℝ, 1 < γ ∧ ∀ m, M0 ≤ m → γ * Wsum w m ≤ Wsum w (2 * m) := by
  obtain ⟨C, hC1, hC⟩ := Wsum_le hw hpos hρ hM0 hρw
  have hρ1' := hρ1 hw hpos hρ hM0 hρw
  have hCρ0 : 0 < 1 / (C * ρ) := by positivity
  refine ⟨1 + 1 / (C * ρ), by linarith, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := hM0.trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [Wsum_split w (by omega : m ≤ 2 * m)]
  have hsum : (m : ℝ) * w (2 * m) ≤ ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), w k := by
    have := Finset.card_nsmul_le_sum (Finset.Ico (m + 1) (2 * m + 1)) w (w (2 * m))
      (fun k hk => hw (by have := (Finset.mem_Ico.1 hk).2; omega))
    rw [Nat.card_Ico, nsmul_eq_mul] at this
    convert this using 2
    congr 1; omega
  have h1 : w m ≤ ρ * w (2 * m) :=
    (hρw m hm).trans (mul_le_mul_of_nonneg_left (hw (by omega)) (by linarith))
  have h2 := hC m hm
  have hCρ : 0 < C * ρ := by positivity
  have h3 : Wsum w m / (C * ρ) ≤ m * w (2 * m) := by
    rw [div_le_iff₀ hCρ]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C * m)
    nlinarith
  have : (1 + 1 / (C * ρ)) * Wsum w m = Wsum w m + Wsum w m / (C * ρ) := by ring
  linarith

lemma Wsum_tendsto : Tendsto (Wsum w) atTop atTop := by
  obtain ⟨γ, hγ, hg⟩ := Wsum_growth hw hpos hρ hM0 hρw
  have hW0 : 0 < Wsum w M0 := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
  have hiter : ∀ j : ℕ, γ ^ j * Wsum w M0 ≤ Wsum w (2 ^ j * M0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hg (2 ^ j * M0) (Nat.le_mul_of_pos_left _ (by positivity))
      rw [pow_succ, pow_succ, show 2 ^ j * 2 * M0 = 2 * (2 ^ j * M0) by ring]
      nlinarith
  refine (Wsum_mono hpos).tendsto_atTop_atTop fun b => ?_
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (b / Wsum w M0) hγ
  refine ⟨2 ^ j * M0, ?_⟩
  have := hiter j
  rw [div_lt_iff₀ hW0] at hj
  linarith

lemma Wsum_ratio {ε : ℝ} (hε : 0 < ε) : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
    ∀ᶠ n : ℕ in atTop, Wsum w ⌊δ * n⌋₊ ≤ ε * Wsum w (n / 2) := by
  obtain ⟨γ, hγ, hg⟩ := Wsum_growth hw hpos hρ hM0 hρw
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ε) hγ
  refine ⟨1 / 2 ^ (j + 1), by positivity, fun δ hδ hδ0 => ?_⟩
  have hiter : ∀ (i m : ℕ), M0 ≤ m → γ ^ i * Wsum w m ≤ Wsum w (2 ^ i * m) := by
    intro i m hm
    induction i with
    | zero => simp
    | succ i ih =>
      have := hg (2 ^ i * m) (le_trans hm (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [pow_succ, pow_succ, show 2 ^ i * 2 * m = 2 * (2 ^ i * m) by ring]
      have hγ0 : 0 ≤ γ := by linarith
      nlinarith [pow_nonneg hγ0 i]
  have hfl := (tendsto_nat_floor_atTop (α := ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ)
  filter_upwards [hfl.eventually_ge_atTop M0] with n hn
  simp only [Function.comp_apply] at hn
  set b := ⌊δ * n⌋₊
  have hb : 2 ^ j * b ≤ n / 2 := by
    have h1 : (b : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) ^ j * b ≤ n / 2 := by
      have : δ * n ≤ n / 2 ^ (j + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hδ0 (Nat.cast_nonneg n)
        rw [div_mul_eq_mul_div, one_mul] at this
        calc δ * n * 2 ^ (j + 1) ≤ n / 2 ^ (j + 1) * 2 ^ (j + 1) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = n := by field_simp
      calc (2 : ℝ) ^ j * b ≤ 2 ^ j * (n / 2 ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans this) (by positivity)
        _ = n / 2 := by rw [pow_succ]; field_simp
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ((2 ^ j * b * 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have h1 := hiter j b hn
  have h2 := Wsum_mono hpos hb
  have hW0 : 0 ≤ Wsum w b := Finset.sum_nonneg fun k _ => (hpos k).le
  have h3 : 1 ≤ ε * γ ^ j := by
    rw [div_lt_iff₀ hε] at hj; linarith [mul_comm (γ ^ j) ε]
  nlinarith

end analysis

/-! ### The proposition -/

/-- `E_n(δ)`: some `i ∈ [⌊δn⌋, n]` with `X_i = F` and `X(1, i−1)` burger-free. -/
def Eset (n : ℕ) (δ : ℝ) : Set Seq :=
  {X | ∃ i : ℕ, ⌊δ * n⌋₊ ≤ i ∧ i ≤ n ∧ 1 ≤ i ∧
    (window X 1 ((i : ℤ) - 1)).burgers = [] ∧ X i = .flex}

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Proposition `prop-late-F`** (conditional on the imported results). -/
theorem late_F (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∀ η : ℝ, 0 < η → ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∀ᶠ n : ℕ in atTop, 1 - η ≤ (mu p (Eset n δ)).toReal := by
  intro η hη
  set μ := coneMu p
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  have hμ0 : 0 ≤ μ := coneMu_nonneg
  set w : ℕ → ℝ := fun k => (mu p (Jn k)).toReal
  have hw : Antitone w := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Jn_sub_Jm hab))
  have hpos1 : ∀ k, 1 ≤ k → 0 < w k := fun k hk => by
    have := Jp_pos Shi Shi2 B hB hind p hp0 hp k hk
    rwa [Jp_prob] at this
  have hpos : ∀ k, 0 < w k := fun k => by
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · rw [h0]; exact (hpos1 1 le_rfl).trans_le (hw (Nat.zero_le 1))
    · exact hpos1 k hk
  -- the doubling constant from Proposition `prop-J-reg-var`
  set cs : ℝ := 2 ^ (2 / (1 + μ))
  have hcs2 : 2 < cs := by
    have : 1 < 2 / (1 + μ) := by rw [lt_div_iff₀ (by linarith)]; linarith
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
      _ < 2 ^ (2 / (1 + μ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this
  have hcsμ : cs ^ μ < 2 := by
    simp only [cs]
    rw [← Real.rpow_mul (by norm_num)]
    have : 2 / (1 + μ) * μ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
    calc (2 : ℝ) ^ (2 / (1 + μ) * μ) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this
      _ = 2 := by simp
  have hcs0 : 0 < cs ^ μ := by positivity
  set ρ := (cs ^ μ + 2) / 2
  have hρ2 : ρ < 2 := by simp only [ρ]; linarith
  have hρc : ρ⁻¹ < cs ^ (-μ) := by
    rw [Real.rpow_neg (by linarith), inv_lt_inv₀ (by simp only [ρ]; positivity) hcs0]
    simp only [ρ]; linarith
  have hRV := J_reg_var Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp cs (by linarith)
  have hRVn := (hRV.comp tendsto_natCast_atTop_atTop).eventually (lt_mem_nhds hρc)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 hRVn
  set M0 := max M1 (max 1 ⌈1 / (cs - 2)⌉₊)
  have hM0 : 1 ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have hρw : ∀ m, M0 ≤ m → w m ≤ ρ * w (2 * m + 1) := by
    intro m hm
    have hm1 : M1 ≤ m := (le_max_left _ _).trans hm
    have h1 := hM1 m hm1
    simp only [Function.comp_apply, Nat.floor_natCast] at h1
    have hm0 : (0 : ℝ) < m := by have : 1 ≤ m := hM0.trans hm
                                 exact_mod_cast this
    have h2 : 2 * m + 1 ≤ ⌊cs * m⌋₊ := by
      have hm' : (1 / (cs - 2)) ≤ m := (Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
      have : ((2 * m + 1 : ℕ) : ℝ) ≤ cs * m := by
        push_cast
        rw [div_le_iff₀ (by linarith)] at hm'
        nlinarith
      exact Nat.le_floor this
    have h3 : w ⌊cs * m⌋₊ ≤ w (2 * m + 1) := hw h2
    have hρ0 : 0 < ρ := by simp only [ρ]; positivity
    rw [lt_div_iff₀ (hpos m)] at h1
    have := mul_le_mul_of_nonneg_left (h1.le.trans h3) hρ0.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul] at this
    exact this
  -- constants
  have hκ := kappa_pos p hp0
  set κ := (mu p {X : Seq | X 1 = .flex}).toReal
  obtain ⟨δ0, hδ0, hratio⟩ := Wsum_ratio hw hpos hρ2 hM0 hρw (ε := η / 2) (by positivity)
  have hWt := Wsum_tendsto hw hpos hρ2 hM0 hρw
  refine ⟨min δ0 (1 / 4), lt_min hδ0 (by norm_num), fun δ hδ hδδ => ?_⟩
  have hδ4 : δ ≤ 1 / 4 := hδδ.trans (min_le_right _ _)
  have hu : ∀ k, (mu p (Ft k)).toReal = κ * w k := fun k => measure_Ft p k
  have hUsum : ∀ m, ∑ k ∈ Finset.range (m + 1), (mu p (Ft k)).toReal = κ * Wsum w m := fun m => by
    simp only [hu, Wsum, Finset.mul_sum]
  have hv : ∀ M, (mu p (BadN M)).toReal ≤ 1 / (κ * Wsum w M) := fun M => by
    have h := renewal_le_one p M
    rw [hUsum] at h
    have hW : 0 < κ * Wsum w M := mul_pos hκ (Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩)
    rw [le_div_iff₀ hW]; linarith
  have hbig := hWt.eventually_ge_atTop (2 / (η * κ))
  filter_upwards [hratio δ hδ (hδδ.trans (min_le_left _ _)),
    (tendsto_sub_atTop_nat 1).eventually hbig, eventually_ge_atTop 8] with n hn hW1 hn8
  set b := ⌊δ * n⌋₊
  have hn0 : (0 : ℝ) < n := by have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                               linarith
  have hb4 : (b : ℝ) ≤ n / 4 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hbn : b + 1 ≤ n := by
    have : (b : ℝ) + 1 ≤ n := by have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
                                 linarith
    exact_mod_cast this
  -- the complement is contained in `Gno n b`
  have hcomp : (Eset n δ)ᶜ ⊆ Gno n b := by
    intro X hX k hbk hkn hXk
    refine hX ⟨k + 1, by omega, hkn, by omega, ?_, ?_⟩
    · have := hXk.1
      convert this using 3; push_cast; ring
    · have := hXk.2
      convert this using 2; push_cast; ring
  have hEm : MeasurableSet (Eset n δ) := by
    have hdep : DepOn (Finset.Icc 1 (n : ℤ)) (Eset n δ) := fun X X' h => by
      simp only [Eset, Set.mem_ofPred_eq]
      refine exists_congr fun i => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => (h j (by simp only [Finset.mem_Icc] at hj ⊢; omega)).symm)]
        · rwa [← h i (by simp only [Finset.mem_Icc]; omega)]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · rwa [window_congr (fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega))]
        · rwa [h i (by simp only [Finset.mem_Icc]; omega)]
    exact hdep.measurableSet
  have hG := measure_Gno_le p hbn
  -- bound the sum
  have hsum : ∑ k ∈ Finset.range b, (mu p (Ft k)).toReal * (mu p (BadN (n - k - 2))).toReal ≤
      κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) := by
    have hv2 : ∀ k ∈ Finset.range b, (mu p (BadN (n - k - 2))).toReal ≤ 1 / (κ * Wsum w (n / 2)) :=
      fun k hk => by
        have hk' := Finset.mem_range.1 hk
        refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (BadN_anti ?_))).trans (hv _)
        have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
        have : (b : ℝ) + 2 + n / 2 ≤ n := by linarith
        have h2 : b + 2 + n / 2 ≤ n := by
          have h3 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
          have : ((b + 2 + n / 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
          exact_mod_cast this
        omega
    calc ∑ k ∈ Finset.range b, (mu p (Ft k)).toReal * (mu p (BadN (n - k - 2))).toReal
        ≤ ∑ k ∈ Finset.range b, (mu p (Ft k)).toReal * (1 / (κ * Wsum w (n / 2))) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hv2 k hk) ENNReal.toReal_nonneg
      _ ≤ ∑ k ∈ Finset.range (b + 1), (mu p (Ft k)).toReal * (1 / (κ * Wsum w (n / 2))) := by
          rw [Finset.sum_range_succ]
          have : 0 ≤ (mu p (Ft b)).toReal * (1 / (κ * Wsum w (n / 2))) := by
            have : 0 < Wsum w (n / 2) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
            positivity
          linarith
      _ = κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) := by rw [← Finset.sum_mul, hUsum]
  have hWn2 : 0 < Wsum w (n / 2) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
  have hterm2 : κ * Wsum w b * (1 / (κ * Wsum w (n / 2))) ≤ η / 2 := by
    rw [mul_one_div, mul_div_mul_left _ _ hκ.ne', div_le_iff₀ hWn2]
    linarith
  have hterm1 : (mu p (BadN (n - 1))).toReal ≤ η / 2 := by
    refine (hv (n - 1)).trans ?_
    try simp only [Function.comp_apply] at hW1
    have hW : 0 < Wsum w (n - 1) := Finset.sum_pos (fun k _ => hpos k) ⟨0, by simp⟩
    rw [div_le_iff₀ (mul_pos hκ hW)]
    rw [div_le_iff₀ (mul_pos hη hκ)] at hW1
    nlinarith
  have hc : (mu p (Eset n δ)ᶜ).toReal ≤ η := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcomp)).trans ?_
    linarith
  rw [measure_compl hEm (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hc
  linarith

end PS
end GMS
