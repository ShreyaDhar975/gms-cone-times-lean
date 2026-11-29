import GMSConeTimes.FSymProb

/-!
# Lemma `prop-F-symmetry`

**Lemma `prop-F-symmetry`.** Let `K_n` be the largest `i ∈ [1,n]` with `X_i = F` and `φ(i) ≤ 0`
(`K_n = 0` if there is none), and `A_n(ε) = {K_n ≠ 0, K_n ≤ (1−ε)(K_n − φ(K_n))}`. There are
`ε₀ > 0`, `n₀` and `q₀ ∈ (0, 1/3)` such that `P(A_n(ε)) ≥ 3 q₀` for `ε ∈ (0, ε₀]`, `n ≥ n₀`.

Here `A_n(ε)` is `Aε X n ε 0` (`K_n = K_0^n = Kin X 0 n`); the condition
`K_n ≤ (1−ε)(K_n − φ(K_n))` is written `ε (K_n − φ(K_n)) ≤ 0 − φ(K_n)`.

## Proof (corrected; see `FSymCount`)

With `R = [1, ⌊n/2⌋]`:
* `Ga`: `K_i^n ≤ n` for all `i ∈ R`. It contains the walk event `W_n` (for `t ∈ [n, n + ⌊n/2⌋]`
  some coordinate of `D(t) − D(⌊n/2⌋)` is `≥ 1`), whose probability is eventually at least
  `E Ψ(Z)/2 > 0` (`prop-burger-limit` and the support theorem `Imported.BMSupport`).
* On `Ga`, `#{A0} ≤ #{Aε} + #{Sh} + (2ε + 1/L) n + 1` (`count_bad`).
* Taking expectations and using translation invariance:
  `P(A_0(ε)) ≥ P(A_0(0)) − P(Gaᶜ) − P(Sh_0) − 3(2ε + 1/L) − 3/n`.
* `P(A_0(0)) → 1` and `P(Sh_0) → 0` (`prop-infinite-F`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FS

open XA Sheffield.Proved.IS
open scoped Classical

/-! ### Every `F` has a match, a.s. -/

lemma phi_some_matched {X : Seq} {m k : ℤ} (h : phi X m = some k) : Matched X m k := by
  unfold phi at h
  split_ifs at h with hex
  · cases h; exact hex.choose_spec

lemma ae_hasPhi (p : unitInterval) : ∀ᵐ X ∂(mu p), ∀ j, X j = .flex → HasPhi X j := by
  filter_upwards [Sheffield.allmatched p] with X hX j hj
  obtain ⟨k, hk, -⟩ := hX j
  have hm := Sheffield.Proved.flex_match_left hj (phi_some_matched hk)
  obtain ⟨hkj, b, hb, -, hall⟩ := hm
  have hne : (window X k (j - 1)).burgers ≠ [] := by
    rcases lt_or_eq_of_le (show k ≤ j - 1 by omega) with hlt | heq
    · intro h0; have := hall (j - 1) hlt (by omega); rw [h0] at this; simp at this
    · rw [heq]
      have : window X (j - 1) (j - 1) = ⟨[], [b]⟩ := by
        have hs : segment X (j - 1) (j - 1) = [Sym.burger b] := by
          rw [Sheffield.Proved.segment_eq_range, show j - 1 - (j - 1) + 1 = 1 by ring]
          simp only [Int.toNat_one, List.range_one, List.map_cons, List.map_nil, Nat.cast_zero,
            add_zero]
          rw [← heq, hb]
        rw [window, hs]; rfl
      rw [this]; simp
  obtain ⟨q, hq1, hq2, hq3⟩ := (window_burger_iff' X (by omega)).1 hne
  exact ⟨q, by omega, hq3⟩

/-! ### Appended `F`'s and the `F`-count -/

lemma segment_snoc (X : Seq) {j : ℤ} (hj : 1 ≤ j) :
    segment X 1 j = segment X 1 (j - 1) ++ [X j] := by
  rw [Sheffield.Proved.segment_append X 1 (j - 1) j (by omega) (by omega),
    show j - 1 + 1 = j by ring]
  congr 1
  rw [Sheffield.Proved.segment_eq_range, show j - j + 1 = 1 by ring]
  simp

lemma cF_step (X : Seq) {j : ℤ} (hj : 1 ≤ j) :
    cF (window X 1 j) = cF (window X 1 (j - 1)) + if AppF X 0 j then 1 else 0 := by
  have hw : window X 1 j = (window X 1 (j - 1)).step (X j) := by
    unfold window; rw [segment_snoc X hj, Sheffield.Proved.reduce_snoc]
  rw [hw]
  set r := window X 1 (j - 1)
  unfold AppF
  rw [show (0 : ℤ) + 1 = 1 by ring]
  rcases hx : X j with b | b | _
  · simp [Reduced.step, cF]
  · simp only [Reduced.step, reduceCtorEq, false_and, ite_false, add_zero]
    unfold Reduced.fill
    split <;> simp [cF]
  · simp only [Reduced.step, true_and]
    unfold Reduced.fill
    rcases hb : r.burgers with _ | ⟨y, l⟩
    · simp [extractLast, cF, hb]
    · have : extractLast Demand.flex.fills (y :: l) ≠ none := by
        intro h
        have := Sheffield.Proved.extractLast_none _ _ h y (by simp)
        simp [Demand.fills] at this
      rcases he : extractLast Demand.flex.fills (y :: l) with _ | ⟨z, l'⟩
      · exact absurd he this
      · simp [cF]

lemma cF_eq_count (X : Seq) (m : ℕ) :
    cF (window X 1 m) = ((Finset.Icc (1 : ℤ) m).filter (AppF X 0)).card := by
  classical
  induction m with
  | zero =>
    simp [cF, window, Sheffield.segment, reduce, Reduced.empty]
  | succ m ih =>
    have := cF_step X (j := ((m + 1 : ℕ) : ℤ)) (by push_cast; omega)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, ih] at this
    rw [this]
    have hI : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hI, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

lemma Kin_ne_of_cF {X : Seq} {n : ℕ} (h : 1 ≤ cF (window X 1 n)) : Kin X 0 n ≠ 0 := by
  classical
  rw [cF_eq_count] at h
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  intro he
  unfold Kin at he
  rw [dif_pos ⟨j, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hj.2⟩⟩]
    at he
  have := Finset.le_max' ((Finset.Icc (0 + 1) (0 + (n : ℤ))).filter (AppF X 0)) j
    (by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hj.2⟩)
  omega

lemma cF_le_of_Sh {X : Seq} {n L : ℕ} (h : Sh X n L 0) : cF (window X 1 n) ≤ L := by
  classical
  obtain ⟨hA, hlt⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := A0_facts hA
  have hK : Kin X 0 n < L := by omega
  rw [cF_eq_count]
  have hsub : (Finset.Icc (1 : ℤ) n).filter (AppF X 0) ⊆ Finset.Icc 1 (L - 1 : ℤ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have := (Kin_spec hA.1).2.2.2 j (by omega) (by omega) hj.2
    omega
  refine (Finset.card_le_card hsub).trans ?_
  simp

/-- `P(cF(X(1,n)) ≤ m) → 0`, from Proposition `prop-infinite-F`. -/
lemma tendsto_cF_le {p : unitInterval}
    (hinf : ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex) (m : ℕ) :
    Tendsto (fun n : ℕ => mu p {X | cF (window X 1 n) ≤ m}) atTop (𝓝 0) := by
  set s : ℕ → Set Seq := fun n => {X | cF (window X 1 n) ≤ m}
  have hmono : Antitone s := by
    intro a b hab X hX
    simp only [s, Set.mem_ofPred_eq] at hX ⊢
    have := cF_le_uv (segment X 1 a) (segment X ((a : ℤ) + 1) b)
    rw [← Sheffield.Proved.segment_append X 1 a b (by omega) (by exact_mod_cast hab)] at this
    exact this.trans hX
  have hmeas : ∀ n, NullMeasurableSet (s n) (mu p) := fun n =>
    (depOn_window (a := 1) (b := (n : ℤ)) (fun r => cF r ≤ m)).measurableSet.nullMeasurableSet
  have h := tendsto_measure_iInter_atTop hmeas hmono ⟨0, measure_ne_top _ _⟩
  have h0 : mu p (⋂ n, s n) = 0 := by
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 hinf)
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq] at hX
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_le]
    refine ⟨m + 1, fun i => ?_⟩
    have := hX i; simp only [cF] at this; omega
  rw [h0] at h
  exact h

/-! ### The walk event and `Ga` -/

/-- `Ga`: `K_i^n ≤ n` for `i ∈ [1, ⌊n/2⌋]`. -/
def Ga (n : ℕ) : Set Seq := {X | ∀ i ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ), Kin X i n ≤ n}

lemma measurableSet_Ga (n : ℕ) : MeasurableSet (Ga n) := by
  have : Ga n = ⋂ i ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ), {X | Kin X i n ≤ n} := by
    ext X; simp [Ga]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (depOn_Kin i n (fun k => k ≤ (n : ℤ))).measurableSet

/-- The walk event `W_n` implies `Ga`. -/
lemma Ga_of_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {n : ℕ}
    (hW : ∀ t : ℤ, (n : ℤ) ≤ t → t ≤ (n / 2 : ℕ) + n →
      ∃ b, dB X b (n / 2 : ℕ) + 1 ≤ dB X b t) : X ∈ Ga n := by
  intro i hi
  simp only [Finset.mem_Icc] at hi
  by_contra hc
  push Not at hc
  have hne : Kin X i n ≠ i := by omega
  obtain ⟨k1, k2, ⟨-, hk3⟩, -⟩ := Kin_spec hne
  set M : ℕ := n / 2
  set t := Kin X i n - 1
  obtain ⟨b, hb⟩ := hW t (by omega) (by omega)
  have hcB := cB_ge hX b ((M : ℤ) + 1) (t - M).toNat
  rw [show (M : ℤ) + 1 + ((t - M).toNat : ℤ) - 1 = t by omega,
    show (M : ℤ) + 1 - 1 = M by ring] at hcB
  have h1 : (1 : ℝ) ≤ cB (window X ((M : ℤ) + 1) t) b := by
    have : ((dB X b t - dB X b M : ℤ) : ℝ) ≥ 1 := by
      have : (1 : ℤ) ≤ dB X b t - dB X b M := by omega
      exact_mod_cast this
    linarith
  have hne' : (window X ((M : ℤ) + 1) t).burgers ≠ [] := by
    intro h0
    rw [show cB (window X ((M : ℤ) + 1) t) b = 0 by simp [cB, h0]] at h1
    norm_num at h1
  exact burgers_ne_of_suffix (by omega) (by omega) hne' hk3

/-! ### Test function on `C([−2,2], ℝ²)` -/

/-- Paths on `[−2, 2]`. -/
abbrev PathT2 := C(Set.Icc (-2 : ℝ) 2, ℝ × ℝ)

/-- Projection onto `[0, 1/2]`. -/
def rho0 : C(Set.Icc (-2 : ℝ) 2, Set.Icc (-2 : ℝ) 2) :=
  ⟨fun t => ⟨max 0 (min (t : ℝ) (1 / 2)), le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) ((min_le_right _ _).trans (by norm_num))⟩,
    (continuous_const.max (continuous_subtype_val.min continuous_const)).subtype_mk _⟩

/-- Projection onto `[1, 3/2]`. -/
def rho1 : C(Set.Icc (-2 : ℝ) 2, Set.Icc (-2 : ℝ) 2) :=
  ⟨fun t => ⟨max 1 (min (t : ℝ) (3 / 2)), le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) ((min_le_right _ _).trans (by norm_num))⟩,
    (continuous_const.max (continuous_subtype_val.min continuous_const)).subtype_mk _⟩

/-- Positive parts. -/
def posP : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun z => (max 0 z.1, max 0 z.2), by fun_prop⟩
/-- `(1 − max(U, V))⁺`. -/
def gapF : C(ℝ × ℝ, ℝ) := ⟨fun z => max 0 (1 - max z.1 z.2), by fun_prop⟩

def N1 (γ : PathT2) : ℝ := ‖posP.comp (γ.comp rho0)‖
def N2 (γ : PathT2) : ℝ := ‖gapF.comp (γ.comp rho1)‖

lemma continuous_N1 : Continuous N1 :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp posP).comp
    (ContinuousMap.continuous_precomp rho0))
lemma continuous_N2 : Continuous N2 :=
  continuous_norm.comp ((ContinuousMap.continuous_postcomp gapF).comp
    (ContinuousMap.continuous_precomp rho1))

/-- `Ψ = clamp(4(1/2 − N₁) ∧ 4(1/2 − N₂))`. -/
def PsiF (γ : PathT2) : ℝ := GMS.clamp01 (min ((1 / 2 - N1 γ) * 4) ((1 / 2 - N2 γ) * 4))

lemma continuous_PsiF : Continuous PsiF :=
  continuous_clamp01.comp (((continuous_const.sub continuous_N1).mul continuous_const).min
    ((continuous_const.sub continuous_N2).mul continuous_const))

def Psi : PathT2 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨PsiF, continuous_PsiF⟩ 1 (fun x y => by
    have h1 := clamp01_nonneg (min ((1 / 2 - N1 x) * 4) ((1 / 2 - N2 x) * 4))
    have h2 := clamp01_le_one (min ((1 / 2 - N1 x) * 4) ((1 / 2 - N2 x) * 4))
    have h3 := clamp01_nonneg (min ((1 / 2 - N1 y) * 4) ((1 / 2 - N2 y) * 4))
    have h4 := clamp01_le_one (min ((1 / 2 - N1 y) * 4) ((1 / 2 - N2 y) * 4))
    rw [Real.dist_eq, abs_le]
    exact ⟨by simp only [ContinuousMap.coe_mk, PsiF]; linarith,
      by simp only [ContinuousMap.coe_mk, PsiF]; linarith⟩)

lemma Psi_apply (γ : PathT2) : Psi γ = PsiF γ := rfl
lemma Psi_mem (γ : PathT2) : 0 ≤ Psi γ ∧ Psi γ ≤ 1 := ⟨clamp01_nonneg _, clamp01_le_one _⟩

lemma Psi_pos {γ : PathT2} (h : 0 < Psi γ) :
    (∀ t : Set.Icc (-2 : ℝ) 2, (γ (rho0 t)).1 < 1 / 2 ∧ (γ (rho0 t)).2 < 1 / 2) ∧
    (∀ t : Set.Icc (-2 : ℝ) 2, 1 / 2 < max (γ (rho1 t)).1 (γ (rho1 t)).2) := by
  rw [Psi_apply] at h
  unfold PsiF at h
  have h' := pos_of_clamp01_pos h
  rw [lt_min_iff] at h'
  have hN1 : N1 γ < 1 / 2 := by linarith [h'.1]
  have hN2 : N2 γ < 1 / 2 := by linarith [h'.2]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have := (ContinuousMap.norm_coe_le_norm (posP.comp (γ.comp rho0)) t).trans_lt hN1
    simp only [ContinuousMap.comp_apply, posP, ContinuousMap.coe_mk, Prod.norm_def,
      Real.norm_eq_abs, max_lt_iff] at this
    rw [abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _), max_lt_iff,
      max_lt_iff] at this
    exact ⟨this.1.2, this.2.2⟩
  · have := (ContinuousMap.norm_coe_le_norm (gapF.comp (γ.comp rho1)) t).trans_lt hN2
    simp only [ContinuousMap.comp_apply, gapF, ContinuousMap.coe_mk, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (le_max_left _ _), max_lt_iff] at this
    linarith [this.2]

lemma coe_rho0 (t : Set.Icc (-2 : ℝ) 2) :
    ((rho0 t : Set.Icc (-2 : ℝ) 2) : ℝ) = max 0 (min (t : ℝ) (1 / 2)) := rfl
lemma coe_rho1 (t : Set.Icc (-2 : ℝ) 2) :
    ((rho1 t : Set.Icc (-2 : ℝ) 2) : ℝ) = max 1 (min (t : ℝ) (3 / 2)) := rfl

lemma rho0_of {t : Set.Icc (-2 : ℝ) 2} (h0 : 0 ≤ (t : ℝ)) (h1 : (t : ℝ) ≤ 1 / 2) : rho0 t = t :=
  Subtype.ext (by rw [coe_rho0, min_eq_left h1, max_eq_right h0])

lemma rho1_of {t : Set.Icc (-2 : ℝ) 2} (h0 : 1 ≤ (t : ℝ)) (h1 : (t : ℝ) ≤ 3 / 2) : rho1 t = t :=
  Subtype.ext (by rw [coe_rho1, min_eq_left h1, max_eq_right h0])

/-- The target path of the support argument: `0` on `[−2, 1/2]`, rising to `(2, 2)` at `t = 1`. -/
def fPath : PathT2 :=
  ⟨fun t => (2 * max 0 (min 1 (2 * (t : ℝ) - 1)), 2 * max 0 (min 1 (2 * (t : ℝ) - 1))), by
    fun_prop⟩

lemma Psi_one_of_near {γ : PathT2} (h : dist γ fPath ≤ 1 / 8) : Psi γ = 1 := by
  have hpt : ∀ t, |(γ t).1 - (fPath t).1| ≤ 1 / 8 ∧ |(γ t).2 - (fPath t).2| ≤ 1 / 8 := by
    intro t
    have := (ContinuousMap.dist_apply_le_dist (f := γ) (g := fPath) t).trans h
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at this
    exact this
  have hN1 : N1 γ ≤ 1 / 4 := by
    refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, posP, ContinuousMap.coe_mk, Prod.norm_def,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _)]
    have hs : ((rho0 t : Set.Icc (-2 : ℝ) 2) : ℝ) ≤ 1 / 2 := by
      rw [coe_rho0]; exact max_le (by norm_num) (min_le_right _ _)
    have hf : (fPath (rho0 t)).1 = 0 ∧ (fPath (rho0 t)).2 = 0 := by
      simp only [fPath, ContinuousMap.coe_mk]
      have : 2 * ((rho0 t : Set.Icc (-2 : ℝ) 2) : ℝ) - 1 ≤ 0 := by linarith
      rw [max_eq_left ((min_le_right _ _).trans this)]; norm_num
    obtain ⟨h1, h2⟩ := hpt (rho0 t)
    rw [hf.1] at h1; rw [hf.2] at h2
    rw [abs_le] at h1 h2
    exact max_le (max_le (by norm_num) (by linarith)) (max_le (by norm_num) (by linarith))
  have hN2 : N2 γ ≤ 1 / 4 := by
    refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, gapF, ContinuousMap.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _)]
    have hs : 1 ≤ ((rho1 t : Set.Icc (-2 : ℝ) 2) : ℝ) := by rw [coe_rho1]; exact le_max_left _ _
    have hf : (fPath (rho1 t)).1 = 2 := by
      simp only [fPath, ContinuousMap.coe_mk]
      have : 1 ≤ 2 * ((rho1 t : Set.Icc (-2 : ℝ) 2) : ℝ) - 1 := by linarith
      rw [min_eq_left this, max_eq_right zero_le_one]; norm_num
    obtain ⟨h1, -⟩ := hpt (rho1 t)
    rw [hf, abs_le] at h1
    exact max_le (by norm_num) (by linarith [le_max_left (γ (rho1 t)).1 (γ (rho1 t)).2])
  simp only [Psi_apply, PsiF]
  refine clamp01_of_one_le (le_min ?_ ?_) <;> linarith

end FS
end GMS
