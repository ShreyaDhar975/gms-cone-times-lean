import GMSConeTimes.NBCompare

/-!
# §5.4: one cell of the past

* `integral_future`: for an event `C` of the past `X_{1−m} … X_0` and a functional `Θ` of `Zᴸ` on
  negative times, `∫_{C ∩ {τ_{−m}X ∈ UpW L a}} Θ(Zᴸ[τ_{−m}X]) = P(C) ∫_{UpW L a} Θ(Zᴸ)`
  (independence of the past from the future, and translation invariance).
* `J_of_future`, `future_of_J`: `{X(1−n,0)` burger-free`}` is sandwiched between conditions on the
  future word `X(1−n, −m) = X'(1−L, 0)`, `X' = τ_{−m}X`.
* `cell_arith`: the arithmetic of one cell.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

lemma integral_tr (c : ℤ) {g : Seq → ℝ} (hg : Measurable g) :
    ∫ X, g (tr c X) ∂(mu p) = ∫ X, g X ∂(mu p) := by
  have h := RW.mp_translate p c
  calc ∫ X, g (tr c X) ∂(mu p) = ∫ X, g X ∂(Measure.map (fun (X : Seq) (n : ℤ) => X (n + c)) (mu p)) :=
        (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ X, g X ∂(mu p) := by rw [h.map_eq]

theorem integral_future {m L : ℕ} (hL : 1 ≤ L) {C : Set Seq}
    (hC : DepOn (Finset.Icc (1 - (m : ℤ)) 0) C) (Θ : PathT →ᵇ ℝ)
    (hΘ : ∀ X X' : Seq, (∀ i ≤ 0, X i = X' i) → Θ (ZnPath L X 1) = Θ (ZnPath L X' 1))
    (a : ℝ × ℝ) :
    ∫ X in C ∩ {X | tr (-(m : ℤ)) X ∈ UpW L a}, Θ (ZnPath L (tr (-(m : ℤ)) X) 1) ∂(mu p) =
      (mu p C).toReal * ∫ X in UpW L a, Θ (ZnPath L X 1) ∂(mu p) := by
  set g : Seq → ℝ := (UpW L a).indicator fun Y => Θ (ZnPath L Y 1)
  have hg : Measurable g :=
    (Θ.continuous.measurable.comp (measurable_ZnPath L)).indicator (measurableSet_UpW L a)
  have hS : MeasurableSet {X : Seq | tr (-(m : ℤ)) X ∈ UpW L a} :=
    measurable_tr _ (measurableSet_UpW L a)
  rw [← setIntegral_indicator hS]
  have e : ∀ X, {X : Seq | tr (-(m : ℤ)) X ∈ UpW L a}.indicator
      (fun X => Θ (ZnPath L (tr (-(m : ℤ)) X) 1)) X = g (tr (-(m : ℤ)) X) := by
    intro X
    by_cases hX : tr (-(m : ℤ)) X ∈ UpW L a
    · rw [Set.indicator_of_mem (show X ∈ {X : Seq | tr (-(m : ℤ)) X ∈ UpW L a} from hX)]
      simp only [g, Set.indicator_of_mem hX]
    · rw [Set.indicator_of_notMem (show X ∉ {X : Seq | tr (-(m : ℤ)) X ∈ UpW L a} from hX)]
      simp only [g, Set.indicator_of_notMem hX]
  simp_rw [e]
  have hcong : ∀ X X' : Seq, (∀ i ≤ -(m : ℤ), X i = X' i) →
      g (tr (-(m : ℤ)) X) = g (tr (-(m : ℤ)) X') := by
    intro X X' h
    have h' : ∀ i ≤ 0, tr (-(m : ℤ)) X i = tr (-(m : ℤ)) X' i := fun i hi => h _ (by omega)
    have hU : tr (-(m : ℤ)) X ∈ UpW L a ↔ tr (-(m : ℤ)) X' ∈ UpW L a := by
      have hw : wL (tr (-(m : ℤ)) X) L = wL (tr (-(m : ℤ)) X') L :=
        window_eq_of_agree fun i hi => h' i (by simp only [Finset.mem_Icc] at hi; omega)
      simp only [UpW, Set.mem_ofPred_eq, hw]
    by_cases hX : tr (-(m : ℤ)) X ∈ UpW L a
    · simp only [g, Set.indicator_of_mem hX, Set.indicator_of_mem (hU.1 hX), hΘ _ _ h']
    · simp only [g, Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX (hU.2 h))]
  have hind := integral_indep_past p (-(m : ℤ)) (T := Finset.Icc (1 - (m : ℤ)) 0) (fun i hi => by
      simp only [Finset.mem_Icc] at hi; omega) hC (Ψ := fun X => g (tr (-(m : ℤ)) X))
    (hg.comp (measurable_tr _)) hcong
  rw [hind, integral_tr (p := p) (-(m : ℤ)) hg, integral_indicator (measurableSet_UpW L a), mul_comm]

/-! ### The sandwich -/

lemma window_split' (X : Seq) {m n : ℕ} (hmn : m ≤ n) :
    window X (1 - n) 0 = reduce (segment X (1 - n) (-(m : ℤ)) ++ segment X (1 - m) 0) := by
  unfold window
  rw [Sheffield.Proved.segment_append X (1 - n) (-(m : ℤ)) 0 (by omega) (by omega),
    show -(m : ℤ) + 1 = 1 - m by ring]

lemma future_window (X : Seq) {m n : ℕ} (hmn : m ≤ n) :
    reduce (segment X (1 - n) (-(m : ℤ))) = wL (tr (-(m : ℤ)) X) (n - m) := by
  show window X (1 - n) (-(m : ℤ)) = window (tr (-(m : ℤ)) X) (1 - ((n - m : ℕ) : ℤ)) 0
  rw [window_tr]
  congr 1 <;> push_cast [Nat.cast_sub hmn] <;> ring

lemma J_of_future {X : Seq} {m n : ℕ} (hmn : m ≤ n) (h0 : (window X (1 - m) 0).burgers = [])
    {a : ℝ × ℝ} (ha : ∀ b, crd b a * √((n - m : ℕ) : ℝ) ≤ cO (window X (1 - m) 0) b)
    (hU : tr (-(m : ℤ)) X ∈ UpW (n - m) a) : (wL X n).burgers = [] := by
  show (window X (1 - n) 0).burgers = []
  rw [window_split' X hmn]
  refine compA _ _ h0 ?_ ?_
  · have := (hU .H).trans (ha .H)
    rw [future_window X hmn]; exact_mod_cast this
  · have := (hU .C).trans (ha .C)
    rw [future_window X hmn]; exact_mod_cast this

lemma future_of_J {X : Seq} {m n : ℕ} (hmn : m ≤ n) {a : ℝ × ℝ}
    (ha : ∀ b, (cO (window X (1 - m) 0) b : ℝ) + cF (window X (1 - m) 0) ≤
      crd b a * √((n - m : ℕ) : ℝ))
    (hJ : (wL X n).burgers = []) : tr (-(m : ℤ)) X ∈ UpW (n - m) a := by
  intro b
  have hJ' : (window X (1 - n) 0).burgers = [] := hJ
  rw [window_split' X hmn] at hJ'
  have := noBurger_imp _ _ hJ' b
  rw [future_window X hmn] at this
  have h1 : (cB (wL (tr (-(m : ℤ)) X) (n - m)) b : ℝ) ≤
      cO (window X (1 - m) 0) b + cF (window X (1 - m) 0) := by exact_mod_cast this
  exact h1.trans (ha b)

/-! ### Arithmetic of one cell -/

lemma cell_arith {A B Q Pc I1 Mh M u r η ηT σ Err : ℝ} (hPc : 0 ≤ Pc) (hM : 0 ≤ M)
    (hMh : |Mh| ≤ M) (hr : 0 < r) (hur : r ≤ u) (hη : 0 ≤ η)
    (hAB : |A - B| ≤ Err * Q)
    (hB1 : Pc * (I1 + M * u - 2 * M * σ - ηT) ≤ B + M * Q)
    (hB2 : B + M * Q ≤ Pc * (I1 + M * u + 2 * M * σ + ηT))
    (hQ1 : Pc * (u - σ - ηT) ≤ Q) (hQ2 : Q ≤ Pc * (u + σ + ηT))
    (hI : |I1 - Mh * u| ≤ η * u)
    (hsmall1 : σ + ηT ≤ r / 2) (hsmall2 : 4 * M * σ + (2 * M + 1) * ηT ≤ η * r / 2)
    (hσ : 0 ≤ σ) (hηT : 0 ≤ ηT) :
    |A - Mh * Q| ≤ (3 * η + Err) * Q := by
  have hu0 : 0 < u := lt_of_lt_of_le hr hur
  -- `Pc u ≤ 2 Q`
  have hQu : Pc * u ≤ 2 * Q := by
    have : Pc * (u / 2) ≤ Pc * (u - σ - ηT) := mul_le_mul_of_nonneg_left (by linarith) hPc
    linarith
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Pc * u := mul_nonneg hPc hu0.le
    linarith
  -- `|B − Mh Q| ≤ Pc (η u + 4Mσ + (2M+1)ηT)`
  have hBQ : |B - Mh * Q| ≤ Pc * (η * u + (4 * M * σ + (2 * M + 1) * ηT)) := by
    rw [abs_le] at hI ⊢
    have hMhQ1 : Mh * Q ≤ Mh * (Pc * u) + M * (Pc * (σ + ηT)) := by
      have h1 : |Q - Pc * u| ≤ Pc * (σ + ηT) := by
        rw [abs_le]; constructor <;> nlinarith
      have := abs_mul Mh (Q - Pc * u)
      have h2 : |Mh * (Q - Pc * u)| ≤ M * (Pc * (σ + ηT)) := by
        rw [this]; exact mul_le_mul hMh h1 (abs_nonneg _) hM
      have := (abs_le.1 h2).2
      nlinarith
    have hMhQ2 : Mh * (Pc * u) - M * (Pc * (σ + ηT)) ≤ Mh * Q := by
      have h1 : |Q - Pc * u| ≤ Pc * (σ + ηT) := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : |Mh * (Q - Pc * u)| ≤ M * (Pc * (σ + ηT)) := by
        rw [abs_mul]; exact mul_le_mul hMh h1 (abs_nonneg _) hM
      have := (abs_le.1 h2).1
      nlinarith
    have hMQ1 : M * Q ≤ M * (Pc * (u + σ + ηT)) := mul_le_mul_of_nonneg_left hQ2 hM
    have hMQ2 : M * (Pc * (u - σ - ηT)) ≤ M * Q := mul_le_mul_of_nonneg_left hQ1 hM
    have hI1 : Pc * (Mh * u - η * u) ≤ Pc * I1 := mul_le_mul_of_nonneg_left (by linarith [hI.1]) hPc
    have hI2 : Pc * I1 ≤ Pc * (η * u + Mh * u) := mul_le_mul_of_nonneg_left (by linarith) hPc
    constructor <;> nlinarith
  have h1 : Pc * (η * u + (4 * M * σ + (2 * M + 1) * ηT)) ≤ 3 * η * Q := by
    have h2 : Pc * (η * u) ≤ 2 * η * Q := by nlinarith
    have h3 : Pc * (4 * M * σ + (2 * M + 1) * ηT) ≤ η * Q := by
      have h4 : Pc * r ≤ Pc * u := mul_le_mul_of_nonneg_left hur hPc
      have h5 : Pc * (4 * M * σ + (2 * M + 1) * ηT) ≤ Pc * (η * r / 2) :=
        mul_le_mul_of_nonneg_left hsmall2 hPc
      nlinarith
    linarith
  calc |A - Mh * Q| ≤ |A - B| + |B - Mh * Q| := abs_sub_le _ _ _
    _ ≤ Err * Q + 3 * η * Q := add_le_add hAB (hBQ.trans h1)
    _ = (3 * η + Err) * Q := by ring

end PS
end GMS
