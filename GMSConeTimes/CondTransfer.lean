import GMSConeTimes.CondDefs
import GMSConeTimes.RevCond

/-!
# Corollary `prop-cone-limit-no-burger`: a bounded-density transfer

`transfer_J`: for `λ n ≤ m ≤ (1 − λ) n` and an event `A` of the far past `X_{≤ −m−1}`,
`P(A ∩ {J > n}) ≤ (q + P(A)/ρ) P(J > n)`. Proof: by Lemma `prop-reverse-cond-regularity`
(`reverse_cond_reg`) the good event `E_m(ε)` (no burgers and `≥ ε√m` orders of each type in
`X(−m,−1)`) has conditional probability `≥ 1 − q`; `A` is independent of `E_m(ε)`; and by
`top_bound` `P(J > n) ≥ ρ P(E_m(ε))`.

`cond_transfer`: the same with the conditioning `Jp n` of `no_burger_conv` and `m = ⌊ζ n⌋`: for
events `A` of `X_{≤ −⌊ζn⌋}`, `P(A | Jp n) ≤ q + P(A)/ρ`. This replaces the paper's use of the
conditional law of the past given `X(−ζn, 0)` (whose stated form, `prop-cond-law-conv`, is false).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma measureReal_inter_indep (p : unitInterval) {m : ℕ} {A C : Set Seq} (hA : MeasurableSet A)
    (hAdep : ∀ X X' : Seq, (∀ i ≤ -(m : ℤ) - 1, X i = X' i) → (X ∈ A ↔ X' ∈ A))
    (hC : DepOn (Finset.Icc (-(m : ℤ)) (-1)) C) (hCm : MeasurableSet C) :
    (mu p (A ∩ C)).toReal = (mu p A).toReal * (mu p C).toReal := by
  classical
  have h := integral_indep_past p (-(m : ℤ) - 1) (T := Finset.Icc (-(m : ℤ)) (-1))
    (fun i hi => by simp only [Finset.mem_Icc] at hi; omega) hC (Ψ := A.indicator 1)
    (measurable_one.indicator hA) (fun X X' h => by
      by_cases hX : X ∈ A
      · have hX' : X' ∈ A := (hAdep X X' h).1 hX
        simp [Set.indicator_of_mem hX, Set.indicator_of_mem hX']
      · have hX' : X' ∉ A := fun h' => hX ((hAdep X X' h).2 h')
        simp [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX'])
  rw [integral_indicator_one hA, integral_indicator_one hA, measureReal_restrict_apply hA] at h
  simpa only [measureReal_def] using h

set_option maxHeartbeats 800000 in
/-- The transfer in the `J > n` convention. -/
theorem transfer_J (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {lam q : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ A : Set Seq, MeasurableSet A →
        (∀ X X' : Seq, (∀ i ≤ -(m : ℤ) - 1, X i = X' i) → (X ∈ A ↔ X' ∈ A)) →
        (mu p (A ∩ Jn n)).toReal ≤ (q + (mu p A).toReal / ρ) * (mu p (Jn n)).toReal := by
  obtain ⟨ε, hε, n0, hrev⟩ := reverse_cond_reg Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
    hlam0 hlam hq0 hq1
  obtain ⟨ρ, hρ, -, n1, htop⟩ := top_bound B hB hind p hp MU MC Sup hlam0 hlam hε
  refine ⟨ρ, hρ, max n0 n1, fun n hn m hm1 hm2 A hA hAdep => ?_⟩
  have hn0 : n0 ≤ n := le_of_max_le_left hn
  have hn1 : n1 ≤ n := le_of_max_le_right hn
  set S3 : Set Reduced := {r | Ef m ε r}
  have hRr : ∀ r, ∀ X ∈ Rr m r, window X (-(m : ℤ)) (-1) = r := fun r X hX => hX
  have h3 : ρ * (mu p (Set.univ ∩ RS m S3)).toReal ≤ 1 * (mu p (Jn n ∩ RS m S3)).toReal :=
    sum_compare m S3 (measurableSet_Jn n) MeasurableSet.univ hρ.le zero_le_one
      fun r ⟨hr0, hrO⟩ => by
        rw [one_mul, Set.univ_inter]
        exact htop n hn1 m hm1 hm2 (Rr m r) (depOn_Rr m r) r (hRr r) hr0 hrO
  have hS3 : RS m S3 = En m ε := by ext X; simp [RS, S3, En]
  rw [Set.univ_inter, hS3, one_mul] at h3
  have hEdep : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (En m ε) :=
    depOn_window (a := -(m : ℤ)) (b := -1) (fun r => Ef m ε r)
  have hAE := measureReal_inter_indep p hA hAdep hEdep (measurableSet_En m ε)
  set J := (mu p (Jn n)).toReal
  set E := (mu p (En m ε)).toReal
  set a := (mu p A).toReal
  have hJE : (mu p (Jn n ∩ En m ε)).toReal ≤ J :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hrv := hrev n hn0 m hm1 hm2
  have hinter : (mu p (En m ε ∩ Jn n)).toReal = (mu p (Jn n ∩ En m ε)).toReal := by
    rw [Set.inter_comm]
  have hsplit := real_split (p := p) (Jn n) (En m ε) (measurableSet_En m ε)
  have hcov : A ∩ Jn n ⊆ (A ∩ En m ε) ∪ (Jn n \ En m ε) := by
    rintro X ⟨hXA, hXJ⟩
    by_cases hXE : X ∈ En m ε
    · exact Or.inl ⟨hXA, hXE⟩
    · exact Or.inr ⟨hXJ, hXE⟩
  have hle : (mu p (A ∩ Jn n)).toReal ≤ (mu p (A ∩ En m ε)).toReal +
      (mu p (Jn n \ En m ε)).toReal := by
    simp only [← measureReal_def]
    exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hEJ : E ≤ J / ρ := by rw [le_div_iff₀ hρ]; linarith
  have h1 : a * E ≤ a * (J / ρ) := mul_le_mul_of_nonneg_left hEJ ha0
  have e : (q + a / ρ) * J = q * J + a * (J / ρ) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
/-- **Transfer to the conditioned law** (`Jp` convention, `m = ⌊ζ n⌋`). -/
theorem cond_transfer (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {ζ q : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < 1 / 2) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : Set Seq, MeasurableSet A →
      (∀ X X' : Seq, (∀ i ≤ -(⌊ζ * n⌋₊ : ℤ), X i = X' i) → (X ∈ A ↔ X' ∈ A)) →
      (mu p (A ∩ Jp n)).toReal ≤ (q + (mu p A).toReal / ρ) * (mu p (Jp n)).toReal := by
  obtain ⟨ρ, hρ, n0, hT⟩ := transfer_J Shi Shi2 Sup NotMin MU MC B hB hind p hp0 hp
    (lam := ζ / 2) (by positivity) (by linarith) hq0 hq1
  refine ⟨ρ, hρ, max n0 (⌈2 / ζ⌉₊ + 1), fun n hn A hA hAdep => ?_⟩
  have hn0 : n0 ≤ n := le_of_max_le_left hn
  have hn2 : ⌈2 / ζ⌉₊ + 1 ≤ n := le_of_max_le_right hn
  set m := ⌊ζ * n⌋₊
  have hnr : 2 / ζ ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 / ζ)
    have h2 : ((⌈2 / ζ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ _).trans hn2
    linarith
  have hζn : 2 ≤ ζ * n := by rw [div_le_iff₀ hζ0] at hnr; linarith
  have hm1 : ζ / 2 * n ≤ m := by
    have := Nat.lt_floor_add_one (ζ * n)
    nlinarith
  have hm2 : (m : ℝ) ≤ (1 - ζ / 2) * n := by
    have := Nat.floor_le (show 0 ≤ ζ * n by positivity)
    have hn0' : (0 : ℝ) ≤ n := by positivity
    nlinarith
  set A' : Set Seq := {Y | tr (-1) Y ∈ A}
  have hA' : MeasurableSet A' := hA.preimage (measurable_tr (-1))
  have hA'dep : ∀ X X' : Seq, (∀ i ≤ -(m : ℤ) - 1, X i = X' i) → (X ∈ A' ↔ X' ∈ A') :=
    fun X X' h => hAdep (tr (-1) X) (tr (-1) X') fun i hi => by
      simp only [tr]; exact h _ (by omega)
  have hT' := hT n hn0 m hm1 hm2 A' hA' hA'dep
  have htt : ∀ X : Seq, tr (-1) (tr 1 X) = X := fun X => by
    funext i; simp only [tr]; congr 1; ring
  have e1 : A ∩ Jp n = {X | tr 1 X ∈ A' ∩ Jn n} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A', htt, Jp_eq]
  have e2 : mu p (A ∩ Jp n) = mu p (A' ∩ Jn n) := by
    rw [e1, measure_tr_eq p 1 (hA'.inter (measurableSet_Jn n))]
  have e3 : mu p (Jp n) = mu p (Jn n) := by
    rw [Jp_eq, measure_tr_eq p 1 (measurableSet_Jn n)]
  have e4 : mu p A' = mu p A := measure_tr_eq p (-1) hA
  rw [e2, e3, ← e4]
  exact hT'

end PS
end GMS
