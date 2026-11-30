import GMSConeTimes.AppPosStack

/-!
# Appendix A: **Proposition `prop-ancestor-reg`**

`E_n(ε)` (`EnO n ε`): `X(1,n)` has no orders and at least `ε√n` burgers of each type.

* `F_inductB` (analogue of `prop-F-induct`): if `P(E_m(ε) | I > m) ≥ q₀` for some large `m`
  with `λ ≤ m/n ≤ 1 − λ`, then `P(E_n(ε) | I > n) ≥ 1 − q`.
* **`ancestor_reg`** (`lim_{ε→0} liminf_n P(E_n(ε) | I > n) = 1`): for every `q > 0` there is
  `ε₀ > 0` with `P(E_n(ε)) ≥ (1 − q) P(I > n)` for `ε ∈ (0, ε₀]` and all large `n`.

Proofs as for `F_induct` and `F_regularity`, reading the word forward: the past is
`X(1,m)` (`pos_stackB`, `top_boundB`, `bottom_boundB`, `regSubB`). No few-`F` event is needed
(the past is order-free), so neither `prop-few-F` nor `prop-X-asymp` enters here.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {p : unitInterval}

/-! ### Summing over realizations of the past `X(1,m)` -/

def RrO (m : ℕ) (r : Reduced) : Set Seq := {X | window X 1 m = r}

def RSO (m : ℕ) (S : Set Reduced) : Set Seq := {X | window X 1 m ∈ S}

lemma depOn_RrO (m : ℕ) (r : Reduced) : DepOn (Finset.Icc 1 (m : ℤ)) (RrO m r) :=
  depOn_window (a := 1) (b := (m : ℤ)) (fun w => w = r)

lemma measurableSet_RrO (m : ℕ) (r : Reduced) : MeasurableSet (RrO m r) :=
  (depOn_RrO m r).measurableSet

lemma measure_inter_RSO (m : ℕ) (S : Set Reduced) {A : Set Seq} (hA : MeasurableSet A) :
    mu p (A ∩ RSO m S) = ∑' r : S, mu p (A ∩ RrO m r) := by
  have e : A ∩ RSO m S = ⋃ r : S, A ∩ RrO m r := by
    ext X
    simp only [Set.mem_inter_iff, RSO, RrO, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hX, hS⟩; exact ⟨⟨_, hS⟩, hX, rfl⟩
    · rintro ⟨r, hX, hr⟩; exact ⟨hX, hr ▸ r.2⟩
  rw [e]
  refine measure_iUnion (fun r r' hne => Set.disjoint_left.2 fun X h1 h2 => hne ?_)
    (fun r => hA.inter (measurableSet_RrO m r))
  exact Subtype.ext (h1.2.symm.trans h2.2)

lemma sum_compareO (m : ℕ) (S : Set Reduced) {A B : Set Seq} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h : ∀ r ∈ S, c1 * (mu p (B ∩ RrO m r)).toReal ≤ c2 * (mu p (A ∩ RrO m r)).toReal) :
    c1 * (mu p (B ∩ RSO m S)).toReal ≤ c2 * (mu p (A ∩ RSO m S)).toReal := by
  have hE : ENNReal.ofReal c1 * mu p (B ∩ RSO m S) ≤ ENNReal.ofReal c2 * mu p (A ∩ RSO m S) := by
    rw [measure_inter_RSO m S hA, measure_inter_RSO m S hB, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    have h1 := ENNReal.ofReal_le_ofReal (h r r.2)
    rwa [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc2, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hE
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc1,
    ENNReal.toReal_ofReal hc2] at this

lemma measurableSet_JnO (n : ℕ) : MeasurableSet (JnO n) :=
  (depOn_window (a := 1) (b := (n : ℤ)) (fun r => r.orders = [])).measurableSet

lemma measurableSet_EnO (n : ℕ) (ε : ℝ) : MeasurableSet (EnO n ε) :=
  (depOn_window (a := 1) (b := (n : ℤ)) (fun r => EfO n ε r)).measurableSet

lemma JnO_sub {m n : ℕ} (hmn : m ≤ n) : JnO n ⊆ JnO m := fun X hX => by
  by_contra h
  exact orders_ne_nil_mono h (by exact_mod_cast hmn) hX

lemma EnO_anti (n : ℕ) {ε ε' : ℝ} (h : ε ≤ ε') : EnO n ε' ⊆ EnO n ε := fun X hX =>
  ⟨hX.1, fun b => le_trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (hX.2 b)⟩

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The analogue of Lemma `prop-F-induct`.** -/
theorem F_inductB (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (Sup : Imported.BMSupport) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (hp : (p : ℝ) < 1 / 2) {q0 q : ℝ} (hq00 : 0 < q0) (hq01 : q0 ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∃ m0 : ℕ, ∀ m n : ℕ, m0 ≤ m →
      lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      q0 * (mu p (JnO m)).toReal ≤ (mu p (EnO m ε)).toReal →
      (1 - q) * (mu p (JnO n)).toReal ≤ (mu p (EnO n ε)).toReal := by
  obtain ⟨δ0, hδ0, hpos⟩ := pos_stackB B hB hind p hp MU MC Sup (q := q / 2) (by positivity)
    (by linarith) hlam0 hlam
  refine ⟨δ0, hδ0, fun ε hε hεδ => ?_⟩
  obtain ⟨ρ, hρ, hρ1, n1, htop⟩ := top_boundB B hB hind p hp MU MC Sup hlam0 hlam hε
  set β := q * q0 * ρ / 8
  have hβ : 0 < β := by positivity
  obtain ⟨ζ, hζ, n2, hbot⟩ := bottom_boundB B hB hind p hp MC hβ hlam0 hlam
  obtain ⟨n3, hps⟩ := hpos ε hε hεδ ζ hζ
  refine ⟨max (max n1 n2) (max n3 1), fun m n hm hm1 hm2 ha => ?_⟩
  have hmn1 : n1 ≤ m := le_of_max_le_left (le_of_max_le_left hm)
  have hmn2 : n2 ≤ m := le_of_max_le_right (le_of_max_le_left hm)
  have hmn3 : n3 ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  obtain ⟨hmn, -, -⟩ := range_facts hlam0 hm1 hm2
  set S1 : Set Reduced := {r | r.orders = [] ∧ ∀ b, ζ * √(m : ℝ) ≤ cB r b}
  set S2 : Set Reduced := {r | r.orders = [] ∧ ∃ b, (cB r b : ℝ) < ζ * √(m : ℝ)}
  set S3 : Set Reduced := {r | r.orders = [] ∧ ∀ b, ε * √(m : ℝ) ≤ cB r b}
  have hRr : ∀ r, ∀ X ∈ RrO m r, window X 1 m = r := fun r X hX => hX
  have h1 : (1 - q / 2) * (mu p (JnO n ∩ RSO m S1)).toReal ≤
      1 * (mu p (EnO n ε ∩ RSO m S1)).toReal :=
    sum_compareO m S1 (measurableSet_EnO n ε) (measurableSet_JnO n) (by linarith) zero_le_one
      fun r ⟨hr0, hrB⟩ => by
        rw [one_mul, Set.inter_comm, Set.inter_comm (EnO n ε)]
        rw [Set.inter_comm (RrO m r), Set.inter_comm (RrO m r)]
        exact hps n (hmn3.trans hmn) m hm1 hm2 (RrO m r) (depOn_RrO m r) r (hRr r) hr0 hrB
  have h2 : 1 * (mu p (JnO n ∩ RSO m S2)).toReal ≤ β * (mu p (Set.univ ∩ RSO m S2)).toReal :=
    sum_compareO m S2 MeasurableSet.univ (measurableSet_JnO n) zero_le_one hβ.le
      fun r ⟨_, hrB⟩ => by
        rw [one_mul, Set.univ_inter]
        exact hbot n (hmn2.trans hmn) m hm1 hm2 (RrO m r) (depOn_RrO m r) r (hRr r) hrB
  have h3 : ρ * (mu p (Set.univ ∩ RSO m S3)).toReal ≤ 1 * (mu p (JnO n ∩ RSO m S3)).toReal :=
    sum_compareO m S3 (measurableSet_JnO n) MeasurableSet.univ hρ.le zero_le_one
      fun r ⟨hr0, hrB⟩ => by
        rw [one_mul, Set.univ_inter]
        exact htop n (hmn1.trans hmn) m hm1 hm2 (RrO m r) (depOn_RrO m r) r (hRr r) hr0 hrB
  have hcov : JnO n ⊆ (JnO n ∩ RSO m S1) ∪ (JnO n ∩ RSO m S2) := by
    intro X hX
    have hm0 := JnO_sub hmn hX
    simp only [JnO, Set.mem_ofPred_eq] at hm0
    by_cases hall : ∀ b, ζ * √(m : ℝ) ≤ cB (window X 1 m) b
    · exact Or.inl ⟨hX, hm0, hall⟩
    · push Not at hall
      exact Or.inr ⟨hX, hm0, hall⟩
  have hS2J : Set.univ ∩ RSO m S2 ⊆ JnO m := fun X ⟨_, hX⟩ => hX.1
  have hEm : EnO m ε ⊆ Set.univ ∩ RSO m S3 := fun X hX => ⟨trivial, hX.1, hX.2⟩
  set J := (mu p (JnO n)).toReal
  set Jm := (mu p (JnO m)).toReal
  set E := (mu p (EnO n ε)).toReal
  set Em := (mu p (EnO m ε)).toReal
  set a1 := (mu p (JnO n ∩ RSO m S1)).toReal
  set a2 := (mu p (JnO n ∩ RSO m S2)).toReal
  set s2 := (mu p (Set.univ ∩ RSO m S2)).toReal
  set s3 := (mu p (Set.univ ∩ RSO m S3)).toReal
  have hcovR : J ≤ a1 + a2 := by
    simp only [J, a1, a2, ← measureReal_def]
    exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
  have hs2 : s2 ≤ Jm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hS2J)
  have hEmR : Em ≤ s3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hEm)
  have hs3 : (mu p (JnO n ∩ RSO m S3)).toReal ≤ J :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hE1 : (mu p (EnO n ε ∩ RSO m S1)).toReal ≤ E :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hJm0 : 0 ≤ Jm := ENNReal.toReal_nonneg
  have k1 : ρ * (q0 * Jm) ≤ J := by
    have h0 : q0 * Jm ≤ s3 := ha.trans hEmR
    have h3' : ρ * s3 ≤ J := by
      have := h3; rw [one_mul] at this; exact this.trans hs3
    exact (mul_le_mul_of_nonneg_left h0 hρ.le).trans h3'
  have k2 : a2 ≤ q / 8 * J := by
    have h2' : a2 ≤ β * Jm := by
      have := h2; rw [one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hs2 hβ.le)
    have e : β * Jm = q / 8 * (ρ * (q0 * Jm)) := by simp only [β]; ring
    have : q / 8 * (ρ * (q0 * Jm)) ≤ q / 8 * J := mul_le_mul_of_nonneg_left k1 (by positivity)
    linarith
  have k3 : (1 - q / 8) * J ≤ a1 := by linarith
  have k4 : (1 - q / 2) * ((1 - q / 8) * J) ≤ E := by
    have h1' : (1 - q / 2) * a1 ≤ E := by
      have := h1; rw [one_mul] at this; exact this.trans hE1
    exact (mul_le_mul_of_nonneg_left k3 (by linarith)).trans h1'
  have e7 : (1 - q / 2) * ((1 - q / 8) * J) = (1 - q) * J + (3 * q / 8 * J + q ^ 2 / 16 * J) := by
    ring
  have : 0 ≤ 3 * q / 8 * J + q ^ 2 / 16 * J := by positivity
  linarith

/-- **Proposition `prop-ancestor-reg`** (conditional on the imported results). -/
theorem ancestor_reg (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {q : ℝ} (hq : 0 < q) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ᶠ n : ℕ in atTop,
      (1 - q) * (mu p {X | (window X 1 n).orders = []}).toReal ≤
        (mu p {X | EfO n ε (window X 1 n)}).toReal := by
  obtain ⟨q0, hq0, hq01, εs, hεs, hsub⟩ := regSubB Shi Shi2 Sup MC B hB hind p hp0 hp
  set q' := min q ((1 - q0) / 2)
  have hq' : 0 < q' := lt_min hq (by linarith)
  have hq'1 : q' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq'q0 : q0 ≤ 1 - q' := by have := min_le_right q ((1 - q0) / 2); linarith
  obtain ⟨ε1, hε1, hind'⟩ := F_inductB MU MC Sup B hB hind p hp hq0 hq01.le hq'
    hq'1 (lam := 1 / 4) (by norm_num) (by norm_num)
  set ε0 := min εs ε1
  have hε0 : 0 < ε0 := lt_min hεs hε1
  refine ⟨ε0, hε0, fun ε hε hεε => ?_⟩
  obtain ⟨m0, hm0⟩ := hind' ε0 hε0 (min_le_right _ _)
  obtain ⟨m, hm, ha⟩ := hsub ε0 hε0 (min_le_left _ _) (max m0 1)
  have hmm0 : m0 ≤ m := le_of_max_le_left hm
  have ha' : q0 * (mu p (JnO m)).toReal ≤ (mu p (EnO m ε0)).toReal := ha
  have key : ∀ n : ℕ, 4 * m ≤ 3 * n →
      (1 - q') * (mu p (JnO n)).toReal ≤ (mu p (EnO n ε0)).toReal := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hsmall : n ≤ 4 * m
      · refine hm0 m n hmm0 ?_ ?_ ha'
        · have : (n : ℝ) ≤ 4 * m := by exact_mod_cast hsmall
          linarith
        · have : (4 * m : ℝ) ≤ 3 * n := by exact_mod_cast hn
          linarith
      · push Not at hsmall
        set m' := n / 2
        have hm'n : m' < n := by omega
        have hih := ih m' hm'n (by omega)
        refine hm0 m' n (hmm0.trans (by omega)) ?_ ?_ ?_
        · have : n ≤ 4 * m' := by omega
          have : (n : ℝ) ≤ 4 * m' := by exact_mod_cast this
          linarith
        · have : 4 * m' ≤ 3 * n := by omega
          have : (4 * m' : ℝ) ≤ 3 * n := by exact_mod_cast this
          linarith
        · have h0 : 0 ≤ (mu p (JnO m')).toReal := ENNReal.toReal_nonneg
          exact (mul_le_mul_of_nonneg_right hq'q0 h0).trans hih
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  have h1 := key n (by omega)
  have h2 : (mu p (EnO n ε0)).toReal ≤ (mu p (EnO n ε)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (EnO_anti n hεε))
  have h3 : (1 - q) * (mu p (JnO n)).toReal ≤ (1 - q') * (mu p (JnO n)).toReal :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left q ((1 - q0) / 2)]) ENNReal.toReal_nonneg
  exact h3.trans (h1.trans h2)

end AO
end GMS
