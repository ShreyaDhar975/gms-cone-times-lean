import GMSConeTimes.AppInit
import GMSConeTimes.RevCond

/-!
# Appendix A: the analogue of Lemma `prop-reverse-cond-regularity`

**`reverse_cond_regB`.** For `λ ∈ (0,1/2)` and `q ∈ (0,1)` there are `ε > 0` and `n_*` such that
`P(EnO m ε | I > n) ≥ 1 − q` for `n ≥ n_*` and `λ ≤ m/n ≤ 1 − λ`.

Proof as for `reverse_cond_reg` (Bayes with `top_boundB`, `bottom_boundB`), reading forward. The
past word `X(1,m)` of `{I > n}` has no orders at all, so no few-`F` condition is needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The analogue of Lemma `prop-reverse-cond-regularity`** (conditional on the imported
results). -/
theorem reverse_cond_regB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {lam q : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) (hq0 : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      (1 - q) * (mu p (JnO n)).toReal ≤ (mu p (EnO m ε ∩ JnO n)).toReal := by
  obtain ⟨ε0, hε0, hreg⟩ := ancestor_reg Shi Shi2 Sup MU MC B hB hind p hp0 hp
    (q := 1 / 2) (by norm_num)
  obtain ⟨m1, hreg1⟩ := eventually_atTop.1 (hreg ε0 hε0 le_rfl)
  obtain ⟨ρ, hρ, hρ1, n1, htop⟩ := top_boundB B hB hind p hp MU MC Sup hlam0 hlam hε0
  set β := q * ρ / 4
  have hβ : 0 < β := by positivity
  obtain ⟨ζ, hζ, n2, hbot⟩ := bottom_boundB B hB hind p hp MC hβ hlam0 hlam
  refine ⟨ζ, hζ, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, (max m1 1 : ℝ) ≤ lam * n := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlam0
    exact this.eventually_ge_atTop _
  obtain ⟨n5, hn5⟩ := eventually_atTop.1 hlarge
  refine ⟨max (max n1 n2) n5, fun n hn m hm1' hm2' => ?_⟩
  have hnn1 : n1 ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hnn2 : n2 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hnn5 : n5 ≤ n := le_of_max_le_right hn
  have hml : (max m1 1 : ℝ) ≤ m := (hn5 n hnn5).trans hm1'
  have hmm1 : m1 ≤ m := by
    have : (m1 : ℝ) ≤ m := (le_max_left _ _).trans hml
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := (le_max_right _ _).trans hml
    exact_mod_cast this
  obtain ⟨hmn, -, -⟩ := _root_.GMS.PS.range_facts hlam0 hm1' hm2'
  set S2 : Set Reduced := {r | r.orders = [] ∧ ∃ b, (cB r b : ℝ) < ζ * √(m : ℝ)}
  set S3 : Set Reduced := {r | EfO m ε0 r}
  have hRr : ∀ r, ∀ X ∈ RrO m r, window X 1 m = r := fun r X hX => hX
  have h2 : 1 * (mu p (JnO n ∩ RSO m S2)).toReal ≤ β * (mu p (Set.univ ∩ RSO m S2)).toReal :=
    sum_compareO m S2 MeasurableSet.univ (measurableSet_JnO n) zero_le_one hβ.le
      fun r ⟨_, hrO⟩ => by
        rw [one_mul, Set.univ_inter]
        exact hbot n hnn2 m hm1' hm2' (RrO m r) (depOn_RrO m r) r (hRr r) hrO
  have h3 : ρ * (mu p (Set.univ ∩ RSO m S3)).toReal ≤ 1 * (mu p (JnO n ∩ RSO m S3)).toReal :=
    sum_compareO m S3 (measurableSet_JnO n) MeasurableSet.univ hρ.le zero_le_one
      fun r ⟨hr0, hrO⟩ => by
        rw [one_mul, Set.univ_inter]
        exact htop n hnn1 m hm1' hm2' (RrO m r) (depOn_RrO m r) r (hRr r) hr0 hrO
  have hcov : JnO n \ EnO m ζ ⊆ JnO n ∩ RSO m S2 := by
    rintro X ⟨hX, hE⟩
    have hm0 := JnO_sub hmn hX
    simp only [JnO, Set.mem_ofPred_eq] at hm0
    refine ⟨hX, hm0, ?_⟩
    by_contra hall
    push Not at hall
    exact hE ⟨hm0, hall⟩
  have hS2J : Set.univ ∩ RSO m S2 ⊆ JnO m := fun X ⟨_, hX⟩ => hX.1
  have hS3 : Set.univ ∩ RSO m S3 = EnO m ε0 := by ext X; simp [RSO, S3, EnO]
  set J := (mu p (JnO n)).toReal
  set Jm := (mu p (JnO m)).toReal
  have hbad : (mu p (JnO n \ EnO m ζ)).toReal ≤ β * Jm := by
    have h1 : (mu p (JnO n \ EnO m ζ)).toReal ≤ (mu p (JnO n ∩ RSO m S2)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcov)
    have h4 : (mu p (Set.univ ∩ RSO m S2)).toReal ≤ Jm :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hS2J)
    have := mul_le_mul_of_nonneg_left h4 hβ.le
    rw [one_mul] at h2
    linarith
  have hJ : ρ * (1 / 2 * Jm) ≤ J := by
    have hEm : 1 / 2 * Jm ≤ (mu p (EnO m ε0)).toReal := by
      have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [← e]; exact hreg1 m hmm1
    rw [hS3, one_mul] at h3
    have h5 : (mu p (JnO n ∩ RSO m S3)).toReal ≤ J :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have := mul_le_mul_of_nonneg_left hEm hρ.le
    linarith
  have hsplit := PS.real_split (p := p) (JnO n) (EnO m ζ) (measurableSet_EnO m ζ)
  have hinter : (mu p (JnO n ∩ EnO m ζ)).toReal = (mu p (EnO m ζ ∩ JnO n)).toReal := by
    rw [Set.inter_comm]
  have hβJ : β * Jm ≤ q / 2 * J := by
    have e : β * Jm = q / 2 * (ρ * (1 / 2 * Jm)) := by simp only [β]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left hJ (by positivity)
  have hqJ : 0 ≤ q * J := by positivity
  linarith

end AO
end GMS
