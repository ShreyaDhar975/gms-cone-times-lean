import GMSConeTimes.NBEst

/-!
# Theorem `thm-no-burger-conv`

**Theorem `thm-no-burger-conv`** (conditional on the imported results). With `M̂` the meander
law of `Imported.MeanderLimit`, for every bounded `1`-Lipschitz `F` on paths,
`E[F(Zⁿ|_{[−1,0]}) | X(1−n, 0)` has no burgers`] → ∫ F dM̂`.

FAITHFULNESS NOTES.
* The conditioning event is `{X(1−n,0)` burger-free`}`, the translate by one site of the paper's
  `{J > n} = {X(−n,−1)` burger-free`}`; this matches the indexing of `Zⁿ` (whose increments on
  `[−1,0]` are those of `Y_{1−n} … Y_0`). By translation invariance the two statements are
  equivalent up to replacing `Zⁿ` by the path of the shifted word, which is within `2/√n` of `Zⁿ`.
* Convergence is stated for bounded Lipschitz test functions (every bounded Lipschitz `F` is a
  multiple of a `1`-Lipschitz one); this characterizes convergence in law
  (`MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`).
* `M̂` is supplied by the imported `Imported.MeanderLimit` (Shimura's theorem).

Proof: see `PROGRESS_LOG.md` (direct approximation; no tightness/Prokhorov/Skorokhod needed).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

/-- `X(1−n, 0)` has no burgers. -/
def Jp (n : ℕ) : Set Seq := {X | (wL X n).burgers = []}

lemma measurableSet_Jp (n : ℕ) : MeasurableSet (Jp n) :=
  (depOn_window (a := 1 - n) (b := 0) (fun r => r.burgers = [])).measurableSet

lemma Jp_eq (n : ℕ) : Jp n = {X | tr 1 X ∈ Jn n} := by
  ext X
  simp only [Jp, Jn, Set.mem_ofPred_eq, window_tr]
  rw [show -(n : ℤ) + 1 = 1 - n by ring, show (-1 : ℤ) + 1 = 0 by ring]

/-- The good past (translated by one site). -/
def GoodP (n m : ℕ) (ζ ε ν : ℝ) : Set Seq :=
  {X | (window X (1 - m) 0).burgers = [] ∧
    (∀ j ∈ Finset.Icc 1 m, ((window X (1 - j) 0).length : ℝ) ≤ ζ * √(n : ℝ)) ∧
    (∀ b, ε * √(m : ℝ) ≤ cO (window X (1 - m) 0) b) ∧
    (cF (window X (1 - m) 0) : ℝ) ≤ (m : ℝ) ^ ν}

lemma depOn_GoodP (n m : ℕ) (ζ ε ν : ℝ) :
    DepOn (Finset.Icc (1 - (m : ℤ)) 0) (GoodP n m ζ ε ν) := by
  intro X X' h
  have hw : window X (1 - m) 0 = window X' (1 - m) 0 := window_eq_of_agree h
  have hw' : ∀ j ∈ Finset.Icc 1 m, window X (1 - j) 0 = window X' (1 - j) 0 :=
    fun j hj => window_eq_of_agree fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi hj ⊢; omega)
  simp only [GoodP, Set.mem_ofPred_eq, hw]
  exact and_congr_right' (and_congr_left'
    ⟨fun H j hj => hw' j hj ▸ H j hj, fun H j hj => (hw' j hj).symm ▸ H j hj⟩)

lemma Gm_anti {m m1 : ℕ} (h : m ≤ m1) (ζ : ℝ) (n : ℕ) : Gm m1 ζ n ⊆ Gm m ζ n := by
  rintro X ⟨h0, hw⟩
  refine ⟨?_, fun j hj => hw j (by simp only [Finset.mem_Icc] at hj ⊢; omega)⟩
  have hseg := window_split X h
  have := fun b => cB_le_uv (segment X (-(m1 : ℤ)) (-(m : ℤ) - 1)) (segment X (-(m : ℤ)) (-1)) b
  rw [← hseg] at this
  refine eq_nil_of_counts ?_ ?_
  · have h1 := this .H; simp only [cB, h0, List.count_nil] at h1; simpa [cB, window] using h1
  · have h1 := this .C; simp only [cB, h0, List.count_nil] at h1; simpa [cB, window] using h1

lemma Gm_tr (m : ℕ) (ζ : ℝ) (n : ℕ) : {X | tr 1 X ∈ Gm m ζ n} =
    {X | (window X (1 - m) 0).burgers = [] ∧
      ∀ j ∈ Finset.Icc 1 m, ((window X (1 - j) 0).length : ℝ) ≤ ζ * √(n : ℝ)} := by
  ext X
  simp only [Gm, Set.mem_ofPred_eq, window_tr]
  have e1 : -(m : ℤ) + 1 = 1 - m := by ring
  have e2 : (-1 : ℤ) + 1 = 0 := by ring
  rw [e1, e2]
  refine and_congr_right' (forall₂_congr fun j _ => ?_)
  rw [show -(j : ℤ) + 1 = 1 - j by ring]

lemma En_tr (m : ℕ) (ε : ℝ) : {X | tr 1 X ∈ En m ε} =
    {X | (window X (1 - m) 0).burgers = [] ∧ ∀ b, ε * √(m : ℝ) ≤ cO (window X (1 - m) 0) b} := by
  ext X
  simp only [En, Ef, Set.mem_ofPred_eq, window_tr]
  rw [show -(m : ℤ) + 1 = 1 - m by ring, show (-1 : ℤ) + 1 = 0 by ring]

lemma meas_tr1_inter {A B : Set Seq} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    mu p ({X | tr 1 X ∈ A} ∩ {X | tr 1 X ∈ B}) = mu p (A ∩ B) := by
  rw [← measure_tr_eq p 1 (hA.inter hB)]; rfl

lemma kk_add (a b : ℝ) : kk a + kk b = kk (a + b) := by simp [kk]

end PS
end GMS
