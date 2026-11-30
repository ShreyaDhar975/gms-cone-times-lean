import GMSConeTimes.ConeLimit2b

/-!
# Theorem `thm-cone-limit`, item (2), and the theorem

`tMax n X α β a`: `n⁻¹ iₙ` for the maximal flexible order time `iₙ` in `nI` with
`an ∈ [φ(iₙ), iₙ]` (or `n⁻¹ ⌊an⌋` if there is none).

`lower_step`: the first step of the paper's proof (via `ιₙ^{a,r}`, items (3), (4) and
`excursion_laminar`). `cone_limit_2`: item (2). `thm_cone_limit`: the theorem.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

open scoped Classical in
/-- `tₙ` of item (2). -/
def tMax (n : ℕ) (X : Seq) (α β a : ℝ) : ℝ :=
  if h : ∃ q : ℤ × ℤ, IsMaxFT n X α β q.1 q.2 ∧ (q.1 : ℝ) ≤ a * n ∧ a * n ≤ q.2 then
    (h.choose.2 : ℝ) / n else (⌊a * n⌋ : ℝ) / n

lemma tMax_eq {n : ℕ} {X : Seq} {α β a : ℝ} {m i : ℤ} (h : IsMaxFT n X α β m i)
    (ha : (m : ℝ) ≤ a * n ∧ a * n ≤ i) : tMax n X α β a = (i : ℝ) / n := by
  classical
  have hex : ∃ q : ℤ × ℤ, IsMaxFT n X α β q.1 q.2 ∧ (q.1 : ℝ) ≤ a * n ∧ a * n ≤ q.2 :=
    ⟨(m, i), h, ha⟩
  unfold tMax
  rw [dif_pos hex]
  have := maxF_unique hex.choose_spec.1 hex.choose_spec.2 h ha
  rw [this.2]

/-- The maximal time containing a given `F`-excursion containing `an` dominates it. -/
lemma maxF_contains {n : ℕ} {X : Seq} {α β a : ℝ} {m0 i0 m i : ℤ} (h0 : FT X m0 i0)
    (hI0 : InNI n α β m0 i0) (ha0 : (m0 : ℝ) ≤ a * n ∧ a * n ≤ i0) (h : IsMaxFT n X α β m i)
    (ha : (m : ℝ) ≤ a * n ∧ a * n ≤ i) : m ≤ m0 ∧ i0 ≤ i := by
  rcases excursion_laminar h.1.2 h.1.1 h0.2 h0.1 with (hd | hd) | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have : (i : ℝ) < m0 := by exact_mod_cast hd
    linarith [ha.2, ha0.1]
  · exfalso
    have : (i0 : ℝ) < m := by exact_mod_cast hd
    linarith [ha.1, ha0.2]
  · exact ⟨h1, h2⟩
  · -- `[m, i] ⊆ [m0, i0]`: equality or a contradiction with maximality
    rcases eq_or_lt_of_le h1 with e1 | e1
    · subst e1
      have := Sheffield.isMatch_unique X h0.2 h.1.2
      exact ⟨le_rfl, this.le⟩
    · rcases eq_or_lt_of_le h2 with e2 | e2
      · subst e2
        have := Sheffield.Proved.AM.isMatch_inj X h0.2 h.1.2
        omega
      · exact absurd ⟨m0, i0, h0, hI0, e1, e2⟩ h.2.2

end PS
end GMS
