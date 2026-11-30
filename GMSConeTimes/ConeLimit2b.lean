import GMSConeTimes.ConeLimit2

/-!
# Theorem `thm-cone-limit`, item (2): maximal times

* `FT X m i`: `X_i = F` matched to the burger at `m` (`φ(i) = m`).
* `IsMaxFT n X α β m i`: `i` is a maximal flexible order time in `nI`, `I = (α, β)`
  (Definition `def-maximal`), with `φ(i) = m`.
* `maxF_exists`: if some `F`-time with `[φ(i), i] ⊆ nI` has `an ∈ [φ(i), i]`, then a maximal one
  with this property exists (the one with the smallest `φ`, by `excursion_laminar`).

**Imported hypothesis `Imported.MaximalRegular`** (a.s. properties of the correlated Brownian
motion used in the paper's proof of item (2); see `PROGRESS_LOG.md`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS

namespace Imported

/-- A.s. regularity of maximal cone times (M1–M5 of the plan in `PROGRESS_LOG.md`). -/
def MaximalRegular : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ᵐ ω ∂P',
      let Z := PS.ZB B p ω
      (∀ α a β : ℚ, α < a → a < β → ∃ t, IsMaximalConeTime Z (Ioo (α : ℝ) β) t ∧
          (vZ Z t < a ∧ (a : ℝ) < t) ∧
          (∀ t', IsMaximalConeTime Z (Ioo (α : ℝ) β) t' → (a : ℝ) ∈ Icc (vZ Z t') t' → t' = t) ∧
          ∀ ε > 0, ∃ r : ℚ, 0 < r ∧ PS.tauZ Z a r ≤ t ∧ t ≤ PS.tauZ Z a r + ε ∧
            vZ Z (PS.tauZ Z a r) - ε ≤ vZ Z t ∧ vZ Z t ≤ vZ Z (PS.tauZ Z a r)) ∧
      (∀ s, IsConeTime Z s → ∀ q : ℚ, s ≠ q ∧ vZ Z s ≠ q) ∧
      (∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s')

end Imported

namespace PS

open XA FS KR Sheffield.Proved.IS

/-- `X_i = F` and `φ(i) = m`. -/
def FT (X : Seq) (m i : ℤ) : Prop := X i = .flex ∧ IsMatch X m i

/-- `[m, i] ⊆ nI` with `I = (α, β)`. -/
def InNI (n : ℕ) (α β : ℝ) (m i : ℤ) : Prop := α * n < m ∧ (i : ℝ) < β * n

/-- `i` is a maximal flexible order time in `nI` (Definition `def-maximal`), `φ(i) = m`. -/
def IsMaxFT (n : ℕ) (X : Seq) (α β : ℝ) (m i : ℤ) : Prop :=
  FT X m i ∧ InNI n α β m i ∧ ¬ ∃ m' i', FT X m' i' ∧ InNI n α β m' i' ∧ m' < m ∧ i < i'

lemma maxF_exists {n : ℕ} {X : Seq} {α β a : ℝ} {m0 i0 : ℤ} (h0 : FT X m0 i0)
    (hI : InNI n α β m0 i0) (ha : (m0 : ℝ) ≤ a * n ∧ a * n ≤ i0) :
    ∃ m i, IsMaxFT n X α β m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i := by
  classical
  -- the candidates containing `an`
  set Pm : ℤ → Prop := fun m => ∃ i, FT X m i ∧ InNI n α β m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i
  obtain ⟨m, ⟨i, hFT, hIn, ham, hai⟩, hmin⟩ := Int.exists_least_of_bdd (P := Pm)
    ⟨⌊α * n⌋, fun z ⟨_, _, hz, _⟩ => by
      have := hz.1; exact Int.floor_le_iff.2 (by linarith [Int.lt_floor_add_one (α * n)])⟩
    ⟨m0, i0, h0, hI, ha⟩
  refine ⟨m, i, ⟨hFT, hIn, ?_⟩, ham, hai⟩
  rintro ⟨m', i', hFT', hIn', hmm, hii⟩
  have : m ≤ m' := hmin m' ⟨i', hFT', hIn', by
    have : (m' : ℝ) < m := by exact_mod_cast hmm
    linarith, by
    have : (i : ℝ) < i' := by exact_mod_cast hii
    linarith⟩
  omega

lemma maxF_unique {n : ℕ} {X : Seq} {α β a : ℝ} {m i m' i' : ℤ} (h : IsMaxFT n X α β m i)
    (ha : (m : ℝ) ≤ a * n ∧ a * n ≤ i) (h' : IsMaxFT n X α β m' i')
    (ha' : (m' : ℝ) ≤ a * n ∧ a * n ≤ i') : m = m' ∧ i = i' := by
  have hl := excursion_laminar h.1.2 h.1.1 h'.1.2 h'.1.1
  rcases hl with (hd | hd) | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have : (i : ℝ) < m' := by exact_mod_cast hd
    linarith [ha.2, ha'.1]
  · exfalso
    have : (i' : ℝ) < m := by exact_mod_cast hd
    linarith [ha.1, ha'.2]
  · -- `[m', i'] ⊆ [m, i]`; maximality of `i'` forces equality
    by_contra hne
    rcases eq_or_lt_of_le h1 with e1 | e1 <;> rcases eq_or_lt_of_le h2 with e2 | e2
    · exact hne ⟨e1, e2.symm⟩
    · subst e1
      have := Sheffield.isMatch_unique X h.1.2 h'.1.2
      omega
    · subst e2
      have := Sheffield.Proved.AM.isMatch_inj X h.1.2 h'.1.2
      omega
    · exact h'.2.2 ⟨m, i, h.1, h.2.1, e1, e2⟩
  · by_contra hne
    rcases eq_or_lt_of_le h1 with e1 | e1 <;> rcases eq_or_lt_of_le h2 with e2 | e2
    · exact hne ⟨e1.symm, e2⟩
    · subst e1
      have := Sheffield.isMatch_unique X h.1.2 h'.1.2
      omega
    · subst e2
      have := Sheffield.Proved.AM.isMatch_inj X h.1.2 h'.1.2
      omega
    · exact h.2.2 ⟨m', i', h'.1, h'.2.1, e1, e2⟩

end PS
end GMS
