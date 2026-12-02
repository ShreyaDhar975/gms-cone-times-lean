import GMSConeTimes.LoopSum

/-!
# §2.4: classification of bubbles; the limits `eqn-full-conv` and `eqn-in-conv`

For a loop index sequence `Jⁿ` with `θⁿ = θ_{Jⁿ}` and `ιⁿ = ι_{Jⁿ}` approximating a run start `σ`
and its predecessor:
* `Good.class_I`: eventually `Iₜⁿ ∈ I_{Jⁿ}` iff `t ∈ Tⱼ`, i.e. `u(t) < v(σ)`. This uses
  `iset_dir`, `φ_*(Iₜⁿ)/n → u(t)` and `Imported.LoopRegular.uv`.
* **`Good.areaInf_tendsto`** (`eqn-full-conv`):
  `n⁻¹ Area(M_{Jⁿ}^∞) → Σ_{t ∈ Σⱼ} (t − v(t))`.
* **`Good.areaIn_tendsto`** (`eqn-in-conv`):
  `n⁻¹ Area(M_{Jⁿ}^{in}) → Σ_{t ∈ Σⱼ^{in}} (t − v(t))`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-- The classification of `Iⱼ` (Lemma `prop-extra-bubbles-discrete`). -/
def InI (X : Seq) (θ i : ℤ) : Prop := fdir X i = fdir X θ ∧ phiStar X i < mOf X θ

lemma Good.class_I (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ι θ : ℕ → ℤ}
    (S : SwitchApprox Z Xs (predC Z σ) σ ι θ) {t : ℝ} (ht : t ∈ MaxC Z σ) {It : ℕ → ℤ}
    (M : MaxApprox Z Xs θ t It) :
    ∀ᶠ n in atTop, (InI (Xs n) (θ n) (It n) ↔ uZ Z t < vZ Z σ) := by
  have huv := G.uv σ hs t ht
  have hlim := M.limu.sub S.limQm
  rcases lt_or_gt_of_ne huv with h | h
  · filter_upwards [hlim.eventually (gt_mem_nhds (sub_neg.2 h)), M.ev, S.ev,
      eventually_ge_atTop 1] with n h1 h2 h3 hn
    have hn0 := nat_pos_of_ge hn
    have hlt : phiStar (Xs n) (It n) < mOf (Xs n) (θ n) := by
      have : (phiStar (Xs n) (It n) : ℝ) / n < (mOf (Xs n) (θ n) : ℝ) / n := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn0).1 this
    simp only [h, iff_true]
    exact ⟨iset_dir h3.2.1.1.1 h2 hlt, hlt⟩
  · filter_upwards [hlim.eventually (lt_mem_nhds (sub_pos.2 h)), eventually_ge_atTop 1]
      with n h1 hn
    have hn0 := nat_pos_of_ge hn
    have hlt : mOf (Xs n) (θ n) < phiStar (Xs n) (It n) := by
      have : (mOf (Xs n) (θ n) : ℝ) / n < (phiStar (Xs n) (It n) : ℝ) / n := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn0).1 this
    simp only [InI, not_lt.2 h.le, iff_false, not_and]
    intro _; omega

lemma bdir_eq_iff {s t : ℝ} : bdir Z s = bdir Z t ↔ (IsLeftConeTime Z s ↔ IsLeftConeTime Z t) := by
  unfold bdir
  by_cases hs : IsLeftConeTime Z s <;> by_cases ht : IsLeftConeTime Z t <;> simp_all

/-- Indicators of subsets of `MaxC σ` are summable. -/
lemma Good.summable_ind (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) (A : Set ℝ)
    (hA : A ⊆ MaxC Z σ) : Summable (A.indicator (fun t => t - vZ Z t)) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (G.hasSum_maxC hs).summable
  · by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h]; exact (sub_pos.2 (vZ_lt' G.reg (hA h).1)).le
    · rw [Set.indicator_of_notMem h]
  · by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hA h)]
    · rw [Set.indicator_of_notMem h]
      by_cases h' : t ∈ MaxC Z σ
      · rw [Set.indicator_of_mem h']; exact (sub_pos.2 (vZ_lt' G.reg h'.1)).le
      · rw [Set.indicator_of_notMem h']

/-- Splitting a sum over a disjoint union. -/
lemma tsum_ind_split {A B C : Set ℝ} {g : ℝ → ℝ} (hA : ∀ t, t ∈ A ↔ t ∈ B ∨ t ∈ C)
    (hBC : ∀ t, t ∈ B → t ∉ C) (hB : Summable (B.indicator g)) (hC : Summable (C.indicator g)) :
    ∑' t, A.indicator g t = ∑' t, B.indicator g t + ∑' t, C.indicator g t := by
  rw [← hB.tsum_add hC]
  congr 1; ext t
  by_cases hb : t ∈ B
  · rw [Set.indicator_of_mem ((hA t).2 (Or.inl hb)), Set.indicator_of_mem hb,
      Set.indicator_of_notMem (hBC t hb), add_zero]
  · by_cases hc : t ∈ C
    · rw [Set.indicator_of_mem ((hA t).2 (Or.inr hc)), Set.indicator_of_notMem hb,
        Set.indicator_of_mem hc, zero_add]
    · rw [Set.indicator_of_notMem (fun h => by rcases (hA t).1 h with h | h <;> contradiction),
        Set.indicator_of_notMem hb, Set.indicator_of_notMem hc, add_zero]

open scoped Classical in
lemma iset_eq (X : Seq) (j : ℤ) (Xs : ℕ → Seq) (θ : ℕ → ℤ) (n : ℕ) (hX : Xs n = X)
    (hθ : θ n = thetaD X j) :
    Iset X j = (maxS Xs θ n).filter (InI (Xs n) (θ n)) := by
  classical
  subst hX
  ext i
  unfold Iset maxSet maxS
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [InI, thetaTD, hθ]

open scoped Classical in
lemma maxSet_eq (X : Seq) (j : ℤ) (Xs : ℕ → Seq) (θ : ℕ → ℤ) (n : ℕ) (hX : Xs n = X)
    (hθ : θ n = thetaD X j) : maxSet X j = maxS Xs θ n := by
  subst hX
  ext i
  unfold maxSet maxS
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [thetaTD, hθ]

open scoped Classical in
lemma theta_eq (X : Seq) (j : ℤ) (Xs : ℕ → Seq) (θ : ℕ → ℤ) (n : ℕ) (hX : Xs n = X)
    (hθ : θ n = thetaD X j) :
    (ThetaSet X j).filter (fun i => fdir X i = fdir X (thetaD X j)) =
      (maxS Xs θ n).filter (fun i => ¬ InI (Xs n) (θ n) i ∧ fdir (Xs n) i = fdir (Xs n) (θ n)) := by
  classical
  have h1 := iset_eq X j Xs θ n hX hθ
  have h2 := maxSet_eq X j Xs θ n hX hθ
  subst hX
  unfold ThetaSet
  rw [h1, h2]
  ext i
  rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, hθ]
  tauto

/-- **`eqn-full-conv`**. -/
theorem Good.areaInf_tendsto (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) (J : ℕ → ℤ)
    (S : SwitchApprox Z Xs (predC Z σ) σ (fun n => iotaD (Xs n) (J n))
      (fun n => thetaD (Xs n) (J n))) (It : ℝ → ℕ → ℤ)
    (hIt : ∀ t ∈ MaxC Z σ, MaxApprox Z Xs (fun n => thetaD (Xs n) (J n)) t (It t)) :
    Tendsto (fun n => (areaInf (Xs n) (J n) : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaC Z σ, ((t : ℝ) - vZ Z t))) := by
  classical
  set θ : ℕ → ℤ := fun n => thetaD (Xs n) (J n)
  have hsum := G.sum_conv hs S It hIt (fun n => InI (Xs n) (θ n)) (fun t => uZ Z t < vZ Z σ)
    (fun t ht => G.class_I hs S ht (hIt t ht))
  have harea := area_tendsto S.limQ S.limQm
  have hlim := harea.sub hsum
  -- the target
  have htar : σ - vZ Z σ - ∑' t, {t | t ∈ MaxC Z σ ∧ uZ Z t < vZ Z σ}.indicator
      (fun t => t - vZ Z t) t = ∑' t : SigmaC Z σ, ((t : ℝ) - vZ Z t) := by
    rw [tsum_subtype (SigmaC Z σ) (fun t => t - vZ Z t), ← (G.hasSum_maxC hs).tsum_eq]
    rw [tsum_ind_split (B := {t | t ∈ MaxC Z σ ∧ uZ Z t < vZ Z σ}) (C := SigmaC Z σ)
      (fun t => ?_) (fun t h1 h2 => ?_) (G.summable_ind hs _ fun t h => h.1)
      (G.summable_ind hs _ fun t h => h.1)]
    · ring
    · simp only [MaxC, SigmaC, mem_setOf_eq]; constructor
      · intro h; by_cases hu : uZ Z t < vZ Z σ
        · exact Or.inl ⟨h, hu⟩
        · exact Or.inr ⟨h, not_lt.1 hu⟩
      · rintro (h | h); exacts [h.1, h.1]
    · exact absurd h1.2 (not_lt.2 h2.2)
  rw [← htar]
  refine hlim.congr' ?_
  filter_upwards with n
  rw [areaInf, iset_eq (Xs n) (J n) Xs θ n rfl rfl]
  simp only [areaD, thetaTD]
  push_cast
  rw [← Finset.sum_div]
  ring

/-- **`eqn-in-conv`**. -/
theorem Good.areaIn_tendsto (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) (J : ℕ → ℤ)
    (S : SwitchApprox Z Xs (predC Z σ) σ (fun n => iotaD (Xs n) (J n))
      (fun n => thetaD (Xs n) (J n))) (It : ℝ → ℕ → ℤ)
    (hIt : ∀ t ∈ MaxC Z σ, MaxApprox Z Xs (fun n => thetaD (Xs n) (J n)) t (It t)) :
    Tendsto (fun n => (areaIn (Xs n) (J n) : ℝ) / n) atTop
      (𝓝 (∑' t : SigmaIn Z σ, ((t : ℝ) - vZ Z t))) := by
  classical
  set θ : ℕ → ℤ := fun n => thetaD (Xs n) (J n)
  have hinf := G.areaInf_tendsto hs J S It hIt
  have hPQ : ∀ t ∈ MaxC Z σ, ∀ᶠ n in atTop,
      ((¬ InI (Xs n) (θ n) (It t n) ∧ fdir (Xs n) (It t n) = fdir (Xs n) (θ n)) ↔
        (¬ uZ Z t < vZ Z σ ∧ bdir Z t = bdir Z σ)) := by
    intro t ht
    filter_upwards [G.class_I hs S ht (hIt t ht), (hIt t ht).dir, S.ev] with n h1 h2 h3
    rw [h1, h2, h3.2.2.2]
  have hsum := G.sum_conv hs S It hIt
    (fun n i => ¬ InI (Xs n) (θ n) i ∧ fdir (Xs n) i = fdir (Xs n) (θ n))
    (fun t => ¬ uZ Z t < vZ Z σ ∧ bdir Z t = bdir Z σ) hPQ
  have hlim := hinf.sub hsum
  have htar : ∑' t : SigmaC Z σ, ((t : ℝ) - vZ Z t) - ∑' t, {t | t ∈ MaxC Z σ ∧
      (¬ uZ Z t < vZ Z σ ∧ bdir Z t = bdir Z σ)}.indicator (fun t => t - vZ Z t) t =
      ∑' t : SigmaIn Z σ, ((t : ℝ) - vZ Z t) := by
    rw [tsum_subtype (SigmaC Z σ) (fun t => t - vZ Z t),
      tsum_subtype (SigmaIn Z σ) (fun t => t - vZ Z t)]
    rw [tsum_ind_split (A := SigmaC Z σ) (B := {t | t ∈ MaxC Z σ ∧
      (¬ uZ Z t < vZ Z σ ∧ bdir Z t = bdir Z σ)}) (C := SigmaIn Z σ)
      (fun t => ?_) (fun t h1 h2 => ?_) (G.summable_ind hs _ fun t h => h.1)
      (G.summable_ind hs _ fun t h => h.1.1)]
    · ring
    · simp only [MaxC, SigmaC, SigmaIn, mem_setOf_eq, not_lt]
      rw [bdir_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hl : IsLeftConeTime Z t ↔ IsLeftConeTime Z σ
        · exact Or.inl ⟨h1, h2, hl⟩
        · exact Or.inr ⟨⟨h1, h2⟩, by tauto⟩
      · rintro (⟨h1, h2, -⟩ | ⟨⟨h1, h2⟩, -⟩) <;> exact ⟨h1, h2⟩
    · have := h1.2.2
      rw [bdir_eq_iff] at this
      exact absurd h2.2 (by tauto)
  rw [← htar]
  refine hlim.congr' ?_
  filter_upwards with n
  rw [areaIn, theta_eq (Xs n) (J n) Xs θ n rfl rfl]
  simp only [areaD]
  push_cast
  rw [← Finset.sum_div, sub_div]
  congr

end LP
end GMS
