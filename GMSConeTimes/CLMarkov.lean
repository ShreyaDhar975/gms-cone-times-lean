import GMSConeTimes.DiscreteCone

/-!
# §6.2: dependence on the past and the strong Markov property of the word

* `Zfull_diff_congr`: increments `Zⁿ(t) − Zⁿ(s)` with `nt, ns ≤ c` depend only on `X_{≤ c}`
  (the path itself is pinned at time `0`, so its values may depend on later letters).
* `condD_congr`, `measurableSet_condD`: the condition of `ι̃ₙ` at `j` is a measurable event
  depending only on `X_{≤ j}`.
* `strong_markov`: for disjoint events `S_i` depending on `X_{≤ i}` (a stopping index) and an
  event `A` of finitely many positive coordinates,
  `P(⋃_i S_i ∩ {X(· + i) ∈ A}) = P(⋃_i S_i) P(A)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

lemma walk_diff_congr {f g : ℤ → ℤ} {k c : ℤ} (hkc : k ≤ c)
    (h : ∀ j, k < j → j ≤ c → f j = g j) : walk f c - walk f k = walk g c - walk g k := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, c = k + d := ⟨(c - k).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := Sheffield.walk_sub_walk f (k + ((d + 1 : ℕ) : ℤ))
    have h2 := Sheffield.walk_sub_walk g (k + ((d + 1 : ℕ) : ℤ))
    rw [show k + ((d + 1 : ℕ) : ℤ) - 1 = k + d by push_cast; ring] at h1 h2
    have ih' := ih (by omega) (fun j hj1 hj2 => h j hj1 (by push_cast at hj2 ⊢; omega))
    have := h (k + ((d + 1 : ℕ) : ℤ)) (by push_cast; omega) le_rfl
    linarith

lemma Aint_diff_congr {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) {k : ℤ} (hk : k ≤ c) :
    Aint X k - Aint X c = Aint X' k - Aint X' c := by
  have hY : ∀ j, k < j → j ≤ c → Y X j = Y X' j := fun j _ hj =>
    Sheffield.Proved.VC.Y_congr_le h hj
  have h1 := walk_diff_congr hk (f := fun j => (Y X j).disc) (g := fun j => (Y X' j).disc)
    fun j h1 h2 => by rw [hY j h1 h2]
  have h2 := walk_diff_congr hk (f := fun j => (Y X j).cnt) (g := fun j => (Y X' j).cnt)
    fun j h1 h2 => by rw [hY j h1 h2]
  have e1 : Dwalk X c - Dwalk X k = Dwalk X' c - Dwalk X' k := h1
  have e2 : Cwalk X c - Cwalk X k = Cwalk X' c - Cwalk X' k := h2
  simp only [Aint, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor
  · have : ((Dwalk X c - Dwalk X k : ℤ) : ℝ) = ((Dwalk X' c - Dwalk X' k : ℤ) : ℝ) := by rw [e1]
    push_cast at this; linarith
  · have : ((Cwalk X c - Cwalk X k : ℤ) : ℝ) = ((Cwalk X' c - Cwalk X' k : ℤ) : ℝ) := by rw [e2]
    push_cast at this; linarith

lemma linInterp_congr_le {a a' : ℤ → ℝ × ℝ} {c : ℤ} (h : ∀ k ≤ c, a k = a' k) {x : ℝ}
    (hx : x ≤ c) : linInterp a x = linInterp a' x := by
  unfold linInterp
  have hf : ⌊x⌋ ≤ c := Int.floor_le_iff.2 (by exact_mod_cast (show x < (c : ℝ) + 1 by linarith))
  rw [h ⌊x⌋ hf]
  rcases (Int.fract_nonneg x).lt_or_eq with hfp | hf0
  · have : ⌊x⌋ + 1 ≤ c := by
      by_contra hc; push Not at hc
      have h0 : ⌊x⌋ = c := by omega
      have : Int.fract x = x - c := by rw [Int.fract, h0]
      have : (0 : ℝ) < x - c := by linarith
      linarith
    rw [h _ this]
  · rw [← hf0]; simp

lemma linInterp_sub_const (a : ℤ → ℝ × ℝ) (v : ℝ × ℝ) (x : ℝ) :
    linInterp (fun k => a k - v) x = linInterp a x - v := by
  unfold linInterp
  simp only [smul_sub, sub_smul, one_smul]
  abel

lemma Lmap_sub' (u v : ℝ × ℝ) : Lmap (u - v) = Lmap u - Lmap v := by
  simp only [Lmap, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

lemma Zfull_diff_congr {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) (n : ℕ) {t s : ℝ}
    (ht : n * t ≤ c) (hs : n * s ≤ c) :
    Zfull n X t - Zfull n X s = Zfull n X' t - Zfull n X' s := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [Zfull]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have harg : ∀ u : ℝ, u / ((√(n : ℝ))⁻¹) ^ 2 = n * u := fun u => by
    rw [inv_pow, Real.sq_sqrt hn0.le, div_inv_eq_mul, mul_comm]
  simp only [Zfull, harg]
  rw [← Lmap_sub', ← Lmap_sub', ← smul_sub, ← smul_sub]
  congr 2
  have key : ∀ (Z : Seq) (u : ℝ), Apath Z u = linInterp (fun k => Aint Z k - Aint Z c) u + Aint Z c :=
    fun Z u => by rw [linInterp_sub_const]; unfold Apath; abel
  rw [key X, key X, key X', key X']
  have hcong : ∀ u : ℝ, u ≤ c → linInterp (fun k => Aint X k - Aint X c) u =
      linInterp (fun k => Aint X' k - Aint X' c) u := fun u hu =>
    linInterp_congr_le (fun k hk => Aint_diff_congr h hk) hu
  rw [hcong _ ht, hcong _ hs]
  abel

lemma condD_congr {X X' : Seq} {j : ℤ} (h : ∀ i ≤ j, X i = X' i) {n : ℕ} (hn : 1 ≤ n)
    {δ r : ℝ} : condD n X δ r j ↔ condD n X' δ r j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ s ∈ Icc ((j : ℝ) / n - r) ((j : ℝ) / n), ∀ b : Burger,
      (crd b (Zfull n X ((j : ℝ) / n)) ≤ crd b (Zfull n X s) + δ ↔
        crd b (Zfull n X' ((j : ℝ) / n)) ≤ crd b (Zfull n X' s) + δ) := by
    intro s hs b
    have hd := Zfull_diff_congr h n (t := (j : ℝ) / n) (s := s)
      (by rw [mul_div_cancel₀ _ hn0.ne']) (by
        have := hs.2; rw [le_div_iff₀ hn0] at this; linarith)
    have := congrArg (crd b) hd
    rw [crd_sub, crd_sub] at this
    constructor <;> intro h' <;> linarith
  exact ⟨fun H s hs b => (key s hs b).1 (H s hs b), fun H s hs b => (key s hs b).2 (H s hs b)⟩

lemma measurable_ZnPath_T (n : ℕ) (T : ℝ) : Measurable fun X : Seq => ZnPath n X T :=
  (ContinuousMap.continuous_postcomp LmapC).measurable.comp
    (Sheffield.Proved.BM.measurable_rescaledPath _ T)

lemma measurableSet_condD (n : ℕ) (δ r : ℝ) (j : ℤ) :
    MeasurableSet {X : Seq | condD n X δ r j} := by
  set T := |(j : ℝ) / n| + |r| + 1
  have hmem : ∀ s ∈ Icc ((j : ℝ) / n - r) ((j : ℝ) / n), s ∈ Icc (-T) T := fun s hs => by
    constructor
    · have := neg_abs_le ((j : ℝ) / n); have := le_abs_self r; have := hs.1
      simp only [T]; linarith [abs_nonneg r]
    · have := le_abs_self ((j : ℝ) / n); have := hs.2
      simp only [T]; linarith [abs_nonneg r]
  have htm : (j : ℝ) / n ∈ Icc (-T) T := by
    constructor
    · have := neg_abs_le ((j : ℝ) / n); simp only [T]; linarith [abs_nonneg r]
    · have := le_abs_self ((j : ℝ) / n); simp only [T]; linarith [abs_nonneg r]
  set S : Set C(Icc (-T) T, ℝ × ℝ) := ⋂ s ∈ Icc ((j : ℝ) / n - r) ((j : ℝ) / n), ⋂ b : Burger,
    {γ | crd b (γ ⟨(j : ℝ) / n, htm⟩) ≤ crd b (γ ⟨s, hmem s ‹_›⟩) + δ}
  have hS : IsClosed S := by
    refine isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_iInter fun b => ?_
    exact isClosed_le ((crdC b).continuous.comp (continuous_eval_const _))
      (((crdC b).continuous.comp (continuous_eval_const _)).add continuous_const)
  have : {X : Seq | condD n X δ r j} = (fun X => ZnPath n X T) ⁻¹' S := by
    ext X
    simp only [condD, Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_iInter]
    refine forall₂_congr fun s hs => forall_congr' fun b => ?_
    rw [Zfull_eq, Zfull_eq]
  rw [this]
  exact measurable_ZnPath_T n T hS.measurableSet

/-- **Strong Markov property** of the word at a stopping index. -/
theorem strong_markov (p : unitInterval) {S : ℤ → Set Seq} (hSm : ∀ i, MeasurableSet (S i))
    (hSdep : ∀ i (X X' : Seq), (∀ k ≤ i, X k = X' k) → (X ∈ S i ↔ X' ∈ S i))
    (hdisj : Pairwise (Function.onFun Disjoint S)) {A : Set Seq} {T : Finset ℤ} (hA : DepOn T A)
    (hT : ∀ k ∈ T, 0 < k) :
    mu p (⋃ i, S i ∩ {X | tr i X ∈ A}) = mu p (⋃ i, S i) * mu p A := by
  have hAm : MeasurableSet A := hA.measurableSet
  have hterm : ∀ i, mu p (S i ∩ {X | tr i X ∈ A}) = mu p (S i) * mu p A := by
    intro i
    have hdep : DepOn (T.image (· + i)) {X : Seq | tr i X ∈ A} := by
      intro X X' h
      simp only [Set.mem_ofPred_eq]
      exact hA _ _ fun k hk => h (k + i) (Finset.mem_image.2 ⟨k, hk, rfl⟩)
    have hT' : ∀ k ∈ T.image (· + i), i < k := fun k hk => by
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hk
      have := hT k' hk'; omega
    have hind := integral_indep_past p i hT' hdep (Ψ := (S i).indicator fun _ => (1 : ℝ))
      ((measurable_const.indicator (hSm i)))
      (fun X X' h => by
        by_cases hX : X ∈ S i
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hSdep i X X' h).1 hX)]
        · rw [Set.indicator_of_notMem hX,
            Set.indicator_of_notMem (fun h' => hX ((hSdep i X X' h).2 h'))])
    rw [setIntegral_indicator (hSm i), setIntegral_const, integral_indicator (hSm i),
      setIntegral_const] at hind
    simp only [smul_eq_mul, mul_one] at hind
    have hpres : mu p {X : Seq | tr i X ∈ A} = mu p A := measure_tr_eq p i hAm
    rw [← hpres]
    have e : (mu p (S i ∩ {X | tr i X ∈ A})).toReal =
        (mu p (S i)).toReal * (mu p {X : Seq | tr i X ∈ A}).toReal := by
      simp only [measureReal_def] at hind
      rwa [Set.inter_comm] at hind
    rw [← ENNReal.toReal_mul] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 e
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => S i ∩ {X | tr i X ∈ A}) := fun i j hij =>
    (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hm' : ∀ i, MeasurableSet (S i ∩ {X | tr i X ∈ A}) := fun i =>
    (hSm i).inter (hAm.preimage (measurable_tr i))
  rw [measure_iUnion hdisj' hm', measure_iUnion hdisj hSm, ← ENNReal.tsum_mul_right]
  exact tsum_congr hterm

end PS
end GMS
