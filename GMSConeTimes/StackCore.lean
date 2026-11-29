import GMSConeTimes.StackCont

/-!
# §4.3: the uniform estimate behind Lemmas `prop-Z-cond-limit` and `prop-pos-stack`

`core`: for every `q ∈ (0,1)` there is `δ > 0` such that for every `ε > 0` there are `ρ, θ > 0`
with, for all large `L` and **all** starting points `a` with `a_b ≥ ε`,

  `P(LowW L a δ) ≥ ρ`  and  `(1 − q) P(UpW L (a + θ)) ≤ P(LowW L a δ)`.

Proof: on a finite grid of starting points in `[ε/4, H]²` this follows from the transfers
`T1`, `T2`, the imported `MeanderUniform`, and monotonicity in the starting point; between grid
points we use uniform continuity of `c ↦ P(min_{[−1,0]} Z_b ≥ −c)` (`MinCDFCont`); coordinates
beyond `H` are handled by the tail of `‖Z‖`; `ρ` comes from the support theorem.
This replaces the Prokhorov-distance statement of `prop-Z-cond-limit` (see `PROGRESS_LOG.md`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- The point with coordinates `f`. -/
def pt (f : Burger → ℝ) : ℝ × ℝ := (f .H, f .C)

lemma crd_pt (f : Burger → ℝ) (b : Burger) : crd b (pt f) = f b := by cases b <;> rfl

/-! ### Measure-theoretic facts for a probability measure on paths -/

section nu

variable (ν : Measure PathT) [IsProbabilityMeasure ν]

/-- `u(y') ≤ u(y) + Σ_b (G_b(y'_b) − G_b(y_b))` for `y ≤ y'`. -/
lemma K2_le_sum {y y' : ℝ × ℝ} (h : ∀ b, crd b y ≤ crd b y') :
    (ν (K2 y')).toReal ≤ (ν (K2 y)).toReal +
      ((ν (Kc .H (crd .H y'))).toReal - (ν (Kc .H (crd .H y))).toReal) +
      ((ν (Kc .C (crd .C y'))).toReal - (ν (Kc .C (crd .C y))).toReal) := by
  simp only [← measureReal_def]
  have hsub : K2 y' ⊆ K2 y ∪ (Kc .H (crd .H y') \ Kc .H (crd .H y)) ∪
      (Kc .C (crd .C y') \ Kc .C (crd .C y)) := by
    intro γ ⟨h1, h2⟩
    by_cases hH : γ ∈ Kc .H (crd .H y)
    · by_cases hC : γ ∈ Kc .C (crd .C y)
      · exact Or.inl (Or.inl ⟨hH, hC⟩)
      · exact Or.inr ⟨h2, hC⟩
    · exact Or.inl (Or.inr ⟨h1, hH⟩)
  have e1 := measureReal_diff (μ := ν) (Kc_mono .H (h .H)) (isClosed_Kc .H (crd .H y)).measurableSet
  have e2 := measureReal_diff (μ := ν) (Kc_mono .C (h .C)) (isClosed_Kc .C (crd .C y)).measurableSet
  calc ν.real (K2 y') ≤ ν.real (K2 y ∪ (Kc .H (crd .H y') \ Kc .H (crd .H y)) ∪
        (Kc .C (crd .C y') \ Kc .C (crd .C y))) := measureReal_mono hsub
    _ ≤ ν.real (K2 y ∪ (Kc .H (crd .H y') \ Kc .H (crd .H y))) +
        ν.real (Kc .C (crd .C y') \ Kc .C (crd .C y)) := measureReal_union_le _ _
    _ ≤ ν.real (K2 y) + ν.real (Kc .H (crd .H y') \ Kc .H (crd .H y)) +
        ν.real (Kc .C (crd .C y') \ Kc .C (crd .C y)) := by
      gcongr; exact measureReal_union_le _ _
    _ = _ := by rw [e1, e2]

/-- Tail of `‖γ‖`: `Klow` has probability close to `1` far from the boundary. -/
lemma tail_Klow {s : ℝ} (hs : 0 < s) : ∃ H : ℝ, 8 ≤ H ∧ ∀ (g : ℝ × ℝ) (δ κ : ℝ),
    (∀ b, H / 2 ≤ crd b g) → δ + 2 * κ ≤ H / 4 → 1 - s ≤ (ν (Klow g δ κ)).toReal := by
  set A : ℕ → Set PathT := fun k => {γ | (k : ℝ) ≤ ‖γ‖}
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hanti : Antitone A := fun k k' hk γ hγ => by
    have : (k : ℝ) ≤ k' := by exact_mod_cast hk
    exact this.trans hγ
  have hint : ⋂ k, A k = ∅ := by
    ext γ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, not_le, A,
      Set.mem_ofPred_eq]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖γ‖
    exact ⟨k, hk⟩
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hA k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hint, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht'
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht'.eventually (gt_mem_nhds hs))
  refine ⟨4 * (k + 2 : ℕ), ?_, fun g δ κ hg hδ => ?_⟩
  · push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hk' := hk (k + 2) (by omega)
    simp only [Function.comp] at hk'
    have hsub : (A (k + 2))ᶜ ⊆ Klow g δ κ := by
      intro γ hγ
      simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_le] at hγ
      have hb : ∀ (b : Burger) (t : Set.Icc (-1 : ℝ) 1), -(((k + 2 : ℕ) : ℝ)) < crd b (γ t) := by
        intro b t
        have h1 := (ContinuousMap.norm_coe_le_norm γ t).trans_lt hγ
        cases b
        · have h2 : ‖(γ t).2‖ < ((k + 2 : ℕ) : ℝ) := (norm_snd_le (γ t)).trans_lt h1
          rw [Real.norm_eq_abs] at h2
          exact (abs_lt.1 h2).1
        · have h2 : ‖(γ t).1‖ < ((k + 2 : ℕ) : ℝ) := (norm_fst_le (γ t)).trans_lt h1
          rw [Real.norm_eq_abs] at h2
          exact (abs_lt.1 h2).1
      refine ⟨N2_le_zero fun t _ b => ?_, eN_ge fun b => ?_⟩
      · have := hb b t; have := hg b; push_cast at *; linarith
      · have := hb b tNeg; have := hg b; push_cast at *; linarith
    have := prob_compl_eq_one_sub (μ := ν) (hA (k + 2))
    have h2 : (ν (A (k + 2))ᶜ).toReal ≤ (ν (Klow g δ κ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    rw [this, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h2
    linarith

end nu

/-! ### The grid -/

lemma grid_floor {g0 d x : ℝ} (hd : 0 < d) (hx : g0 ≤ x) :
    ∃ i : ℕ, g0 + i * d ≤ x ∧ x < g0 + (i + 1) * d := by
  refine ⟨⌊(x - g0) / d⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (div_nonneg (sub_nonneg.2 hx) hd.le)
    have := (le_div_iff₀ hd).1 this
    linarith
  · have := Nat.lt_floor_add_one ((x - g0) / d)
    have := (div_lt_iff₀ hd).1 this
    linarith

lemma grid_le {g0 d x : ℝ} {i N : ℕ} (hd : 0 < d) (h1 : g0 + i * d ≤ x) (h2 : x ≤ g0 + N * d) :
    i ≤ N := by
  have : (i : ℝ) * d ≤ N * d := by linarith
  exact_mod_cast le_of_mul_le_mul_right this hd

/-! ### The main estimate -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

section imports

variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

include hB hind hp

lemma meander_K (MU : Imported.MeanderUniform) {q : ℝ} (hq : 0 < q) :
    ∃ δi : ℝ, 0 < δi ∧ ∀ g : ℝ × ℝ, 0 < g.1 → 0 < g.2 → ∀ δ κ : ℝ, δ + 2 * κ ≤ δi →
      (1 - q) * (nuZ P' B p (K2 g)).toReal ≤ (nuZ P' B p (Klow g δ κ)).toReal := by
  obtain ⟨δi, hδi, h⟩ := MU P' B hB hind p hp q hq
  refine ⟨δi, hδi, fun g hg1 hg2 δ κ hδκ => ?_⟩
  have h1 := h g hg1 hg2
  rw [nuZ_apply B hB (isClosed_K2 g).measurableSet,
    nuZ_apply B hB (isClosed_Klow g δ κ).measurableSet]
  have e : Zlimit B p 1 ⁻¹' K2 g = {ω | ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → ∀ b : Burger,
      0 ≤ crd b g + crd b (Zlimit B p 1 ω t)} := by
    ext ω; simp only [Set.mem_preimage, mem_K2, Set.mem_ofPred_eq]
  rw [e]
  refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_))
  obtain ⟨ho, he⟩ := hω
  exact ⟨N2_le_zero fun t ht b => (ho t ht b).le, eN_ge fun b => by linarith [he b]⟩

lemma cont_G (MC : Imported.MinCDFCont) (b : Burger) :
    Continuous fun c : ℝ => (nuZ P' B p (Kc b c)).toReal := by
  have h := MC P' B hB hind p hp b
  convert h using 2 with c
  rw [nuZ_apply B hB (isClosed_Kc b c).measurableSet]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Kc, Set.mem_ofPred_eq]
  exact forall_congr' fun t => imp_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

lemma pos_K2 (Sup : Imported.BMSupport) {g : ℝ × ℝ} (hg1 : 0 < g.1) (hg2 : 0 < g.2) :
    0 < (nuZ P' B p (K2 g)).toReal := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr : 0 < min g.1 g.2 := lt_min hg1 hg2
  have h := Sup P' B hB hind p hp 1 h0 0 rfl (min g.1 g.2) hr
  rw [nuZ_apply B hB (isClosed_K2 g).measurableSet]
  refine ENNReal.toReal_pos (ne_of_gt (h.trans_le (measure_mono fun ω hω => ?_)))
    (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω
  refine mem_K2.2 fun t _ b => ?_
  have h1 : ‖Zlimit B p 1 ω t‖ < min g.1 g.2 := by
    have := ContinuousMap.dist_apply_le_dist (f := Zlimit B p 1 ω) (g := 0) t
    rw [dist_zero_right] at this
    simp only [ContinuousMap.zero_apply, dist_zero_right] at this
    exact this.trans_lt (by rwa [dist_zero_right] at hω)
  cases b
  · have h2 : ‖(Zlimit B p 1 ω t).2‖ < min g.1 g.2 := (norm_snd_le _).trans_lt h1
    rw [Real.norm_eq_abs] at h2
    have := (abs_lt.1 h2).1
    have := min_le_right g.1 g.2
    show 0 ≤ g.2 + (Zlimit B p 1 ω t).2
    linarith
  · have h2 : ‖(Zlimit B p 1 ω t).1‖ < min g.1 g.2 := (norm_fst_le _).trans_lt h1
    rw [Real.norm_eq_abs] at h2
    have := (abs_lt.1 h2).1
    have := min_le_left g.1 g.2
    show 0 ≤ g.1 + (Zlimit B p 1 ω t).1
    linarith

/-- **The uniform estimate.** -/
theorem core (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont) (Sup : Imported.BMSupport)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ L : ℕ in atTop, ∀ a : ℝ × ℝ, (∀ b, ε ≤ crd b a) →
        ρ ≤ (mu p (LowW L a δ)).toReal ∧
        (1 - q) * (mu p (UpW L (a + kk θ))).toReal ≤ (mu p (LowW L a δ)).toReal := by
  have hν := nuZ_prob (p := p) B hB
  set ν := nuZ P' B p
  obtain ⟨δi0, hδi0, hMU⟩ := meander_K B hB hind p hp MU (q := q / 2) (by positivity)
  set δi := min δi0 1
  have hδi : 0 < δi := lt_min hδi0 one_pos
  set δ := δi / 2
  refine ⟨δ, by positivity, fun ε hε => ?_⟩
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  set g0 := ε' / 4
  have hg0 : 0 < g0 := by positivity
  set r := (ν (K2 (kk g0))).toReal
  have hr : 0 < r := pos_K2 B hB hind p hp Sup (g := kk g0) hg0 hg0
  set s := q * r / 16
  have hs : 0 < s := by positivity
  obtain ⟨H, hH8, hHt⟩ := tail_Klow ν hs
  -- uniform continuity of `G_b` on `[0, H + 2]`
  have huc : ∀ b : Burger, ∃ d0 : ℝ, 0 < d0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) (H + 2),
      ∀ y ∈ Set.Icc (0 : ℝ) (H + 2), dist x y < d0 →
        dist (ν (Kc b x)).toReal (ν (Kc b y)).toReal < s := fun b =>
    Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (cont_G B hB hind p hp MC b).continuousOn)
      s hs
  obtain ⟨dH, hdH, hucH⟩ := huc .H
  obtain ⟨dC, hdC, hucC⟩ := huc .C
  have huc' : ∀ b : Burger, ∀ x ∈ Set.Icc (0 : ℝ) (H + 2), ∀ y ∈ Set.Icc (0 : ℝ) (H + 2),
      dist x y < min dH dC → dist (ν (Kc b x)).toReal (ν (Kc b y)).toReal < s := by
    intro b x hx y hy hxy
    cases b
    · exact hucC x hx y hy (hxy.trans_le (min_le_right _ _))
    · exact hucH x hx y hy (hxy.trans_le (min_le_left _ _))
  set d0 := min dH dC
  have hd0 : 0 < d0 := lt_min hdH hdC
  set d := min (d0 / 4) (ε' / 4)
  have hd : 0 < d := by positivity
  have hdd0 : d ≤ d0 / 4 := min_le_left _ _
  have hdε : d ≤ ε' / 4 := min_le_right _ _
  set κ := min (d / 4) (δi / 4)
  have hκ : 0 < κ := by positivity
  have hκd : κ ≤ d / 4 := min_le_left _ _
  have hκδ : κ ≤ δi / 4 := min_le_right _ _
  set θ := d / 4 with hθd
  have hθ : 0 < θ := by positivity
  refine ⟨r / 4, by positivity, θ, hθ, ?_⟩
  set N := ⌈H / d⌉₊
  have hN : H ≤ g0 + N * d := by
    have := Nat.le_ceil (H / d)
    have := (div_le_iff₀ hd).1 this
    linarith
  set gp : ℕ → ℝ := fun i => g0 + i * d
  set grid := Finset.range (N + 2) ×ˢ Finset.range (N + 2)
  set gpt : ℕ × ℕ → ℝ × ℝ := fun ij => (gp ij.1, gp ij.2)
  have hδκ : δ + 2 * κ ≤ δi := by simp only [δ]; linarith
  -- eventual bounds at the grid points
  have F1 : ∀ᶠ L : ℕ in atTop, ∀ ij ∈ grid,
      (ν (Klow (gpt ij) δ κ)).toReal - s ≤ (mu p (LowW L (gpt ij + kk κ) δ)).toReal :=
    (Filter.eventually_all_finset grid).2 fun ij _ => T1 hp B hB hind (gpt ij) δ hκ hs
  have F2 : ∀ᶠ L : ℕ in atTop, ∀ ij ∈ grid,
      (mu p (UpW L (gpt ij))).toReal ≤ (ν (K2 (gpt ij + kk κ))).toReal + s :=
    (Filter.eventually_all_finset grid).2 fun ij _ => T2 B hB hind (gpt ij) hκ hs
  have F3 := T1 hp B hB hind (kk (H / 2)) δ hκ hs
  filter_upwards [F1, F2, F3] with L hL1 hL2 hL3 a ha
  -- coordinates
  set x : Burger → ℝ := fun b => min (crd b a) H
  set y : Burger → ℝ := fun b => min (crd b a + θ) H
  have hxε : ∀ b, ε' ≤ x b := fun b =>
    le_min ((min_le_left ε 1).trans (ha b)) (hε'1.trans (by linarith))
  have hxH : ∀ b, x b ≤ H := fun b => min_le_right _ _
  have hyH : ∀ b, y b ≤ H := fun b => min_le_right _ _
  have hyx : ∀ b, y b ≤ x b + θ := fun b => by
    simp only [x, y]
    rcases le_total (crd b a) H with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; linarith [min_le_right (crd b a + θ) H]
  have hxy : ∀ b, x b ≤ y b := fun b => min_le_min_right _ (by linarith)
  -- lower grid indices
  have hlo : ∀ b, ∃ i : ℕ, i ≤ N ∧ gp i ≤ x b - κ ∧ x b - κ < gp i + d := by
    intro b
    obtain ⟨i, h1, h2⟩ := grid_floor (g0 := g0) hd (x := x b - κ) (by
      have := hxε b; simp only [g0]; linarith [hκd, hdε, hε', hθd])
    refine ⟨i, grid_le (N := N) hd h1 (by linarith [hxH b, hκ, hN]), h1, by simp only [gp]; push_cast at h2 ⊢; linarith⟩
  have hup : ∀ b, ∃ k : ℕ, k ≤ N + 1 ∧ y b ≤ gp k ∧ gp k ≤ y b + d := by
    intro b
    obtain ⟨i, h1, h2⟩ := grid_floor (g0 := g0) hd (x := y b) (by
      have := hxε b; have := hxy b; simp only [g0]; linarith)
    refine ⟨i + 1, by have := grid_le (N := N) hd h1 (by linarith [hyH b, hN]); omega, ?_, ?_⟩
    · simp only [gp]; push_cast; linarith
    · simp only [gp]; push_cast; linarith
  choose ilo hilo using hlo
  choose kup hkup using hup
  set glo := gpt (ilo .H, ilo .C)
  set gup := gpt (kup .H, kup .C)
  have crd_glo : ∀ b, crd b glo = gp (ilo b) := fun b => by cases b <;> rfl
  have crd_gup : ∀ b, crd b gup = gp (kup b) := fun b => by cases b <;> rfl
  have hglo_mem : (ilo .H, ilo .C) ∈ grid := by
    simp only [grid, Finset.mem_product, Finset.mem_range]
    exact ⟨by have := (hilo .H).1; omega, by have := (hilo .C).1; omega⟩
  have hgup_mem : (kup .H, kup .C) ∈ grid := by
    simp only [grid, Finset.mem_product, Finset.mem_range]
    exact ⟨by have := (hkup .H).1; omega, by have := (hkup .C).1; omega⟩
  have hgp0 : ∀ i, g0 ≤ gp i := fun i => by
    simp only [gp]; have : (0 : ℝ) ≤ i * d := by positivity
    linarith
  -- `u(glo) ≥ r`
  set u := (ν (K2 glo)).toReal
  have hur : r ≤ u := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (K2_mono fun b => by rw [crd_kk, crd_glo]; exact hgp0 _))
  -- the lower bound
  have hlow : (1 - q / 2) * u - s ≤ (mu p (LowW L a δ)).toReal := by
    have h1 := hL1 _ hglo_mem
    have h2 := hMU glo (by rw [show glo.1 = crd .H glo from rfl, crd_glo]; linarith [hgp0 (ilo .H)])
      (by rw [show glo.2 = crd .C glo from rfl, crd_glo]; linarith [hgp0 (ilo .C)]) δ κ
      (hδκ.trans (min_le_left _ _))
    have h3 : (mu p (LowW L (glo + kk κ) δ)).toReal ≤ (mu p (LowW L a δ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (LowW_mono fun b => by
        rw [crd_add_kk, crd_glo]
        have := (hilo b).2.1
        have := min_le_left (crd b a) H
        simp only [x] at *; linarith))
    linarith
  -- the upper bound
  have hbig : 1 - 2 * s ≤ (mu p (UpW L (kk H))).toReal := by
    have h1 := hHt (kk (H / 2)) δ κ (fun b => by rw [crd_kk]) (by
      have : δ ≤ 1 / 2 := by simp only [δ]; linarith [min_le_right δi0 1]
      have : κ ≤ 1 / 4 := by linarith [min_le_right δi0 1]
      linarith)
    have h3 : (mu p (LowW L (kk (H / 2) + kk κ) δ)).toReal ≤ (mu p (UpW L (kk H))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ((LowW_sub_UpW _ _ _).trans
        (UpW_mono fun b => by
          rw [crd_add_kk, crd_kk, crd_kk]
          have : κ ≤ 1 := by linarith [min_le_right δi0 1]
          linarith)))
    linarith
  have hupper : (mu p (UpW L (a + kk θ))).toReal ≤
      (mu p (UpW L gup)).toReal + 2 * s := by
    have hsub : UpW L (a + kk θ) ⊆ UpW L gup ∪ (UpW L (kk H))ᶜ := by
      intro X hX
      by_cases hXH : X ∈ UpW L (kk H)
      · left
        intro b
        have h1 := hX b
        have h2 := hXH b
        rw [crd_add_kk] at h1
        rw [crd_kk] at h2
        have hsL := Real.sqrt_nonneg (L : ℝ)
        have h3 : (cB (wL X L) b : ℝ) ≤ y b * √(L : ℝ) := by
          simp only [y]
          rcases le_total (crd b a + θ) H with h | h
          · rw [min_eq_left h]; exact h1
          · rw [min_eq_right h]; exact h2
        rw [crd_gup]
        exact h3.trans (mul_le_mul_of_nonneg_right (hkup b).2.1 hsL)
      · exact Or.inr hXH
    have h1 : (mu p (UpW L (a + kk θ))).toReal ≤
        (mu p (UpW L gup)).toReal + (mu p (UpW L (kk H))ᶜ).toReal := by
      simp only [← measureReal_def]
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have h2 : (mu p (UpW L (kk H))ᶜ).toReal = 1 - (mu p (UpW L (kk H))).toReal := by
      rw [prob_compl_eq_one_sub (measurableSet_UpW L _),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  have hcont : (ν (K2 (gup + kk κ))).toReal ≤ u + 2 * s := by
    have h := K2_le_sum ν (y := glo) (y' := gup + kk κ) (fun b => by
      rw [crd_add_kk, crd_glo, crd_gup]
      have := (hilo b).2.1; have := (hkup b).2.1; have := hxy b
      linarith)
    have hb : ∀ b, (ν (Kc b (crd b (gup + kk κ)))).toReal - (ν (Kc b (crd b glo))).toReal < s := by
      intro b
      rw [crd_add_kk, crd_glo, crd_gup]
      have hk1 := (hkup b).2.1; have hk2 := (hkup b).2.2
      have hi1 := (hilo b).2.1; have hi2 := (hilo b).2.2
      have hd1 : d ≤ 1 := hdε.trans (by linarith [hε'1, min_le_right ε 1])
      have hκ1 : κ ≤ 1 := by linarith [hκd, hd1, hθd]
      have hm1 : gp (kup b) + κ ∈ Set.Icc (0 : ℝ) (H + 2) :=
        ⟨by linarith [hgp0 (kup b)], by linarith [hyH b]⟩
      have hm2 : gp (ilo b) ∈ Set.Icc (0 : ℝ) (H + 2) :=
        ⟨by linarith [hgp0 (ilo b)], by linarith [hxH b]⟩
      have hdist : dist (gp (kup b) + κ) (gp (ilo b)) < d0 := by
        rw [Real.dist_eq, abs_lt]
        have := hyx b; have := hxy b
        constructor <;> linarith [hdd0, hκd, hκ, hd, hθd]
      have := huc' b _ hm1 _ hm2 hdist
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans_lt this
    have := hb .H; have := hb .C
    linarith
  have hUp : (mu p (UpW L (a + kk θ))).toReal ≤ u + 5 * s := by
    have := hL2 _ hgup_mem
    linarith
  -- conclusion
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ (mu p (UpW L (a + kk θ))).toReal := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · have : (1 / 2) * u ≤ (1 - q / 2) * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have : s ≤ r / 16 := by
      simp only [s]
      have := mul_le_mul_of_nonneg_right hq1.le hr.le
      linarith
    linarith
  · have h1 : (1 - q) * (mu p (UpW L (a + kk θ))).toReal ≤ (1 - q) * (u + 5 * s) :=
      mul_le_mul_of_nonneg_left hUp (by linarith)
    have h2 : 6 * s ≤ q / 2 * u := by
      simp only [s]
      have := mul_le_mul_of_nonneg_left hur hq0.le
      nlinarith
    have h3 : 0 ≤ q * (5 * s) := by positivity
    nlinarith

end imports

end PS
end GMS
