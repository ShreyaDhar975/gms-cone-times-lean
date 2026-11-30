import GMSConeTimes.AppStack

/-!
# Appendix A: the uniform estimate for forward windows (`coreB`)

The analogue of `PS.core`: for every `q ∈ (0,1)` there is `δ > 0` such that for every `ε > 0` there
are `ρ, θ > 0` with, for all large `L` and all starting points `a` with `a_b ≥ ε`,
`P(LowWB L a δ) ≥ ρ` and `(1 − q) P(UpWB L (a + θ)) ≤ P(LowWB L a δ)`.
The proof is that of `core`, with the forward transfers `T1B'`, `T2B'` and the continuum lemmas of
`StackCore` applied to the law of `Z(Bs B)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
variable {p : unitInterval}

lemma Klow_anti (w : ℝ × ℝ) (δ : ℝ) {κ κ' : ℝ} (h : κ' ≤ κ) : Klow w δ κ ⊆ Klow w δ κ' :=
  fun γ hγ => ⟨hγ.1, by linarith [hγ.2]⟩

theorem T1B' (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) (δ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (nuZ P' (Bs B) p (Klow w δ κ)).toReal - η ≤
      (mu p (LowWB L (w + kk κ) δ)).toReal := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  filter_upwards [T1B hp B hB hind w δ (κ := κ / 2) (by positivity) hη] with L hL
  rw [show 2 * (κ / 2) = κ by ring] at hL
  have hm : (nuZ P' (Bs B) p (Klow w δ κ)).toReal ≤ (nuZ P' (Bs B) p (Klow w δ (κ / 2))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Klow_anti w δ (by linarith)))
  linarith

theorem T2B' (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (mu p (UpWB L w)).toReal ≤ (nuZ P' (Bs B) p (K2 (w + kk κ))).toReal + η := by
  filter_upwards [T2B hp B hB hind w (κ := κ / 2) (by positivity) hη] with L hL
  rwa [show 2 * (κ / 2) = κ by ring] at hL

variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

include hB hind hp

/-- **The uniform estimate.** -/
theorem coreB (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont) (Sup : Imported.BMSupport)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ L : ℕ in atTop, ∀ a : ℝ × ℝ, (∀ b, ε ≤ crd b a) →
        ρ ≤ (mu p (LowWB L a δ)).toReal ∧
        (1 - q) * (mu p (UpWB L (a + kk θ))).toReal ≤ (mu p (LowWB L a δ)).toReal := by
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  obtain ⟨δi0, hδi0, hMU⟩ := meander_K (Bs B) (hB_s hB) (hind_s hind) p hp MU (q := q / 2) (by positivity)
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
  have hr : 0 < r := pos_K2 (Bs B) (hB_s hB) (hind_s hind) p hp Sup (g := kk g0) hg0 hg0
  set s := q * r / 16
  have hs : 0 < s := by positivity
  obtain ⟨H, hH8, hHt⟩ := tail_Klow ν hs
  -- uniform continuity of `G_b` on `[0, H + 2]`
  have huc : ∀ b : Burger, ∃ d0 : ℝ, 0 < d0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) (H + 2),
      ∀ y ∈ Set.Icc (0 : ℝ) (H + 2), dist x y < d0 →
        dist (ν (Kc b x)).toReal (ν (Kc b y)).toReal < s := fun b =>
    Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (cont_G (Bs B) (hB_s hB) (hind_s hind) p hp MC b).continuousOn)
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
      (ν (Klow (gpt ij) δ κ)).toReal - s ≤ (mu p (LowWB L (gpt ij + kk κ) δ)).toReal :=
    (Filter.eventually_all_finset grid).2 fun ij _ => T1B' hp B hB hind (gpt ij) δ hκ hs
  have F2 : ∀ᶠ L : ℕ in atTop, ∀ ij ∈ grid,
      (mu p (UpWB L (gpt ij))).toReal ≤ (ν (K2 (gpt ij + kk κ))).toReal + s :=
    (Filter.eventually_all_finset grid).2 fun ij _ => T2B' hp B hB hind (gpt ij) hκ hs
  have F3 := T1B' hp B hB hind (kk (H / 2)) δ hκ hs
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
  have hlow : (1 - q / 2) * u - s ≤ (mu p (LowWB L a δ)).toReal := by
    have h1 := hL1 _ hglo_mem
    have h2 := hMU glo (by rw [show glo.1 = crd .H glo from rfl, crd_glo]; linarith [hgp0 (ilo .H)])
      (by rw [show glo.2 = crd .C glo from rfl, crd_glo]; linarith [hgp0 (ilo .C)]) δ κ
      (hδκ.trans (min_le_left _ _))
    have h3 : (mu p (LowWB L (glo + kk κ) δ)).toReal ≤ (mu p (LowWB L a δ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (LowWB_mono fun b => by
        rw [crd_add_kk, crd_glo]
        have := (hilo b).2.1
        have := min_le_left (crd b a) H
        simp only [x] at *; linarith))
    linarith
  -- the upper bound
  have hbig : 1 - 2 * s ≤ (mu p (UpWB L (kk H))).toReal := by
    have h1 := hHt (kk (H / 2)) δ κ (fun b => by rw [crd_kk]) (by
      have : δ ≤ 1 / 2 := by simp only [δ]; linarith [min_le_right δi0 1]
      have : κ ≤ 1 / 4 := by linarith [min_le_right δi0 1]
      linarith)
    have h3 : (mu p (LowWB L (kk (H / 2) + kk κ) δ)).toReal ≤ (mu p (UpWB L (kk H))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ((LowWB_sub_UpWB _ _ _).trans
        (UpWB_mono fun b => by
          rw [crd_add_kk, crd_kk, crd_kk]
          have : κ ≤ 1 := by linarith [min_le_right δi0 1]
          linarith)))
    linarith
  have hupper : (mu p (UpWB L (a + kk θ))).toReal ≤
      (mu p (UpWB L gup)).toReal + 2 * s := by
    have hsub : UpWB L (a + kk θ) ⊆ UpWB L gup ∪ (UpWB L (kk H))ᶜ := by
      intro X hX
      by_cases hXH : X ∈ UpWB L (kk H)
      · left
        intro b
        have h1 := hX b
        have h2 := hXH b
        rw [crd_add_kk] at h1
        rw [crd_kk] at h2
        have hsL := Real.sqrt_nonneg (L : ℝ)
        have h3 : (cO (window X 1 L) b : ℝ) ≤ y b * √(L : ℝ) := by
          simp only [y]
          rcases le_total (crd b a + θ) H with h | h
          · rw [min_eq_left h]; exact h1
          · rw [min_eq_right h]; exact h2
        rw [crd_gup]
        exact h3.trans (mul_le_mul_of_nonneg_right (hkup b).2.1 hsL)
      · exact Or.inr hXH
    have h1 : (mu p (UpWB L (a + kk θ))).toReal ≤
        (mu p (UpWB L gup)).toReal + (mu p (UpWB L (kk H))ᶜ).toReal := by
      simp only [← measureReal_def]
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have h2 : (mu p (UpWB L (kk H))ᶜ).toReal = 1 - (mu p (UpWB L (kk H))).toReal := by
      rw [prob_compl_eq_one_sub (measurableSet_UpWB L _),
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
  have hUp : (mu p (UpWB L (a + kk θ))).toReal ≤ u + 5 * s := by
    have := hL2 _ hgup_mem
    linarith
  -- conclusion
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ (mu p (UpWB L (a + kk θ))).toReal := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · have : (1 / 2) * u ≤ (1 - q / 2) * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have : s ≤ r / 16 := by
      simp only [s]
      have := mul_le_mul_of_nonneg_right hq1.le hr.le
      linarith
    linarith
  · have h1 : (1 - q) * (mu p (UpWB L (a + kk θ))).toReal ≤ (1 - q) * (u + 5 * s) :=
      mul_le_mul_of_nonneg_left hUp (by linarith)
    have h2 : 6 * s ≤ q / 2 * u := by
      simp only [s]
      have := mul_le_mul_of_nonneg_left hur hq0.le
      nlinarith
    have h3 : 0 ≤ q * (5 * s) := by positivity
    nlinarith


end AO
end GMS
