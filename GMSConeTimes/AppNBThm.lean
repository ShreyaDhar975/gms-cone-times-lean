import GMSConeTimes.AppNBCell

/-!
# Appendix A: Theorem `thm-no-order-conv`

**`no_order_conv`** (conditional on the imported results). With `M̂` the meander law supplied by
`Imported.MeanderLimit` for the time-reversed Brownian motion `Bs B` (whose path on `[−1,0]` is
the reflection of the positive-time path of `Z(B)`), for every bounded `1`-Lipschitz `F`,
`E[F(negHalf (refl Zⁿ)) | X(1, n)` has no orders`] → ∫ F dM̂`.

FAITHFULNESS NOTES.
* The paper's statement concerns `Zⁿ|_{[0,1]}` given `{I > n} = {X(1,n)` order-free`}`; we state it
  for the reflected path `refl Zⁿ` (`t ↦ Zⁿ(−t)`) on `[−1,0]`, rescaled to `[−1,0]` by `negHalf`,
  which is the same object after the time change `t ↦ −t`. Accordingly the limit `M̂` is the
  meander law for `Bs B`.
* As for `no_burger_conv`, convergence is for bounded `1`-Lipschitz test functions.

Proof: the cell argument of `nb_key`, reading forward. The good near words are
`GmO m ζ n ∩ EnO m ε` (`initial_regB`, `reverse_cond_regB`); no few-`F` condition is needed since
the near word has no orders. The far word enters through the intrinsic path `IPath` (independent
of the near word), with the error from unmatched `F`'s of the far word controlled by `BadF`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

lemma noOrd_prefix {X : Seq} {k L : ℕ} (hkL : k ≤ L) (h : (window X 1 (L : ℤ)).orders = []) :
    (window X 1 (k : ℤ)).orders = [] := by
  by_contra hne; exact orders_ne_nil_mono hne (by exact_mod_cast hkL) h

lemma GmO_anti {m m1 : ℕ} (h : m ≤ m1) (ζ : ℝ) (n : ℕ) : GmO m1 ζ n ⊆ GmO m ζ n := by
  rintro X ⟨h0, hw⟩
  exact ⟨noOrd_prefix h h0, fun j hj => hw j (by simp only [Finset.mem_Icc] at hj ⊢; omega)⟩

lemma negOnly_add_const {Φ : PathT →ᵇ ℝ} (hΦ : NegOnly Φ) (M : ℝ) :
    NegOnly (Φ + BoundedContinuousFunction.const PathT M) := fun γ γ' h => by
  simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
    BoundedContinuousFunction.const_apply]
  rw [hΦ γ γ' h]

lemma negLip_Theta1 (F : PathT →ᵇ ℝ) (hF : LipschitzWith 1 F) (z : ℝ × ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) (M : ℝ) : NegLip (ThetaF F z hs0 + BoundedContinuousFunction.const PathT M) :=
  fun γ γ' e he h => by
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply, add_sub_add_right_eq_sub]
    exact ThetaF_close F hF z hs0 hs1 he h

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 4000000 in
theorem nb_keyB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (F : PathT →ᵇ ℝ) (hF : LipschitzWith 1 F) (Mh : ℝ)
    (hMh : |Mh| ≤ ‖F‖)
    (hML : ∀ η : ℝ, 0 < η → ∃ ζ0 : ℝ, 0 < ζ0 ∧
      ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → z.1 ≤ ζ0 → z.2 ≤ ζ0 → ∀ s : ℝ, 0 < s → s ≤ ζ0 →
        |∫ γ in stayZ z s, F (negHalf (Gam z s γ)) ∂(nuZ P' (Bs B) p) -
          Mh * ((nuZ P' (Bs B) p) (stayZ z s)).toReal| ≤
            η * ((nuZ P' (Bs B) p) (stayZ z s)).toReal)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, |∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
      Mh * (mu p (JnO n)).toReal| ≤ (6 + 6 * ‖F‖) * η * (mu p (JnO n)).toReal := by
  have hν := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set ν := nuZ P' (Bs B) p
  set M := ‖F‖
  have hM : 0 ≤ M := norm_nonneg _
  have hFM : ∀ γ, |F γ| ≤ M := fun γ => by
    rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm γ
  -- constants
  obtain ⟨ζ0, hζ0, hMLF⟩ := hML η hη0
  obtain ⟨C0, hC0, hIR⟩ := initial_regB Shi Shi2 Sup MU MC B hB hind p hp0 hp
  set t0 := min ζ0 (1 / 4)
  have ht0 : 0 < t0 := lt_min hζ0 (by norm_num)
  set ζ := min (min (η / 4) (ζ0 / 4)) (min (1 / 8) (√(t0 / C0)))
  have hζ : 0 < ζ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity)))
  have hζη : ζ ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hζζ0 : ζ ≤ ζ0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hζ8 : ζ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hζC : C0 * ζ ^ 2 ≤ t0 := by
    have h1 : ζ ≤ √(t0 / C0) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ζ ^ 2 ≤ t0 / C0 := by
      have := pow_le_pow_left₀ hζ.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [le_div_iff₀ hC0] at h2; linarith
  obtain ⟨lam0, lam1, hlam0, hl01, hl1h, hl1C, n1, hinit⟩ :=
    hIR (q := η) (ζ := ζ) hη0 (by linarith) hζ
  set s0 := lam0
  have hs0ζ0 : s0 ≤ ζ0 := hl01.trans (hl1C.trans (hζC.trans (min_le_left _ _)))
  have hs014 : s0 ≤ 1 / 4 := hl01.trans (hl1C.trans (hζC.trans (min_le_right _ _)))
  obtain ⟨ε, hε, n2, hrev⟩ := reverse_cond_regB Shi Shi2 Sup MU MC B hB hind p hp0 hp
    (lam := lam0 / 2) (q := η) (by positivity) (by linarith) hη0
  -- continuum constants
  set ε' := ε * √lam0
  have hε' : 0 < ε' := by positivity
  set a0 := ε' / 2
  have ha0 : 0 < a0 := by positivity
  set r := (ν (K2 (kk a0))).toReal
  have hr : 0 < r := pos_K2 (Bs B) (hB_s hB) (hind_s hind) p hp Sup (g := kk a0) ha0 ha0
  set σ := η * r / (16 * M + 16)
  have hσ : 0 < σ := by positivity
  have hsm1 : σ + σ ≤ r / 2 := by
    simp only [σ]; rw [← two_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsm2 : 4 * M * σ + (2 * M + 1) * σ ≤ η * r / 2 := by
    simp only [σ]
    have e : 4 * M * (η * r / (16 * M + 16)) + (2 * M + 1) * (η * r / (16 * M + 16)) =
        (6 * M + 1) / (16 * M + 16) * (η * r) := by ring
    rw [e]
    have h1 : (6 * M + 1) / (16 * M + 16) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 0 ≤ η * r := by positivity
    nlinarith
  have huc : ∀ b : Burger, ∃ d0 : ℝ, 0 < d0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) (a0 + 3),
      ∀ y ∈ Set.Icc (0 : ℝ) (a0 + 3), dist x y < d0 →
        dist (ν (Kc b x)).toReal (ν (Kc b y)).toReal < σ / 2 := fun b =>
    Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (cont_G (Bs B) (hB_s hB) (hind_s hind) p hp MC b).continuousOn)
      (σ / 2) (by positivity)
  obtain ⟨dH, hdH, hucH⟩ := huc .H
  obtain ⟨dC, hdC, hucC⟩ := huc .C
  set d := min (min (dH / 5) (dC / 5)) (min (a0 / 2) (η / 4))
  have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity)
    (by positivity))
  have hdH5 : d ≤ dH / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hdC5 : d ≤ dC / 5 := (min_le_left _ _).trans (min_le_right _ _)
  have hda : d ≤ a0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdη : d ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set K := ⌈2 * ζ / d⌉₊ + 1
  set gp : ℕ → ℝ := fun i => a0 + i * d
  set cells := Finset.range K ×ˢ Finset.range K
  set gc : ℕ × ℕ → ℝ × ℝ := fun c => (gp c.1, gp c.2)
  have hgp0 : ∀ i, a0 ≤ gp i := fun i => by simp only [gp]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  set z0 : ℕ × ℕ → ℝ × ℝ := fun c => √(1 - s0) • gc c
  set Θ1 : ℕ × ℕ → PathT →ᵇ ℝ := fun c =>
    ThetaF F (z0 c) hlam0.le + BoundedContinuousFunction.const PathT M
  have hΘ1_0 : ∀ c γ, 0 ≤ Θ1 c γ := fun c γ => by
    simp only [Θ1, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply, ThetaF_apply]
    linarith [(abs_le.1 (hFM (negHalf (Gam (z0 c) s0 γ)))).1]
  have hs01 : s0 < 1 := by linarith
  have hΘ1n : ∀ c, NegOnly (Θ1 c) := fun c =>
    negOnly_add_const (negOnly_ThetaF F (z0 c) hlam0.le hs01) M
  have hΘ1l : ∀ c, NegLip (Θ1 c) := fun c => negLip_Theta1 F hF (z0 c) hlam0.le hs01 M
  -- eventual transfers for all cells
  have E1 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells, (∫ γ in K2 (gc c - kk d), Θ1 c γ ∂ν) - σ ≤
      ∫ X in LowWB L (gc c) 0, Θ1 c (IPath L X) ∂(mu p) := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    filter_upwards [WT_lowerB (p := p) hp B hB hind (Θ1 c) (hΘ1_0 c) (hΘ1n c) (hΘ1l c)
      (gc c - kk d) (κ := d / 2) (by positivity) hσ] with L hL
    rwa [show 2 * (d / 2) = d by ring, sub_add_cancel] at hL
  have E2 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells,
      ∫ X in UpWB L (gc c + kk (2 * d)), Θ1 c (IPath L X) ∂(mu p) ≤
        (∫ γ in K2 (gc c + kk (3 * d)), Θ1 c γ ∂ν) + σ := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    filter_upwards [WT_upperB (p := p) hp B hB hind (Θ1 c) (hΘ1_0 c) (hΘ1n c) (hΘ1l c)
      (gc c + kk (2 * d)) (κ := d / 2) (by positivity) hσ] with L hL
    rwa [show 2 * (d / 2) = d by ring, add_assoc, kk_add, show 2 * d + d = 3 * d by ring] at hL
  have E3 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells,
      (ν (K2 (gc c - kk d))).toReal - σ ≤ (mu p (LowWB L (gc c) 0)).toReal := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    filter_upwards [T1_upB B hB hind p hp (gc c - kk d) (κ := d) hd (η := σ) hσ] with L hL
    rwa [sub_add_cancel] at hL
  have E4 : ∀ᶠ L : ℕ in atTop, ∀ c ∈ cells,
      (mu p (UpWB L (gc c + kk (2 * d)))).toReal ≤ (ν (K2 (gc c + kk (3 * d)))).toReal + σ := by
    refine (Filter.eventually_all_finset cells).2 fun c _ => ?_
    filter_upwards [T2B' (p := p) hp B hB hind (gc c + kk (2 * d)) (κ := d) hd hσ] with L hL
    rwa [add_assoc, kk_add, show 2 * d + d = 3 * d by ring] at hL
  have E5 : ∀ᶠ L : ℕ in atTop, 4 * M * (mu p (BadF L d)).toReal ≤ η * r := by
    have h := (tendsto_BadF (p := p) hp hd).const_mul (4 * M)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  have hLt : Tendsto (fun n : ℕ => n - ⌈lam0 * n⌉₊) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨2 * b + 2, fun n hn => ?_⟩
    have h1 : (⌈lam0 * n⌉₊ : ℝ) < lam0 * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : lam0 * (n : ℝ) ≤ n / 4 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : ((2 * b + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have : (⌈lam0 * n⌉₊ : ℝ) + b ≤ n := by push_cast at h3; linarith
    have : ⌈lam0 * n⌉₊ + b ≤ n := by exact_mod_cast this
    omega
  have hE := hLt.eventually (E1.and (E2.and (E3.and (E4.and E5))))
  have hbig : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ lam0 * n ∧ (7 / d) ^ 2 ≤ (n : ℝ) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlam0
    exact (this.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  filter_upwards [hE, eventually_ge_atTop (max n1 n2), hbig] with n hEn hn12 hb
  obtain ⟨E1n, E2n, E3n, E4n, E5n⟩ := hEn
  obtain ⟨hb8, hb7⟩ := hb
  have hn1 : n1 ≤ n := le_of_max_le_left hn12
  have hn2 : n2 ≤ n := le_of_max_le_right hn12
  -- the cut `m = ⌈λ₀ n⌉`
  set m := ⌈lam0 * n⌉₊
  set L := n - m
  have hnr0 : (0 : ℝ) < n := by nlinarith
  have hm1 : lam0 * n ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < lam0 * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmle : (m : ℝ) ≤ n / 2 := by nlinarith
  have hmn : m ≤ n := by have : (m : ℝ) ≤ n := by linarith
                         exact_mod_cast this
  have hmn' : m < n := by have : (m : ℝ) < n := by linarith
                          exact_mod_cast this
  have hLr : (L : ℝ) = n - m := by simp only [L]; rw [Nat.cast_sub hmn]
  have hL2 : (n : ℝ) / 2 ≤ L := by rw [hLr]; linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hLpos
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr0
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hsnL : √(n : ℝ) ≤ 2 * √(L : ℝ) := by
    rw [show 2 * √(L : ℝ) = √(4 * L) by rw [Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0m : s0 ≤ (m : ℝ) / n := by rw [le_div_iff₀ hnr0]; linarith
  have hsn1 : (m : ℝ) / n ≤ s0 + 1 / n := by
    rw [div_le_iff₀ hnr0, add_mul, div_mul_cancel₀ _ hnr0.ne']; linarith
  have hsh : (m : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hnr0]; linarith
  have herr : 7 / √(n : ℝ) ≤ d := by
    have h1 := Real.sqrt_le_sqrt hb7
    rw [Real.sqrt_sq (by positivity)] at h1
    rw [div_le_iff₀ hsn]
    have := (div_le_iff₀ hd).1 h1
    linarith
  -- the good part
  obtain ⟨m1, hm11, hm12, hG1⟩ := hinit n hn1
  have hmm1 : m ≤ m1 := Nat.ceil_le.2 hm11
  have hG : (1 - η) * (mu p (JnO n)).toReal ≤ (mu p (JnO n ∩ GmO m ζ n)).toReal :=
    hG1.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.inter_subset_inter_right _ (GmO_anti hmm1 ζ n))))
  have hE := hrev n hn2 m (by linarith) (by linarith)
  set Good := GmO m ζ n ∩ EnO m ε
  have hGooddep : DepOn (Finset.Icc (1 : ℤ) m) Good := fun X X' h => by
    exact and_congr (depOn_GmO m ζ n X X' h)
      (depOn_window (a := 1) (b := (m : ℤ)) (fun r => EfO m ε r) X X' h)
  have hGoodm : MeasurableSet Good := hGooddep.measurableSet
  have hbad : (mu p (JnO n \ Good)).toReal ≤ 2 * η * (mu p (JnO n)).toReal := by
    have hsub : JnO n \ Good ⊆ (JnO n \ GmO m ζ n) ∪ (JnO n \ EnO m ε) := by
      rintro X ⟨hJ, hX⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_diff, not_or, not_and, not_not] at hcon
      exact hX ⟨hcon.1 hJ, hcon.2 hJ⟩
    have s1 := PS.real_split (p := p) (JnO n) (GmO m ζ n) (measurableSet_GmO m ζ n)
    have s2 := PS.real_split (p := p) (JnO n) (EnO m ε) (measurableSet_EnO m ε)
    have hEc : (mu p (JnO n ∩ EnO m ε)).toReal = (mu p (EnO m ε ∩ JnO n)).toReal := by
      rw [Set.inter_comm]
    have h1 : (mu p (JnO n \ Good)).toReal ≤
        (mu p (JnO n \ GmO m ζ n)).toReal + (mu p (JnO n \ EnO m ε)).toReal := by
      simp only [← measureReal_def]
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith
  -- cells
  set wf : Seq → Burger → ℝ := fun X b => (cB (window X 1 (m : ℤ)) b : ℝ) / √(L : ℝ)
  set Cell : ℕ × ℕ → Set Seq := fun c => {X | gp c.1 ≤ wf X .H ∧ wf X .H < gp (c.1 + 1) ∧
    gp c.2 ≤ wf X .C ∧ wf X .C < gp (c.2 + 1)}
  have hgps : ∀ i, gp (i + 1) = gp i + d := fun i => by simp only [gp]; push_cast; ring
  have hCelldep : ∀ c, DepOn (Finset.Icc (1 : ℤ) m) (Cell c) := fun c X X' h => by
    have hw : window X 1 (m : ℤ) = window X' 1 (m : ℤ) := window_eq_of_agree h
    simp only [Cell, wf, Set.mem_ofPred_eq, hw]
  set Goodc : ℕ × ℕ → Set Seq := fun c => Good ∩ Cell c
  have hGcdep : ∀ c, DepOn (Finset.Icc (1 : ℤ) m) (Goodc c) := fun c X X' h => by
    simp only [Goodc, Set.mem_inter_iff]
    rw [hGooddep X X' h, hCelldep c X X' h]
  have hGcm : ∀ c, MeasurableSet (Goodc c) := fun c => (hGcdep c).measurableSet
  have hwf : ∀ X ∈ Good, ∀ b, ε' ≤ wf X b ∧ wf X b ≤ 2 * ζ := by
    rintro X ⟨⟨h0, hwin⟩, ⟨-, hBu⟩⟩ b
    constructor
    · simp only [wf]
      rw [le_div_iff₀ hsL]
      have hsm : √lam0 * √(L : ℝ) ≤ √(m : ℝ) := by
        rw [← Real.sqrt_mul hlam0.le]
        refine Real.sqrt_le_sqrt ?_
        have : (L : ℝ) ≤ n := by rw [hLr]; linarith
        nlinarith
      calc ε' * √(L : ℝ) = ε * (√lam0 * √(L : ℝ)) := by simp only [ε']; ring
        _ ≤ ε * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm hε.le
        _ ≤ _ := hBu b
    · simp only [wf]
      rw [div_le_iff₀ hsL]
      have h1 := cB_add_cO_add_cF_le (window X 1 (m : ℤ)) b
      have h1' : (cB (window X 1 (m : ℤ)) b : ℝ) ≤ (window X 1 (m : ℤ)).length := by
        have : cB (window X 1 (m : ℤ)) b ≤ (window X 1 (m : ℤ)).length := by omega
        exact_mod_cast this
      have h2 := hwin m (Finset.mem_Icc.2 ⟨hm1', le_rfl⟩)
      have : ζ * √(n : ℝ) ≤ ζ * (2 * √(L : ℝ)) := mul_le_mul_of_nonneg_left hsnL hζ.le
      linarith
  have hcov : Good ⊆ ⋃ c ∈ cells, Cell c := by
    intro X hX
    have hidx : ∀ b, ∃ i : ℕ, i < K ∧ gp i ≤ wf X b ∧ wf X b < gp (i + 1) := by
      intro b
      obtain ⟨hw1, hw2⟩ := hwf X hX b
      obtain ⟨i, hi1, hi2⟩ := grid_floor (g0 := a0) hd (x := wf X b) (by simp only [a0]; linarith)
      refine ⟨i, ?_, hi1, by simp only [gp]; push_cast at hi2 ⊢; linarith⟩
      have hK : 2 * ζ ≤ a0 + (⌈2 * ζ / d⌉₊ : ℕ) * d := by
        have := Nat.le_ceil (2 * ζ / d)
        have := (div_le_iff₀ hd).1 this
        linarith
      have := grid_le (N := ⌈2 * ζ / d⌉₊) hd hi1 (hw2.trans hK)
      omega
    obtain ⟨i, hiK, hi1, hi2⟩ := hidx .H
    obtain ⟨j, hjK, hj1, hj2⟩ := hidx .C
    simp only [Set.mem_iUnion]
    exact ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hiK, Finset.mem_range.2 hjK⟩,
      hi1, hi2, hj1, hj2⟩
  have hdisj : Set.PairwiseDisjoint (↑cells) (fun c => JnO n ∩ Goodc c) := by
    intro c _ c' _ hne
    refine Set.disjoint_left.2 fun X hX hX' => hne ?_
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hX
    obtain ⟨-, -, h1', h2', h3', h4'⟩ := hX'
    rw [hgps] at h2 h4 h2' h4'
    have e1 := grid_unique hd h1 (by simp only [gp] at h2 ⊢; push_cast; linarith) h1'
      (by simp only [gp] at h2' ⊢; push_cast; linarith)
    have e2 := grid_unique hd h3 (by simp only [gp] at h4 ⊢; push_cast; linarith) h3'
      (by simp only [gp] at h4' ⊢; push_cast; linarith)
    exact Prod.ext e1 e2
  have hJG : JnO n ∩ Good = ⋃ c ∈ cells, JnO n ∩ Goodc c := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Goodc, exists_prop]
    constructor
    · rintro ⟨hJ, hG⟩
      have := hcov hG
      simp only [Set.mem_iUnion, exists_prop] at this
      obtain ⟨c, hc, hX⟩ := this
      exact ⟨c, hc, hJ, hG, hX⟩
    · rintro ⟨c, -, hJ, hG, -⟩; exact ⟨hJ, hG⟩
  have hintF : Integrable (fun X => F (negHalf (refl (ZnPath n X 1)))) (mu p) := by
    refine Integrable.of_bound (C := ‖F‖) ?_ (Eventually.of_forall fun X => F.norm_coe_le_norm _)
    exact (F.continuous.measurable.comp (continuous_negHalf.measurable.comp
      (continuous_refl.measurable.comp (measurable_ZnPath1 n)))).aestronglyMeasurable
  have hsumP : (mu p (JnO n ∩ Good)).toReal = ∑ c ∈ cells, (mu p (JnO n ∩ Goodc c)).toReal := by
    rw [hJG, measure_biUnion_finset hdisj (fun c _ => (measurableSet_JnO n).inter (hGcm c)),
      ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
  have hsumI : ∫ X in JnO n ∩ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) =
      ∑ c ∈ cells, ∫ X in JnO n ∩ Goodc c, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) := by
    rw [hJG]
    exact integral_biUnion_finset cells (fun c _ => (measurableSet_JnO n).inter (hGcm c)) hdisj
      (fun c _ => hintF.integrableOn)
  -- one cell
  set Err := 3 * ζ + 2 * d
  have hcell : ∀ c ∈ cells, |∫ X in JnO n ∩ Goodc c, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
      Mh * (mu p (JnO n ∩ Goodc c)).toReal| ≤
        (3 * η + (Err + d + η)) * (mu p (JnO n ∩ Goodc c)).toReal := by
    intro c hc
    by_cases hne : (Goodc c).Nonempty
    · obtain ⟨X0, hX0G, hX0C⟩ := hne
      have hgH : gp c.1 ≤ 2 * ζ := hX0C.1.trans (hwf X0 hX0G .H).2
      have hgC : gp c.2 ≤ 2 * ζ := hX0C.2.2.1.trans (hwf X0 hX0G .C).2
      have hgc : ∀ b, a0 ≤ crd b (gc c) ∧ crd b (gc c) ≤ 2 * ζ := fun b => by
        cases b
        · exact ⟨hgp0 _, hgC⟩
        · exact ⟨hgp0 _, hgH⟩
      have hgnorm : ‖gc c‖ ≤ 2 * ζ := by
        refine norm_le_of_crd fun b => ?_
        rw [abs_of_nonneg (by linarith [(hgc b).1])]; exact (hgc b).2
      have hcellb : ∀ X ∈ Goodc c, ∀ b, crd b (gc c) ≤ wf X b ∧ wf X b < crd b (gc c) + d := by
        rintro X ⟨-, h1, h2, h3, h4⟩ b
        cases b
        · exact ⟨h3, by show wf X .C < gp c.2 + d; rw [← hgps]; exact h4⟩
        · exact ⟨h1, by show wf X .H < gp c.1 + d; rw [← hgps]; exact h2⟩
      have hlo : ∀ X ∈ Goodc c, (window X 1 (m : ℤ)).orders = [] ∧
          ∀ b, crd b (gc c) * √(L : ℝ) ≤ cB (window X 1 (m : ℤ)) b := fun X hX =>
        ⟨hX.1.1.1, fun b => by
          have := (hcellb X hX b).1
          simp only [wf] at this
          rwa [le_div_iff₀ hsL] at this⟩
      have hhi : ∀ X ∈ Goodc c, ∀ b, (cB (window X 1 (m : ℤ)) b : ℝ) ≤
          crd b (gc c + kk (2 * d)) * √(L : ℝ) := by
        intro X hX b
        have h1 := (hcellb X hX b).2
        simp only [wf] at h1
        rw [div_lt_iff₀ hsL] at h1
        rw [crd_add_kk]
        nlinarith
      have hpath : ∀ X ∈ Goodc c, (∀ k, Y X k ≠ .flex) →
          dist (negHalf (refl (ZnPath n X 1)))
            (negHalf (Gam (√(1 - s0) • gc c) s0 (refl (ZnPath L (tr (m : ℤ) X) 1)))) ≤ Err := by
        intro X hX hXf
        have := path_compareO hmn' hXf hlam0 hs0m hsn1 hsh hζ.le hd.le hX.1.1.1 hX.1.1.2
          (g := gc c) (by linarith) (fun b => by
            have h := hcellb X hX b
            rw [abs_le]; constructor <;> simp only [wf] at h <;> linarith [h.1, h.2])
          (by linarith)
        refine this.trans ?_
        simp only [Err]; linarith
      have hur : r ≤ (ν (K2 (gc c))).toReal := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (K2_mono fun b => by rw [crd_kk]; exact (hgc b).1))
      have hmono1 : K2 (gc c - kk d) ⊆ K2 (gc c) := K2_mono fun b => by
        rw [crd_sub, crd_kk]; linarith
      have hmono2 : K2 (gc c) ⊆ K2 (gc c + kk (3 * d)) := K2_mono fun b => by
        rw [crd_add_kk]; linarith
      have hσc : (ν (K2 (gc c + kk (3 * d)))).toReal - (ν (K2 (gc c - kk d))).toReal ≤ σ := by
        have h := K2_le_sum ν (y := gc c - kk d) (y' := gc c + kk (3 * d)) (fun b => by
          rw [crd_sub, crd_kk, crd_add_kk]; linarith)
        have hb : ∀ b, (ν (Kc b (crd b (gc c + kk (3 * d))))).toReal -
            (ν (Kc b (crd b (gc c - kk d)))).toReal < σ / 2 := by
          intro b
          rw [crd_add_kk, crd_sub, crd_kk]
          have hm1 : crd b (gc c) + 3 * d ∈ Set.Icc (0 : ℝ) (a0 + 3) :=
            ⟨by linarith [(hgc b).1], by linarith [(hgc b).2]⟩
          have hm2 : crd b (gc c) - d ∈ Set.Icc (0 : ℝ) (a0 + 3) :=
            ⟨by linarith [(hgc b).1], by linarith [(hgc b).2]⟩
          have hdist : dist (crd b (gc c) + 3 * d) (crd b (gc c) - d) < min dH dC := by
            rw [Real.dist_eq, show crd b (gc c) + 3 * d - (crd b (gc c) - d) = 4 * d by ring,
              abs_of_pos (by linarith)]
            exact lt_min (by linarith) (by linarith)
          cases b
          · have := hucC _ hm1 _ hm2 (hdist.trans_le (min_le_right _ _))
            rw [Real.dist_eq] at this; exact (le_abs_self _).trans_lt this
          · have := hucH _ hm1 _ hm2 (hdist.trans_le (min_le_left _ _))
            rw [Real.dist_eq] at this; exact (le_abs_self _).trans_lt this
        have := hb .H; have := hb .C
        linarith
      have hz0 : ∀ b, 0 < crd b (z0 c) ∧ crd b (z0 c) ≤ ζ0 := fun b => by
        have hsq : 0 < √(1 - s0) := Real.sqrt_pos.2 (by linarith)
        have hsq1 : √(1 - s0) ≤ 1 := sqrt_one_sub_le hlam0.le
        simp only [z0]; rw [KR.crd_smul]
        constructor
        · exact mul_pos hsq (by linarith [(hgc b).1])
        · calc √(1 - s0) * crd b (gc c) ≤ 1 * crd b (gc c) :=
                mul_le_mul_of_nonneg_right hsq1 (by linarith [(hgc b).1])
            _ ≤ ζ0 := by linarith [(hgc b).2]
      have hstay : stayZ (z0 c) s0 = K2 (gc c) := by
        simp only [stayZ, z0]
        rw [inv_smul_smul₀ (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - s0)).ne']
      have hI := hMLF (z0 c) (hz0 .H).1 (hz0 .C).1 (hz0 .H).2 (hz0 .C).2 s0 hlam0 hs0ζ0
      rw [hstay] at hI
      exact cell_estimateB (p := p) B hB (n := n) (m := m) (L := L) hmn rfl hL1 (hGcdep c)
        hlam0 hs01 hlo hhi F hF hM hFM hpath hd.le E5n hMh hr hη0.le hσ.le hσ.le hsm1 hsm2 hur
        hσc hmono1 hmono2 hI (E1n c hc) (E2n c hc) (E3n c hc) (E4n c hc)
    · have he : Goodc c = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      simp [he]
  -- summing over cells
  have hgood : |∫ X in JnO n ∩ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
      Mh * (mu p (JnO n ∩ Good)).toReal| ≤
        (3 * η + (Err + d + η)) * (mu p (JnO n ∩ Good)).toReal := by
    rw [hsumI, hsumP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
  have hbadF : |∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
      Mh * (mu p (JnO n \ Good)).toReal| ≤ 2 * M * (mu p (JnO n \ Good)).toReal := by
    have h1 : |∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)| ≤
        M * (mu p (JnO n \ Good)).toReal := by
      have := norm_setIntegral_le_of_norm_le_const (μ := mu p) (s := JnO n \ Good)
        (f := fun X => F (negHalf (refl (ZnPath n X 1)))) (C := M) (measure_lt_top _ _)
        fun X _ => F.norm_coe_le_norm _
      rwa [Real.norm_eq_abs, measureReal_def] at this
    have h2 : |Mh * (mu p (JnO n \ Good)).toReal| ≤ M * (mu p (JnO n \ Good)).toReal := by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right hMh ENNReal.toReal_nonneg
    calc _ ≤ |∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)| +
          |Mh * (mu p (JnO n \ Good)).toReal| := abs_sub _ _
      _ ≤ _ := by linarith
  have hsplitI : ∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) =
      ∫ X in JnO n ∩ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) +
        ∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) :=
    (integral_inter_add_sdiff hGoodm hintF.integrableOn).symm
  have hsplitP := PS.real_split (p := p) (JnO n) Good hGoodm
  have hPJG : (mu p (JnO n ∩ Good)).toReal ≤ (mu p (JnO n)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hP0 : 0 ≤ (mu p (JnO n ∩ Good)).toReal := ENNReal.toReal_nonneg
  have hErr : 3 * η + (Err + d + η) ≤ 6 * η := by simp only [Err]; linarith
  rw [hsplitI, hsplitP]
  have e : ∫ X in JnO n ∩ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) +
      ∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
      Mh * ((mu p (JnO n ∩ Good)).toReal + (mu p (JnO n \ Good)).toReal) =
      (∫ X in JnO n ∩ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
        Mh * (mu p (JnO n ∩ Good)).toReal) +
      (∫ X in JnO n \ Good, F (negHalf (refl (ZnPath n X 1))) ∂(mu p) -
        Mh * (mu p (JnO n \ Good)).toReal) := by
    ring
  rw [e, ← hsplitP]
  refine (abs_add_le _ _).trans ?_
  have h1 : (3 * η + (Err + d + η)) * (mu p (JnO n ∩ Good)).toReal ≤ 6 * η * (mu p (JnO n)).toReal :=
    (mul_le_mul_of_nonneg_right hErr hP0).trans (mul_le_mul_of_nonneg_left hPJG (by positivity))
  have h2 : 2 * M * (mu p (JnO n \ Good)).toReal ≤ 6 * M * η * (mu p (JnO n)).toReal := by
    have := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2 * M by positivity)
    have h3 : 0 ≤ M * η * (mu p (JnO n)).toReal := by positivity
    linarith
  have h3 : 0 ≤ η * (mu p (JnO n)).toReal := by positivity
  nlinarith

/-- **Theorem `thm-no-order-conv`** (conditional on the imported results): the conditional law
of the reflected path `refl Zⁿ` on `[−1,0]` (i.e. of `Zⁿ|_{[0,1]}` read backward) given that
`X(1,n)` has no orders converges to the meander law `M̂` of `Bs B`, tested against bounded
`1`-Lipschitz functions. -/
theorem no_order_conv (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧ ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  obtain ⟨Mhat, hMp, hML⟩ := ML P' (Bs B) (hB_s hB) (hind_s hind) p hp
  refine ⟨Mhat, hMp, fun F hF => ?_⟩
  set Mh := ∫ γ, F γ ∂Mhat
  have hMh : |Mh| ≤ ‖F‖ := by
    have := norm_integral_le_of_norm_le_const (μ := Mhat) (C := ‖F‖)
      (Eventually.of_forall fun γ => F.norm_coe_le_norm γ)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp 1 one_pos
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact lt_of_lt_of_le (mul_pos hcX (Real.rpow_pos_of_pos hn0 _)) (hX n hn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := 6 + 6 * ‖F‖
  have hC : 0 < C := by positivity
  set η := min (1 / 4) (ε / (2 * C))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη : η ≤ 1 / 4 := min_le_left _ _
  have hηC : C * η < ε := by
    have : η ≤ ε / (2 * C) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this hC.le
    rw [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((nb_keyB Shi Shi2 Sup MU MC B hB hind p hp0 hp F hF Mh
    hMh (fun η hη => hML F hF η hη) hη0 hη).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hk, hn1⟩ := hN n hn
  have hP := hpos n hn1
  rw [Real.dist_eq]
  have e : (∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal - Mh =
      ((∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) - Mh * (mu p (JnO n)).toReal) /
        (mu p (JnO n)).toReal := by field_simp
  show |(∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal - Mh| < ε
  rw [e, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
  calc _ ≤ C * η * (mu p (JnO n)).toReal := hk
    _ < ε * (mu p (JnO n)).toReal := mul_lt_mul_of_pos_right hηC hP

end AO
end GMS
