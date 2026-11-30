import GMSConeTimes.AppCore

/-!
# Appendix A: the analogues of `prop-pos-stack` and of the bounds of `prop-empty-burger-ratio`

`JnO n = {I > n}` (`X(1,n)` has no orders), `EnO n δ = E_n(δ)` (no orders and `≥ δ√n` burgers of
each type). For an event `C` of `X_1 … X_m` on which `X(1,m) = r` with `r` order-free, and
`λ ≤ m/n ≤ 1 − λ`:
* `pos_stackB`: if `r` has `≥ ε√m` burgers of each type, `P(E_n(δ) ∩ C) ≥ (1 − q) P(I > n, C)`;
* `top_boundB`: if `r` has `≥ ε√m` burgers of each type, `P(I > n, C) ≥ ρ P(C)`;
* `bottom_boundB`: if `r` has `< ζ√m` burgers of some type, `P(I > n, C) ≤ β P(C)`.
Proof as for `PosStack` (future word `X(m+1, n)` translated to `X(1, L)`, `L = n − m`, sandwiched by
`compB`/`foldC` and `noOrd_uv`; `coreB`; the one-coordinate transfer `T3B`). No condition on the
`F`s of `r` is needed: `r` has no orders at all.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

def JnO (n : ℕ) : Set Seq := {X | (window X 1 n).orders = []}

def EnO (n : ℕ) (δ : ℝ) : Set Seq := {X | EfO n δ (window X 1 n)}

lemma EnO_sub_JnO (n : ℕ) (δ : ℝ) : EnO n δ ⊆ JnO n := fun _ h => h.1

lemma window_splitO (X : Seq) {m n : ℕ} (hmn : m ≤ n) :
    window X 1 n = reduce (segment X 1 m ++ segment X ((m : ℤ) + 1) n) := by
  unfold window
  rw [Sheffield.Proved.segment_append X 1 m n (by omega) (by omega)]

variable {p : unitInterval}

lemma fut_shiftO (Q : Reduced → Prop) {m n : ℕ} (hmn : m ≤ n) :
    mu p {X | Q (window X ((m : ℤ) + 1) n)} = mu p {X | Q (window X 1 ((n - m : ℕ) : ℤ))} := by
  have := measure_window_shift (p := p) Q 1 ((n - m : ℕ) : ℤ) (m : ℤ)
  rw [show (1 : ℤ) + m = m + 1 by ring, show ((n - m : ℕ) : ℤ) + m = n by
    push_cast [Nat.cast_sub hmn]; ring] at this
  exact this

lemma meas_inter_CO {m n : ℕ} (hmn : m ≤ n) {C : Set Seq}
    (hC : DepOn (Finset.Icc 1 (m : ℤ)) C) (Q : Reduced → Prop) :
    mu p (C ∩ {X | Q (window X ((m : ℤ) + 1) n)}) =
      mu p C * mu p {X | Q (window X 1 ((n - m : ℕ) : ℤ))} := by
  rw [← fut_shiftO Q hmn]
  refine indep_inter p ?_ hC (depOn_window Q)
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy
  omega

lemma lower_CO {m n : ℕ} (hmn : m ≤ n) {C : Set Seq} (hC : DepOn (Finset.Icc 1 (m : ℤ)) C)
    {r : Reduced} (hCr : ∀ X ∈ C, window X 1 m = r) (hr0 : r.orders = [])
    (a : ℝ × ℝ) (ha : ∀ b, crd b a * √((n - m : ℕ) : ℝ) = cB r b) {δ δ' : ℝ}
    (hδ : δ * √(n : ℝ) ≤ δ' * √((n - m : ℕ) : ℝ)) :
    (mu p C).toReal * (mu p (LowWB (n - m) a δ')).toReal ≤ (mu p (EnO n δ ∩ C)).toReal := by
  rw [← ENNReal.toReal_mul]
  set L := n - m
  set Q : Reduced → Prop := fun w : Reduced => ∀ b, (cO w b : ℝ) + cF w ≤
      crd b a * √(L : ℝ) ∧ δ' * √(L : ℝ) ≤ (cB w b : ℝ) + crd b a * √(L : ℝ) - cO w b - cF w
  have e : LowWB L a δ' = {X | Q (window X 1 (L : ℤ))} := rfl
  rw [e, ← meas_inter_CO hmn hC Q]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hXC, hQ⟩ => ⟨?_, hXC⟩)
  simp only [Set.mem_ofPred_eq] at hQ
  have hu : reduce (segment X 1 m) = r := hCr X hXC
  set v := segment X ((m : ℤ) + 1) n
  simp only [EnO, Set.mem_ofPred_eq, EfO]
  rw [window_splitO X hmn]
  have hQ' : ∀ b, (cO (reduce v) b : ℝ) + cF (reduce v) ≤ cB r b ∧
      δ' * √(L : ℝ) ≤ (cB (reduce v) b : ℝ) + cB r b - cO (reduce v) b - cF (reduce v) := by
    intro b; rw [← ha b]; exact hQ b
  refine ⟨compB _ v (by rw [hu]; exact hr0) (by rw [hu]; exact_mod_cast (hQ' .H).1)
    (by rw [hu]; exact_mod_cast (hQ' .C).1), fun b => ?_⟩
  -- burgers of `X(1,n)`
  have hfold := foldC b (reduce v).orders (reduce (segment X 1 m))
  rw [hu] at hfold
  have hcount : cB (reduce (segment X 1 m ++ v)) b =
      cB ((reduce v).orders.foldl Reduced.fill r) b + cB (reduce v) b := by
    rw [reduce_uv, hu]; simp only [cB, List.count_append]
  have hfold' : (cB r b : ℝ) ≤ cB ((reduce v).orders.foldl Reduced.fill r) b + cO (reduce v) b +
      cF (reduce v) := by exact_mod_cast hfold
  have : (cB (reduce (segment X 1 m ++ v)) b : ℝ) =
      cB ((reduce v).orders.foldl Reduced.fill r) b + cB (reduce v) b := by exact_mod_cast hcount
  linarith [(hQ' b).2]

lemma upper_CO {m n : ℕ} (hmn : m ≤ n) {C : Set Seq} (hC : DepOn (Finset.Icc 1 (m : ℤ)) C)
    {r : Reduced} (hCr : ∀ X ∈ C, window X 1 m = r) (S : Reduced → Prop)
    (hS : ∀ w : Reduced, (∀ b, cO w b ≤ cB r b) → S w) :
    (mu p (JnO n ∩ C)).toReal ≤
      (mu p C).toReal * (mu p {X | S (window X 1 ((n - m : ℕ) : ℤ))}).toReal := by
  rw [← ENNReal.toReal_mul, ← meas_inter_CO hmn hC S]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hJ, hXC⟩ => ⟨hXC, ?_⟩)
  simp only [Set.mem_ofPred_eq]
  refine hS _ fun b => ?_
  simp only [JnO, Set.mem_ofPred_eq] at hJ
  rw [window_splitO X hmn] at hJ
  have := noOrd_uv _ _ hJ b
  rwa [show reduce (segment X 1 m) = r from hCr X hXC] at this

lemma negOnly_PhiUp1 (b : Burger) (c κ : ℝ) : NegOnly (PhiUp1 b c κ) := fun γ γ' h => by
  rw [PhiUp1_apply, PhiUp1_apply, Nc_congr h]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

include hB hind hp

/-- **The analogue of Lemma `prop-pos-stack`.** -/
theorem pos_stackB (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (Sup : Imported.BMSupport) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 1 / 2) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc 1 (m : ℤ)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X 1 m = r) → r.orders = [] →
        (∀ b, ε * √(m : ℝ) ≤ cB r b) →
        (1 - q) * (mu p (JnO n ∩ C)).toReal ≤ (mu p (EnO n δ ∩ C)).toReal := by
  obtain ⟨δc, hδc, hcore⟩ := coreB B hB hind p hp MU MC Sup hq0 hq1
  refine ⟨δc * √lam, by positivity, fun δ hδ hδ0 ε hε => ?_⟩
  obtain ⟨ρ, hρ, θ, hθ, hev⟩ := hcore (ε * √lam) (by positivity)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  obtain ⟨n0, hn0⟩ := choose_n hlam0 (by norm_num : (0 : ℝ) < 1 / 2) (a := 1) one_pos L0
  refine ⟨n0, fun n hn m hm1 hm2 C hC r hCr hr0 hrB => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, -⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL0' : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg L0 : (0 : ℝ) ≤ L0)]
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0'
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a := pt fun b => (cB r b : ℝ) / √(L : ℝ)
  have ha : ∀ b, crd b a * √(L : ℝ) = cB r b := fun b => by
    rw [crd_pt]; field_simp
  have hsm : √lam * √(L : ℝ) ≤ √(m : ℝ) :=
    sqrt_le_of hlam0.le (by nlinarith) hL0'.le
  have hsn : √lam * √(n : ℝ) ≤ √(L : ℝ) := sqrt_le_of hlam0.le hL1 hn0'
  have haε : ∀ b, ε * √lam ≤ crd b a := fun b => by
    rw [crd_pt, le_div_iff₀ hsL]
    calc ε * √lam * √(L : ℝ) = ε * (√lam * √(L : ℝ)) := by ring
      _ ≤ ε * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm hε.le
      _ ≤ _ := hrB b
  obtain ⟨-, hratio⟩ := hL0 L hLL0 a haε
  have hup := upper_CO (p := p) hmn hC hCr (fun w => w ∈ {w' | ∀ b, (cO w' b : ℝ) ≤
      crd b (a + kk θ) * √(L : ℝ)}) (fun w hw b => by
        rw [crd_add_kk, add_mul, ha b]
        have := hw b
        have : (cO w b : ℝ) ≤ cB r b := by exact_mod_cast this
        nlinarith)
  have hlow := lower_CO (p := p) hmn hC hCr hr0 a ha (δ := δ) (δ' := δc) (by
    calc δ * √(n : ℝ) ≤ δc * √lam * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right hδ0 (Real.sqrt_nonneg _)
      _ = δc * (√lam * √(n : ℝ)) := by ring
      _ ≤ δc * √(L : ℝ) := mul_le_mul_of_nonneg_left hsn hδc.le)
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  have hup' : (mu p (JnO n ∩ C)).toReal ≤ (mu p C).toReal * (mu p (UpWB L (a + kk θ))).toReal :=
    hup
  calc (1 - q) * (mu p (JnO n ∩ C)).toReal
      ≤ (1 - q) * ((mu p C).toReal * (mu p (UpWB L (a + kk θ))).toReal) :=
        mul_le_mul_of_nonneg_left hup' (by linarith)
    _ = (mu p C).toReal * ((1 - q) * (mu p (UpWB L (a + kk θ))).toReal) := by ring
    _ ≤ (mu p C).toReal * (mu p (LowWB L a δc)).toReal := mul_le_mul_of_nonneg_left hratio hC0
    _ ≤ _ := hlow

/-- **Top bound** (forward). -/
theorem top_boundB (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (Sup : Imported.BMSupport) {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc 1 (m : ℤ)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X 1 m = r) → r.orders = [] →
        (∀ b, ε * √(m : ℝ) ≤ cB r b) →
        ρ * (mu p C).toReal ≤ (mu p (JnO n ∩ C)).toReal := by
  obtain ⟨δc, hδc, hcore⟩ := coreB B hB hind p hp MU MC Sup (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ, θ, hθ, hev⟩ := hcore (ε * √lam) (by positivity)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  obtain ⟨n0, hn0⟩ := choose_n hlam0 (by norm_num : (0 : ℝ) < 1 / 2) (a := 2) (by norm_num) L0
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, n0,
    fun n hn m hm1 hm2 C hC r hCr hr0 hrB => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, -⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL0' : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg L0 : (0 : ℝ) ≤ L0)]
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0'
  set a := pt fun b => (cB r b : ℝ) / √(L : ℝ)
  have ha : ∀ b, crd b a * √(L : ℝ) = cB r b := fun b => by
    rw [crd_pt]; field_simp
  have hsm : √lam * √(L : ℝ) ≤ √(m : ℝ) :=
    sqrt_le_of hlam0.le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hL0'.le
  have haε : ∀ b, ε * √lam ≤ crd b a := fun b => by
    rw [crd_pt, le_div_iff₀ hsL]
    calc ε * √lam * √(L : ℝ) = ε * (√lam * √(L : ℝ)) := by ring
      _ ≤ ε * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm hε.le
      _ ≤ _ := hrB b
  obtain ⟨hρL, -⟩ := hL0 L hLL0 a haε
  have hlow := lower_CO (p := p) hmn hC hCr hr0 a ha (δ := 0) (δ' := δc) (by
    rw [zero_mul]; positivity)
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  calc min ρ 1 * (mu p C).toReal ≤ ρ * (mu p C).toReal :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
    _ ≤ (mu p (LowWB L a δc)).toReal * (mu p C).toReal := mul_le_mul_of_nonneg_right hρL hC0
    _ = (mu p C).toReal * (mu p (LowWB L a δc)).toReal := by ring
    _ ≤ (mu p (EnO n 0 ∩ C)).toReal := hlow
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.inter_subset_inter_left _ (EnO_sub_JnO n 0)))

/-- **One-coordinate upper transfer** (forward windows). -/
theorem T3B (b : Burger) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (mu p {X | (cO (window X 1 L) b : ℝ) ≤ c * √(L : ℝ)}).toReal ≤
      (nuZ P' (Bs B) p (Kc b (c + 2 * κ))).toReal + η := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set Φ := PhiUp1 b (c + κ) κ
  have hlim := burger_limit p 1 one_pos P' B hB hind (reflT Φ)
  rw [integral_reflT B hB p (negOnly_PhiUp1 b _ κ)] at hlim
  have hI : ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' ≤ (nuZ P' (Bs B) p (Kc b (c + 2 * κ))).toReal := by
    rw [integral_nuZ (Bs B) (hB_s hB)]
    refine PS.integral_le_closed _ Φ (fun γ => mkT_le_one _ _ γ) _ (isClosed_Kc _ _)
      (fun γ hγ => ?_) (fun γ => mkT_nonneg _ _ γ)
    have hN := PhiUp1_pos hκ hγ
    intro t ht
    have := Nc_lt hN t ht
    linarith
  set Bad : ℕ → Set Seq := fun L => {X | κ * √(L : ℝ) ≤ (cF (window X 1 L) : ℝ)}
  have hBadm : ∀ L, MeasurableSet (Bad L) := fun L =>
    (depOn_window (a := 1) (b := (L : ℤ)) (fun r => κ * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet
  have hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0) := by
    have := tendsto_bad hp hκ (fun _ : ℕ => (1 : ℤ))
    refine this.congr fun L => ?_
    simp only [Bad, show (1 : ℤ) + L - 1 = L by ring]
  set S : ℕ → Set Seq := fun L => {X | (cO (window X 1 L) b : ℝ) ≤ c * √(L : ℝ)}
  have hSm : ∀ L, MeasurableSet (S L) := fun L =>
    (depOn_window (a := 1) (b := (L : ℤ)) (fun r => (cO r b : ℝ) ≤ c * √(L : ℝ))).measurableSet
  have hle : ∀ L, 1 ≤ L → (mu p (S L)).toReal ≤
      ∫ X, reflT Φ (ZnPath L X 1) ∂(mu p) + (mu p (Bad L)).toReal := by
    intro L hL
    have hint : Integrable (fun X => reflT Φ (ZnPath L X 1)) (mu p) :=
      Integrable.of_bound (((reflT Φ).continuous.measurable.comp
        (measurable_ZnPath1 L)).aestronglyMeasurable) 1 (Eventually.of_forall fun X => by
          rw [reflT_apply, Real.norm_eq_abs]
          have h0 : 0 ≤ Φ (refl (ZnPath L X 1)) := mkT_nonneg _ _ _
          rw [abs_of_nonneg h0]; exact mkT_le_one _ _ _)
    have hi2 : Integrable ((Bad L).indicator (1 : Seq → ℝ)) (mu p) :=
      (integrable_const (μ := mu p) (1 : ℝ)).indicator (hBadm L)
    rw [← measureReal_def, ← integral_indicator_one (hSm L), ← measureReal_def,
      ← integral_indicator_one (hBadm L), ← integral_add hint hi2]
    refine integral_mono_ae ((integrable_const (μ := mu p) (1 : ℝ)).indicator (hSm L))
      (hint.add hi2) ?_
    filter_upwards [ae_noflex p] with X hX
    by_cases hXS : X ∈ S L
    · rw [Set.indicator_of_mem hXS, Pi.one_apply]
      by_cases hB' : X ∈ Bad L
      · rw [Set.indicator_of_mem hB', Pi.one_apply]
        have : 0 ≤ Φ (refl (ZnPath L X 1)) := mkT_nonneg _ _ _
        simp only [reflT_apply]; linarith
      · rw [Set.indicator_of_notMem hB', add_zero, reflT_apply]
        have hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ) := by
          simp only [Bad, Set.mem_ofPred_eq, not_le] at hB'; exact hB'
        refine le_of_eq (PhiUp1_one hκ (Nc_le_zero fun t ht => ?_)).symm
        rw [refl_apply]
        have ht' : (0 : ℝ) ≤ -(t : ℝ) := by linarith
        have hwalk : ∀ j : ℤ, 0 ≤ j → j ≤ L → -((c + κ) * √(L : ℝ)) ≤ dB X b j := by
          intro j hj0 hjL
          have h1 := neg_dB_le hX b hj0 hjL (m := L)
          have h2 : (cO (window X 1 L) b : ℝ) ≤ c * √(L : ℝ) := hXS
          nlinarith
        have := crd_Zn_ge hL hX b hwalk ⟨-(t : ℝ), neg_mem⟩ ht'
        rw [show -((c + κ) * √(L : ℝ)) / √(L : ℝ) = -(c + κ) by
          field_simp [(Real.sqrt_pos.2 (show (0 : ℝ) < L by exact_mod_cast hL)).ne']] at this
        linarith
    · rw [Set.indicator_of_notMem hXS, reflT_apply]
      exact add_nonneg (mkT_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) X)
  have h1 : ∀ᶠ L in atTop, ∫ X, reflT Φ (ZnPath L X 1) ∂(mu p) <
      ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' + η / 2 := hlim.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ L in atTop, (mu p (Bad L)).toReal < η / 2 :=
    hBad0.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L hL1 hL2 hL3
  linarith [hle L hL3]

/-- **Bottom bound** (forward): a past with few burgers of some type makes `I > n` unlikely. -/
theorem bottom_boundB (MC : Imported.MinCDFCont) {β : ℝ} (hβ : 0 < β) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc 1 (m : ℤ)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X 1 m = r) →
        (∃ b, (cB r b : ℝ) < ζ * √(m : ℝ)) →
        (mu p (JnO n ∩ C)).toReal ≤ β * (mu p C).toReal := by
  obtain ⟨c0, hc0, hG⟩ := G_small (Bs B) (hB_s hB) (hind_s hind) p hp MC (β := β / 2)
    (by positivity)
  have hT : ∀ b : Burger, ∀ᶠ L : ℕ in atTop,
      (mu p {X | (cO (window X 1 L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal < β := fun b => by
    have := T3B B hB hind p hp b (c0 / 2) (κ := c0 / 4) (by positivity) (η := β / 2)
      (by positivity)
    filter_upwards [this] with L hL
    have := hG b
    rw [show c0 / 2 + 2 * (c0 / 4) = c0 by ring] at hL
    linarith
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 ((hT .H).and (hT .C))
  refine ⟨c0 / 4 * √lam, by positivity, ?_⟩
  obtain ⟨n0, hn0⟩ := choose_n hlam0 (by norm_num : (0 : ℝ) < 1 / 2) (a := 1) one_pos L0
  refine ⟨n0, fun n hn m hm1 hm2 C hC r hCr ⟨b, hb⟩ => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, -⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsn : √lam * √(n : ℝ) ≤ √(L : ℝ) := sqrt_le_of hlam0.le hL1 hn0'
  have hsmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hbound : (cB r b : ℝ) ≤ c0 / 2 * √(L : ℝ) := by
    have h2 : c0 / 4 * √lam * √(n : ℝ) ≤ c0 / 4 * √(L : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsn (by positivity)
    have h3 : c0 / 4 * √lam * √(m : ℝ) ≤ c0 / 4 * √lam * √(n : ℝ) :=
      mul_le_mul_of_nonneg_left hsmn (by positivity)
    have h4 : (0 : ℝ) ≤ c0 / 4 * √(L : ℝ) := by positivity
    linarith
  have hup := upper_CO (p := p) hmn hC hCr
    (fun w => w ∈ {w' : Reduced | (cO w' b : ℝ) ≤ c0 / 2 * √(L : ℝ)}) (fun w hw => by
      simp only [Set.mem_ofPred_eq]
      have := hw b
      have : (cO w b : ℝ) ≤ cB r b := by exact_mod_cast this
      linarith)
  have hT' : (mu p {X | (cO (window X 1 L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal ≤ β := by
    obtain ⟨h1, h2⟩ := hL0 L hLL0
    cases b
    · exact h2.le
    · exact h1.le
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  calc (mu p (JnO n ∩ C)).toReal
      ≤ (mu p C).toReal * (mu p {X | (cO (window X 1 L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal := hup
    _ ≤ (mu p C).toReal * β := mul_le_mul_of_nonneg_left hT' hC0
    _ = β * (mu p C).toReal := by ring

end AO
end GMS
