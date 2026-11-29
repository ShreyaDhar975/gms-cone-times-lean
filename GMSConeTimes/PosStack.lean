import GMSConeTimes.StackCore

/-!
# Lemma `prop-pos-stack` and the two comparison bounds of Lemma `prop-empty-burger-ratio`

Notation of §4: `J > n` iff `X(−n,−1)` has no burgers (`Jn n`); `E_n(δ)` (`En n δ`);
`F_m = {cF(X(−m,−1)) ≤ m^ν}`.

For an event `C` determined by `X_{−m} … X_{−1}` on which `X(−m,−1) = r` (for instance
`C = {X_{−m} … X_{−1} = x}`), with `r` free of burgers and `cF(r) ≤ m^ν`, and `λ ≤ m/n ≤ 1 − λ`:

* `pos_stack` (**Lemma `prop-pos-stack`**): if `r` has `≥ ε√m` orders of each type, then
  `P(E_n(δ) ∩ C) ≥ (1 − q) P(J > n, C)` for `δ ≤ δ₀(q, λ)` (independent of `ε`) and `n ≥ n_*`;
* `top_bound`: if `r` has `≥ ε√m` orders of each type, `P(J > n, C) ≥ ρ P(C)`;
* `bottom_bound`: if `r` has `< ζ√m` orders of some type, `P(J > n, C) ≤ β P(C)`, where
  `ζ = ζ(β, λ)` (this is eq. `eqn-bottom-bound`).

Proof: conditionally on `C`, the events are sandwiched between events for the future word
`X(−n,−m−1)` (`PS.compA`, `PS.cO_comb`, `PS.noBurger_imp`), which is independent of `C`, and
translation invariance moves it to `X(1−L, 0)`, `L = n − m`; then `PS.core` and `PS.T3`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Events -/

def Jn (n : ℕ) : Set Seq := {X | (window X (-(n : ℤ)) (-1)).burgers = []}

def En (n : ℕ) (δ : ℝ) : Set Seq := {X | Ef n δ (window X (-(n : ℤ)) (-1))}

lemma measurableSet_Jn (n : ℕ) : MeasurableSet (Jn n) :=
  (depOn_window (a := -(n : ℤ)) (b := -1) (fun r => r.burgers = [])).measurableSet

lemma measurableSet_En (n : ℕ) (δ : ℝ) : MeasurableSet (En n δ) :=
  (depOn_window (a := -(n : ℤ)) (b := -1) (fun r => Ef n δ r)).measurableSet

lemma En_sub_Jn (n : ℕ) (δ : ℝ) : En n δ ⊆ Jn n := fun _ h => h.1

lemma En_anti (n : ℕ) {δ δ' : ℝ} (h : δ ≤ δ') : En n δ' ⊆ En n δ := fun X hX =>
  ⟨hX.1, fun b => (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans (hX.2 b)⟩

lemma window_split (X : Seq) {m n : ℕ} (hmn : m ≤ n) :
    window X (-(n : ℤ)) (-1) =
      reduce (segment X (-(n : ℤ)) (-(m : ℤ) - 1) ++ segment X (-(m : ℤ)) (-1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X (-(n : ℤ)) (-(m : ℤ) - 1) (-1) (by omega) (by omega),
    show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]

lemma Jn_sub_Jm {m n : ℕ} (hmn : m ≤ n) : Jn n ⊆ Jn m := fun X hX => by
  simp only [Jn, Set.mem_ofPred_eq] at hX ⊢
  rw [window_split X hmn] at hX
  have := fun b => cB_le_uv (segment X (-(n : ℤ)) (-(m : ℤ) - 1)) (segment X (-(m : ℤ)) (-1)) b
  refine eq_nil_of_counts ?_ ?_
  · have h := this .H; simp only [cB, hX] at h; simpa [cB, window] using h
  · have h := this .C; simp only [cB, hX] at h; simpa [cB, window] using h

/-! ### Independence of the past and the future -/

variable {p : unitInterval}

lemma fut_shift (Q : Reduced → Prop) {m n : ℕ} (hmn : m ≤ n) :
    mu p {X | Q (window X (-(n : ℤ)) (-(m : ℤ) - 1))} = mu p {X | Q (wL X (n - m))} := by
  have := measure_window_shift (p := p) Q (1 - ((n - m : ℕ) : ℤ)) 0 (-(m : ℤ) - 1)
  rw [show (1 - ((n - m : ℕ) : ℤ)) + (-(m : ℤ) - 1) = -(n : ℤ) by push_cast [Nat.cast_sub hmn]; ring,
    show (0 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) - 1 by ring] at this
  exact this

lemma meas_inter_C {m n : ℕ} (hmn : m ≤ n) {C : Set Seq}
    (hC : DepOn (Finset.Icc (-(m : ℤ)) (-1)) C) (Q : Reduced → Prop) :
    mu p (C ∩ {X | Q (window X (-(n : ℤ)) (-(m : ℤ) - 1))}) =
      mu p C * mu p {X | Q (wL X (n - m))} := by
  rw [← fut_shift Q hmn]
  refine indep_inter p ?_ hC (depOn_window Q)
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy
  omega

/-- Lower comparison. -/
lemma lower_C {m n : ℕ} (hmn : m ≤ n) {C : Set Seq} (hC : DepOn (Finset.Icc (-(m : ℤ)) (-1)) C)
    {r : Reduced} (hCr : ∀ X ∈ C, window X (-(m : ℤ)) (-1) = r) (hr0 : r.burgers = [])
    (a : ℝ × ℝ) (ha : ∀ b, crd b a * √((n - m : ℕ) : ℝ) = cO r b) {δ δ' : ℝ}
    (hδ : δ * √(n : ℝ) ≤ δ' * √((n - m : ℕ) : ℝ)) :
    (mu p C).toReal * (mu p (LowW (n - m) a δ')).toReal ≤ (mu p (En n δ ∩ C)).toReal := by
  rw [← ENNReal.toReal_mul]
  set Q : Reduced → Prop := fun w : Reduced => ∀ b, (cB w b : ℝ) ≤
      crd b a * √((n - m : ℕ) : ℝ) ∧ δ' * √((n - m : ℕ) : ℝ) ≤
        (cO w b : ℝ) + crd b a * √((n - m : ℕ) : ℝ) - cB w b
  have e : LowW (n - m) a δ' = {X | Q (wL X (n - m))} := rfl
  rw [e, ← meas_inter_C hmn hC Q]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hXC, hQ⟩ => ⟨?_, hXC⟩)
  simp only [Set.mem_ofPred_eq] at hQ
  have hv : reduce (segment X (-(m : ℤ)) (-1)) = r := hCr X hXC
  set u := segment X (-(n : ℤ)) (-(m : ℤ) - 1)
  have hw : reduce u = window X (-(n : ℤ)) (-(m : ℤ) - 1) := rfl
  simp only [En, Set.mem_ofPred_eq, Ef]
  rw [window_split X hmn]
  have hQ' : ∀ b, (cB (reduce u) b : ℝ) ≤ cO r b ∧
      δ' * √((n - m : ℕ) : ℝ) ≤ (cO (reduce u) b : ℝ) + cO r b - cB (reduce u) b := by
    intro b; rw [← ha b]; exact hQ b
  refine ⟨compA u _ (by rw [hv]; exact hr0) (by rw [hv]; exact_mod_cast (hQ' .H).1)
    (by rw [hv]; exact_mod_cast (hQ' .C).1), fun b => ?_⟩
  have h1 := cO_comb u (segment X (-(m : ℤ)) (-1)) b
  rw [hv] at h1
  have h1' : (cO (reduce u) b : ℝ) + cO r b ≤ cO (reduce (u ++ segment X (-(m : ℤ)) (-1))) b +
      cB (reduce u) b := by exact_mod_cast h1
  linarith [(hQ' b).2]

/-- Upper comparison. -/
lemma upper_C {m n : ℕ} (hmn : m ≤ n) {C : Set Seq} (hC : DepOn (Finset.Icc (-(m : ℤ)) (-1)) C)
    {r : Reduced} (hCr : ∀ X ∈ C, window X (-(m : ℤ)) (-1) = r) (S : Reduced → Prop)
    (hS : ∀ w : Reduced, (∀ b, cB w b ≤ cO r b + cF r) → S w) :
    (mu p (Jn n ∩ C)).toReal ≤ (mu p C).toReal * (mu p {X | S (wL X (n - m))}).toReal := by
  rw [← ENNReal.toReal_mul, ← meas_inter_C hmn hC S]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hJ, hXC⟩ => ⟨hXC, ?_⟩)
  simp only [Set.mem_ofPred_eq]
  refine hS _ fun b => ?_
  simp only [Jn, Set.mem_ofPred_eq] at hJ
  rw [window_split X hmn] at hJ
  have := noBurger_imp _ _ hJ b
  rwa [show reduce (segment X (-(m : ℤ)) (-1)) = r from hCr X hXC] at this

/-! ### Elementary facts -/

lemma sqrt_le_of {x y c : ℝ} (hc : 0 ≤ c) (h : c * x ≤ y) (hx : 0 ≤ x) :
    √c * √x ≤ √y := by
  rw [← Real.sqrt_mul hc]; exact Real.sqrt_le_sqrt h

/-- The range condition `λ n ≤ m ≤ (1 − λ) n` gives `L = n − m ≥ λ n`. -/
lemma range_facts {lam : ℝ} (hlam0 : 0 < lam) {m n : ℕ} (h1 : lam * n ≤ m)
    (h2 : (m : ℝ) ≤ (1 - lam) * n) :
    m ≤ n ∧ lam * n ≤ ((n - m : ℕ) : ℝ) ∧ ((n - m : ℕ) : ℝ) ≤ n := by
  have hlam : 0 ≤ lam * n := by positivity
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine ⟨hmn, ?_, ?_⟩
  · rw [Nat.cast_sub hmn]; linarith
  · rw [Nat.cast_sub hmn]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

section imports

variable (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
  (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp : (p : ℝ) < 1 / 2)

/-- Choice of `n_*`: `L = n − m ≥ L₀ + 1` and `n^ν + 1 ≤ a √n`. -/
lemma choose_n {lam ν a : ℝ} (hlam : 0 < lam) (hν : ν < 1 / 2) (ha : 0 < a) (L0 : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, (L0 : ℝ) + 1 ≤ lam * n ∧ (n : ℝ) ^ ν + 1 ≤ a * √(n : ℝ) := by
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (pow_add_one_le hν ha)
  refine ⟨max n1 (⌈((L0 : ℝ) + 1) / lam⌉₊), fun n hn => ⟨?_, hn1 n (le_of_max_le_left hn)⟩⟩
  have h := Nat.le_ceil (((L0 : ℝ) + 1) / lam)
  have h2 : (⌈((L0 : ℝ) + 1) / lam⌉₊ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have := (div_le_iff₀ hlam).1 (h.trans h2)
  linarith

include hB hind hp

/-- **Lemma `prop-pos-stack`** (conditional on the imported results). -/
theorem pos_stack (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (Sup : Imported.BMSupport) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 1 / 2) {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν < 1 / 2) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc (-(m : ℤ)) (-1)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X (-(m : ℤ)) (-1) = r) → r.burgers = [] →
        (∀ b, ε * √(m : ℝ) ≤ cO r b) → (cF r : ℝ) ≤ (m : ℝ) ^ ν →
        (1 - q) * (mu p (Jn n ∩ C)).toReal ≤ (mu p (En n δ ∩ C)).toReal := by
  obtain ⟨δc, hδc, hcore⟩ := core B hB hind p hp MU MC Sup hq0 hq1
  refine ⟨δc * √lam, by positivity, fun δ hδ hδ0 ε hε => ?_⟩
  obtain ⟨ρ, hρ, θ, hθ, hev⟩ := hcore (ε * √lam) (by positivity)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  obtain ⟨n0, hn0⟩ := choose_n hlam0 hν (a := θ * √lam) (by positivity) L0
  refine ⟨n0, fun n hn m hm1 hm2 C hC r hCr hr0 hrO hrF => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, hnν⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL0' : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg L0 : (0 : ℝ) ≤ L0)]
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0'
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set a := pt fun b => (cO r b : ℝ) / √(L : ℝ)
  have ha : ∀ b, crd b a * √(L : ℝ) = cO r b := fun b => by
    rw [crd_pt]; field_simp
  -- `√m ≥ √λ √L`
  have hsm : √lam * √(L : ℝ) ≤ √(m : ℝ) :=
    sqrt_le_of hlam0.le (by nlinarith) hL0'.le
  have hsn : √lam * √(n : ℝ) ≤ √(L : ℝ) := sqrt_le_of hlam0.le hL1 hn0'
  have haε : ∀ b, ε * √lam ≤ crd b a := fun b => by
    rw [crd_pt, le_div_iff₀ hsL]
    calc ε * √lam * √(L : ℝ) = ε * (√lam * √(L : ℝ)) := by ring
      _ ≤ ε * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm hε.le
      _ ≤ _ := hrO b
  obtain ⟨-, hratio⟩ := hL0 L hLL0 a haε
  -- `cF(r) ≤ θ √L`
  have hF : (cF r : ℝ) ≤ θ * √(L : ℝ) := by
    have h1 : (m : ℝ) ^ ν ≤ (n : ℝ) ^ ν := Real.rpow_le_rpow hm0' (by exact_mod_cast hmn) hν0
    have h2 : θ * √lam * √(n : ℝ) ≤ θ * √(L : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsn hθ.le
    linarith
  have hup := upper_C (p := p) hmn hC hCr (fun w => w ∈ {w' | ∀ b, (cB w' b : ℝ) ≤
      crd b (a + kk θ) * √(L : ℝ)}) (fun w hw b => by
        rw [crd_add_kk, add_mul, ha b]
        have := hw b
        have : (cB w b : ℝ) ≤ cO r b + cF r := by exact_mod_cast this
        linarith)
  have hlow := lower_C (p := p) hmn hC hCr hr0 a ha (δ := δ) (δ' := δc) (by
    calc δ * √(n : ℝ) ≤ δc * √lam * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right hδ0 (Real.sqrt_nonneg _)
      _ = δc * (√lam * √(n : ℝ)) := by ring
      _ ≤ δc * √(L : ℝ) := mul_le_mul_of_nonneg_left hsn hδc.le)
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  have hup' : (mu p (Jn n ∩ C)).toReal ≤ (mu p C).toReal * (mu p (UpW L (a + kk θ))).toReal :=
    hup
  calc (1 - q) * (mu p (Jn n ∩ C)).toReal
      ≤ (1 - q) * ((mu p C).toReal * (mu p (UpW L (a + kk θ))).toReal) :=
        mul_le_mul_of_nonneg_left hup' (by linarith)
    _ = (mu p C).toReal * ((1 - q) * (mu p (UpW L (a + kk θ))).toReal) := by ring
    _ ≤ (mu p C).toReal * (mu p (LowW L a δc)).toReal := mul_le_mul_of_nonneg_left hratio hC0
    _ ≤ _ := hlow

/-- **Top bound** (`eqn-top-bound`): a good past makes `J > n` uniformly likely. -/
theorem top_bound (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (Sup : Imported.BMSupport) {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc (-(m : ℤ)) (-1)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X (-(m : ℤ)) (-1) = r) → r.burgers = [] →
        (∀ b, ε * √(m : ℝ) ≤ cO r b) →
        ρ * (mu p C).toReal ≤ (mu p (Jn n ∩ C)).toReal := by
  obtain ⟨δc, hδc, hcore⟩ := core B hB hind p hp MU MC Sup (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ, θ, hθ, hev⟩ := hcore (ε * √lam) (by positivity)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  obtain ⟨n0, hn0⟩ := choose_n hlam0 (by norm_num : (0 : ℝ) < 1 / 2) (a := 2) (by norm_num) L0
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, n0,
    fun n hn m hm1 hm2 C hC r hCr hr0 hrO => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, -⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL0' : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg L0 : (0 : ℝ) ≤ L0)]
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0'
  set a := pt fun b => (cO r b : ℝ) / √(L : ℝ)
  have ha : ∀ b, crd b a * √(L : ℝ) = cO r b := fun b => by
    rw [crd_pt]; field_simp
  have hsm : √lam * √(L : ℝ) ≤ √(m : ℝ) :=
    sqrt_le_of hlam0.le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hL0'.le
  have haε : ∀ b, ε * √lam ≤ crd b a := fun b => by
    rw [crd_pt, le_div_iff₀ hsL]
    calc ε * √lam * √(L : ℝ) = ε * (√lam * √(L : ℝ)) := by ring
      _ ≤ ε * √(m : ℝ) := mul_le_mul_of_nonneg_left hsm hε.le
      _ ≤ _ := hrO b
  obtain ⟨hρL, -⟩ := hL0 L hLL0 a haε
  have hlow := lower_C (p := p) hmn hC hCr hr0 a ha (δ := 0) (δ' := δc) (by
    rw [zero_mul]; positivity)
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  calc min ρ 1 * (mu p C).toReal ≤ ρ * (mu p C).toReal :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
    _ ≤ (mu p (LowW L a δc)).toReal * (mu p C).toReal := mul_le_mul_of_nonneg_right hρL hC0
    _ = (mu p C).toReal * (mu p (LowW L a δc)).toReal := by ring
    _ ≤ (mu p (En n 0 ∩ C)).toReal := hlow
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.inter_subset_inter_left _ (En_sub_Jn n 0)))

/-! ### `Z(0) = 0`, and small values of the law of the running minimum -/

omit hind hp in
lemma Zlimit_zero_crd :
    ∀ᵐ ω ∂P', ∀ b, crd b (Zlimit B p 1 ω ⟨0, by norm_num, by norm_num⟩) = 0 := by
  have h0 : ∀ᵐ ω ∂P', ∀ i, B i 0 ω = 0 := ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [h0] with ω hω0 b
  have hv : Zlimit B p 1 ω ⟨0, by norm_num, by norm_num⟩ = 0 := by
    simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Sheffield.bmLimitPath]
    split_ifs with hc
    · simp [hω0, Lmap]
    · simp [Lmap]
  rw [hv]; cases b <;> rfl

omit hind hp in
lemma Kc_neg {c : ℝ} (hc : c < 0) (b : Burger) : (nuZ P' B p (Kc b c)).toReal = 0 := by
  rw [nuZ_apply B hB (isClosed_Kc b c).measurableSet]
  have : P' (Zlimit B p 1 ⁻¹' Kc b c) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (Zlimit_zero_crd B hB p))
    simp only [Set.mem_ofPred_eq, not_forall]
    refine ⟨b, ?_⟩
    have := hω ⟨0, by norm_num, by norm_num⟩ le_rfl
    intro h0; rw [h0] at this; linarith
  rw [this, ENNReal.toReal_zero]

lemma G_small (MC : Imported.MinCDFCont) {β : ℝ} (hβ : 0 < β) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ b, (nuZ P' B p (Kc b c0)).toReal < β := by
  have hG : ∀ b : Burger, ∃ c0 : ℝ, 0 < c0 ∧ ∀ c, |c| < c0 → (nuZ P' B p (Kc b c)).toReal < β := by
    intro b
    have hc := cont_G B hB hind p hp MC b
    obtain ⟨d, hd, hdd⟩ := Metric.continuous_iff.1 hc 0 β hβ
    -- `G(0) = 0` by continuity from the left
    have hG0 : (nuZ P' B p (Kc b 0)).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (nuZ P' B p (Kc b 0)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      obtain ⟨d', hd', hdd'⟩ := Metric.continuous_iff.1 hc 0 _ hpos
      have := hdd' (-(d' / 2)) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      rw [Kc_neg B hB p (by linarith) b, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at this
      exact lt_irrefl _ this
    refine ⟨d, hd, fun c hcd => ?_⟩
    have := hdd c (by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, hG0, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  obtain ⟨cH, hcH, hH⟩ := hG .H
  obtain ⟨cC, hcC, hC⟩ := hG .C
  refine ⟨min cH cC / 2, by positivity, fun b => ?_⟩
  have h1 : |min cH cC / 2| < min cH cC := by
    rw [abs_of_pos (by positivity)]; linarith [lt_min hcH hcC]
  cases b
  · exact hC _ (h1.trans_le (min_le_right _ _))
  · exact hH _ (h1.trans_le (min_le_left _ _))

/-- **Bottom bound** (`eqn-bottom-bound`): a past with few orders of some type makes `J > n`
unlikely. -/
theorem bottom_bound (MC : Imported.MinCDFCont) {β : ℝ} (hβ : 0 < β) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν < 1 / 2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
      ∀ m : ℕ, lam * n ≤ m → (m : ℝ) ≤ (1 - lam) * n →
      ∀ (C : Set Seq), DepOn (Finset.Icc (-(m : ℤ)) (-1)) C → ∀ r : Reduced,
        (∀ X ∈ C, window X (-(m : ℤ)) (-1) = r) → (cF r : ℝ) ≤ (m : ℝ) ^ ν →
        (∃ b, (cO r b : ℝ) < ζ * √(m : ℝ)) →
        (mu p (Jn n ∩ C)).toReal ≤ β * (mu p C).toReal := by
  obtain ⟨c0, hc0, hG⟩ := G_small B hB hind p hp MC (β := β / 2) (by positivity)
  have hT : ∀ b : Burger, ∀ᶠ L : ℕ in atTop,
      (mu p {X | (cB (wL X L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal < β := fun b => by
    have := T3 (p := p) B hB hind b (c0 / 2) (κ := c0 / 2) (by positivity) (η := β / 2)
      (by positivity)
    filter_upwards [this] with L hL
    have := hG b
    rw [show c0 / 2 + c0 / 2 = c0 by ring] at hL
    linarith
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 ((hT .H).and (hT .C))
  refine ⟨c0 / 4 * √lam, by positivity, ?_⟩
  obtain ⟨n0, hn0⟩ := choose_n hlam0 hν (a := c0 / 4 * √lam) (by positivity) L0
  refine ⟨n0, fun n hn m hm1 hm2 C hC r hCr hrF ⟨b, hb⟩ => ?_⟩
  obtain ⟨hmn, hL1, hL2⟩ := range_facts hlam0 hm1 hm2
  obtain ⟨hnL, hnν⟩ := hn0 n hn
  set L := n - m
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsn : √lam * √(n : ℝ) ≤ √(L : ℝ) := sqrt_le_of hlam0.le hL1 hn0'
  have hsmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hbound : (cO r b : ℝ) + cF r ≤ c0 / 2 * √(L : ℝ) := by
    have h1 : (m : ℝ) ^ ν ≤ (n : ℝ) ^ ν := Real.rpow_le_rpow hm0' (by exact_mod_cast hmn) hν0
    have h2 : c0 / 4 * √lam * √(n : ℝ) ≤ c0 / 4 * √(L : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsn (by positivity)
    have h3 : c0 / 4 * √lam * √(m : ℝ) ≤ c0 / 4 * √lam * √(n : ℝ) :=
      mul_le_mul_of_nonneg_left hsmn (by positivity)
    linarith
  have hup := upper_C (p := p) hmn hC hCr
    (fun w => w ∈ {w' : Reduced | (cB w' b : ℝ) ≤ c0 / 2 * √(L : ℝ)}) (fun w hw => by
      simp only [Set.mem_ofPred_eq]
      have := hw b
      have : (cB w b : ℝ) ≤ cO r b + cF r := by exact_mod_cast this
      linarith)
  have hT' : (mu p {X | (cB (wL X L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal ≤ β := by
    obtain ⟨h1, h2⟩ := hL0 L hLL0
    cases b
    · exact h2.le
    · exact h1.le
  have hC0 : 0 ≤ (mu p C).toReal := ENNReal.toReal_nonneg
  calc (mu p (Jn n ∩ C)).toReal
      ≤ (mu p C).toReal * (mu p {X | (cB (wL X L) b : ℝ) ≤ c0 / 2 * √(L : ℝ)}).toReal := hup
    _ ≤ (mu p C).toReal * β := mul_le_mul_of_nonneg_left hT' hC0
    _ = β * (mu p C).toReal := by ring

end imports

end PS
end GMS
