import GMSConeTimes.XAsympBlocks
import GMSConeTimes.FewF

/-!
# Lemmas `prop-X-asymp` and `prop-X-asymp'` (lower bounds), and their consequences

**Lemma `prop-X-asymp`** (lower bounds used later):
`P(X(−n,−1) has no burgers) ≥ n^{−μ+o(1)}` and `P(X(1,n) has no orders) ≥ n^{−μ+o(1)}`.
**Lemma `prop-X-asymp'`** (lower bound used later):
`P(X(1,i) has a burger for each i ∈ [1,n]) ≥ n^{−μ'+o(1)}`.

The paper's regularity conditions on `R_n(C)`, `R_n^*(C)`, `R'_n(C)` (bounds on the numbers of
symbols of each type) are not needed by the later uses (`prop-infinite-F`, `prop-few-F`), so the
statements here are the lower bounds for the events without them.

## Proof

The paper cuts `[1, n]` into blocks of lengths `≈ δ^{k−1} n − δ^k n`, `k ≤ log n / log δ^{−1}`,
uses independence of the blocks, and bounds the probability of each block event below by
`b δ^μ` using Theorem `prop-burger-limit` and Lemma `prop-bm-cone-asymp`.

Here the same argument is organized as a recursion on `N`. With `M = ⌊δN⌋` and `L = N − M`, the
event `Q(N)` (no burgers in `X(1,N)` and at least `⌊θ√N⌋` orders of each type, for `R_n`)
contains the intersection of the block event on the first `L` letters and the event `Q(M)` on
the last `M` letters (`stepA_incl`, using `compA`). These are independent, so
`P(Q(N)) ≥ b δ^μ P(Q(⌊δN⌋))` for large `N` (`blockA`). For small `N`, `Q(N)` contains an
explicit word (`h…h c…c`) of probability at least `((1−p)/4)^N`. Iterating
(`rec_lower`) gives `P(Q(N)) ≥ c N^{−λ}` with `δ^λ = b δ^μ`, i.e. `λ = μ + log b / log δ`,
which is `≤ μ + ε` for `δ` small since `b` does not depend on `δ`.

**Finding** (minor). In the paper's proof, the last block `k = 𝕜_n` can consist of a single
letter (e.g. when `1 < δ^{𝕜_n − 1} n < 2`), and condition 2 of `E_{n,𝕜_n}` then requires a
single letter to contain both a hamburger order and a cheeseburger order. So
`⋂_k E_{n,k} = ∅` for infinitely many `n`, and the claim "`P(⋂_{k > k_*} E_{n,k})` is at least a
positive constant" fails. The recursion above avoids this: the small final segment is handled
by an explicit word, whose order counts are compared with the integer parts `⌊θ√M⌋`. The same
issue occurs in the proof of Lemma `prop-X-asymp'`.

## Hypotheses

Shimura's results enter as the explicit premises `Imported.Shimura43` and `Imported.Shimura2`.
Brownian motion is given as four independent standard Brownian motions `B` on some probability
space (Mathlib does not yet construct Brownian motion); the conclusions do not mention `B`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace XA

open Sheffield.Proved.IS

/-! ### Exponents -/

lemma coneMu_nonneg {p : ℝ} : 0 ≤ coneMu p := by
  unfold coneMu coneAngle
  have := Real.arctan_lt_pi_div_two (√(1 - 2 * p) / p)
  exact div_nonneg Real.pi_pos.le (by linarith [Real.pi_pos])

lemma coneMu'_nonneg {p : ℝ} : 0 ≤ coneMu' p := by
  unfold coneMu' coneAngle
  have := Real.neg_pi_div_two_lt_arctan (√(1 - 2 * p) / p)
  exact div_nonneg Real.pi_pos.le (by linarith [Real.pi_pos])

/-- With `λ = μ + log b / log δ`: `δ^λ = b δ^μ`, `μ ≤ λ`, and `λ ≤ μ + ε` if `δ ≤ b^{1/ε}`. -/
lemma exponent {μ b δ ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hδb : δ ≤ b ^ (1 / ε)) :
    δ ^ (μ + Real.log b / Real.log δ) = b * δ ^ μ ∧ μ ≤ μ + Real.log b / Real.log δ ∧
      μ + Real.log b / Real.log δ ≤ μ + ε := by
  have hlδ : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.le hb1
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_add hδ, mul_comm]
    congr 1
    rw [Real.rpow_def_of_pos hδ, mul_div_cancel₀ _ hlδ.ne, Real.exp_log hb]
  · have : 0 ≤ Real.log b / Real.log δ := div_nonneg_of_nonpos hlb hlδ.le
    linarith
  · have h1 : Real.log δ ≤ Real.log b / ε := by
      have := Real.log_le_log hδ hδb
      rwa [Real.log_rpow hb, one_div_mul_eq_div] at this
    have : Real.log b / Real.log δ ≤ ε := by
      rw [div_le_iff_of_neg hlδ]
      rw [le_div_iff₀ hε] at h1
      linarith
    linarith

/-! ### The recursion -/

/-- Iterating `u(N) ≥ δ^λ u(⌊δN⌋)` from a base `u ≥ q` gives `u(N) ≥ q N^{−λ}`. -/
theorem rec_lower (u : ℕ → ℝ) {δ q lam : ℝ} (N₁ : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlam : 0 ≤ lam) (hq : 0 < q)
    (hbase : ∀ N, 1 ≤ N → N < N₁ → q ≤ u N)
    (hstep : ∀ N, N₁ ≤ N → δ ^ lam * u ⌊δ * N⌋₊ ≤ u N)
    (hM : ∀ N, N₁ ≤ N → 1 ≤ ⌊δ * N⌋₊) :
    ∀ N : ℕ, 1 ≤ N → q * (N : ℝ) ^ (-lam) ≤ u N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    by_cases hN1 : N < N₁
    · have h1 : (N : ℝ) ^ (-lam) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
      have := hbase N hN hN1
      nlinarith
    · push Not at hN1
      set M := ⌊δ * N⌋₊
      have hM1 := hM N hN1
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
      have hMle : (M : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
      have hMN : M < N := by
        have : (M : ℝ) < N := by nlinarith
        exact_mod_cast this
      have hih := ih M hMN hM1
      have hst := hstep N hN1
      -- `δ^λ M^{−λ} ≥ N^{−λ}`
      have hkey : (N : ℝ) ^ (-lam) ≤ δ ^ lam * (M : ℝ) ^ (-lam) := by
        rw [Real.rpow_neg hN0.le, Real.rpow_neg hM0.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hM0 _), ← div_eq_inv_mul,
          div_le_iff₀ (Real.rpow_pos_of_pos hN0 _), ← Real.mul_rpow hδ0.le hN0.le]
        exact Real.rpow_le_rpow hM0.le hMle hlam
      have hδl : 0 ≤ δ ^ lam := Real.rpow_nonneg hδ0.le _
      calc q * (N : ℝ) ^ (-lam) ≤ q * (δ ^ lam * (M : ℝ) ^ (-lam)) :=
            mul_le_mul_of_nonneg_left hkey hq.le
        _ = δ ^ lam * (q * (M : ℝ) ^ (-lam)) := by ring
        _ ≤ δ ^ lam * u M := mul_le_mul_of_nonneg_left hih hδl
        _ ≤ u N := hst

/-- Arithmetic of `M = ⌊δN⌋`, `L = N − M` for `δ ≤ 1/2`, `δN ≥ 2`. -/
lemma floor_facts {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ δ * N) :
    1 ≤ ⌊δ * N⌋₊ ∧ ⌊δ * N⌋₊ ≤ N ∧ δ * ((N - ⌊δ * N⌋₊ : ℕ) : ℝ) / 2 ≤ ⌊δ * N⌋₊ ∧
      (N : ℝ) ≤ 2 * ((N - ⌊δ * N⌋₊ : ℕ) : ℝ) ∧ (N : ℝ) / 2 ≤ ((N - ⌊δ * N⌋₊ : ℕ) : ℝ) := by
  set M := ⌊δ * N⌋₊
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hMle : (M : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have hMge : δ * N - 1 < M := by have := Nat.lt_floor_add_one (δ * N); linarith
  have hMN : M ≤ N := by
    have : (M : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hL : ((N - M : ℕ) : ℝ) = N - M := by rw [Nat.cast_sub hMN]
  refine ⟨Nat.le_floor (by norm_num; linarith), hMN, ?_, ?_, ?_⟩
  · rw [hL]; nlinarith
  · rw [hL]; nlinarith
  · rw [hL]; nlinarith

/-- Assembly: a block estimate `P(block) ≥ b δ^μ`, the recursion step, and a base bound give
`P(Q(n)) ≥ c n^{−μ−ε}`. -/
theorem assemble {p : unitInterval} {μ : ℝ} (hμ : 0 ≤ μ) (Q : ℕ → Set Seq)
    (Blk : ℝ → ℕ → Set Seq)
    (hblock : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ L in atTop, b * δ ^ μ ≤ (mu p (Blk δ L)).toReal)
    (hstep : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ N : ℕ, 2 ≤ δ * N →
      (mu p (Blk δ (N - ⌊δ * N⌋₊))).toReal * (mu p (Q ⌊δ * N⌋₊)).toReal ≤ (mu p (Q N)).toReal)
    (hbase : ∀ N₁ : ℕ, ∃ q : ℝ, 0 < q ∧ ∀ N, 1 ≤ N → N < N₁ → q ≤ (mu p (Q N)).toReal) :
    ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-μ - ε) ≤ (mu p (Q n)).toReal := by
  intro ε hε
  obtain ⟨b, hb, hb1, δ₀, hδ₀, hbl⟩ := hblock
  set δ := min (δ₀ / 2) (min (1 / 2) (b ^ (1 / ε)))
  have hbe : 0 < b ^ (1 / ε) := Real.rpow_pos_of_pos hb _
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) hbe)
  have hδlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b ^ (1 / ε) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hpow, hlam0, hlamε⟩ := exponent (μ := μ) hb hb1 hδ0 hδ1 hε hδb
  set lam := μ + Real.log b / Real.log δ
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hbl δ hδ0 hδlt)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ + 2 * L₀)
  obtain ⟨q, hq, hbase'⟩ := hbase N₂
  have hNbig : ∀ N : ℕ, N₂ ≤ N → 2 ≤ δ * N ∧ L₀ ≤ N - ⌊δ * N⌋₊ := by
    intro N hN
    have hN' : (N₂ : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : 2 ≤ δ * N := by
      have : 2 / δ < N := by linarith [(by positivity : (0 : ℝ) ≤ 2 * L₀)]
      rw [div_lt_iff₀ hδ0] at this; linarith
    refine ⟨h2, ?_⟩
    obtain ⟨-, -, -, -, h5⟩ := floor_facts hδ0 hδ2 h2
    have : (L₀ : ℝ) ≤ ((N - ⌊δ * N⌋₊ : ℕ) : ℝ) := by
      have : 2 * (L₀ : ℝ) < N := by linarith [(by positivity : (0 : ℝ) ≤ 2 / δ)]
      linarith
    exact_mod_cast this
  have hrec := rec_lower (fun N => (mu p (Q N)).toReal) N₂ hδ0 hδ1 (hμ.trans hlam0) hq hbase'
    (fun N hN => by
      obtain ⟨h2, hL⟩ := hNbig N hN
      have h1 := hL₀ _ hL
      have h3 := hstep δ hδ0 hδ2 N h2
      rw [hpow]
      calc b * δ ^ μ * (mu p (Q ⌊δ * N⌋₊)).toReal
          ≤ (mu p (Blk δ (N - ⌊δ * N⌋₊))).toReal * (mu p (Q ⌊δ * N⌋₊)).toReal :=
            mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
        _ ≤ _ := h3)
    (fun N hN => (floor_facts hδ0 hδ2 (hNbig N hN).1).1)
  refine ⟨q, hq, fun n hn => (le_trans ?_ (hrec n hn))⟩
  refine mul_le_mul_of_nonneg_left ?_ hq.le
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-! ### Independence and stationarity of blocks -/

lemma depOn_translate {a b c : ℤ} {A : Set Seq} (h : DepOn (Finset.Icc a b) A) :
    DepOn (Finset.Icc (a + c) (b + c)) {X | (fun n => X (n + c)) ∈ A} := by
  intro X X' hX
  apply h
  intro i hi
  simp only [Finset.mem_Icc] at hi
  exact hX (i + c) (by simp only [Finset.mem_Icc]; omega)

/-- `P(A ∩ τ_c⁻¹ B) = P(A) P(B)` for blocks `[1, c]` and `[1, m]` shifted by `c`. -/
lemma measure_block_inter (p : unitInterval) {c m : ℕ} {A B : Set Seq}
    (hA : DepOn (Finset.Icc 1 (c : ℤ)) A) (hB : DepOn (Finset.Icc 1 (m : ℤ)) B) :
    (mu p (A ∩ {X | (fun n => X (n + c)) ∈ B})).toReal = (mu p A).toReal * (mu p B).toReal := by
  have hB' := depOn_translate (c := (c : ℤ)) hB
  have hdisj : Disjoint (Finset.Icc 1 (c : ℤ)) (Finset.Icc (1 + c) (m + c)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp only [Finset.mem_Icc] at hx hx'; omega
  rw [indep_inter p hdisj hA hB', ENNReal.toReal_mul]
  congr 2
  exact (RW.mp_translate p c).measure_preimage hB.measurableSet.nullMeasurableSet

lemma window_translate (X : Seq) (c a b : ℤ) :
    window (fun n => X (n + c)) a b = window X (a + c) (b + c) := by
  simp only [window, segment_shift]

/-! ### Explicit words -/

lemma foldl_fill_nil (os : List Demand) : ∀ o : List Demand,
    os.foldl Reduced.fill ⟨o, []⟩ = ⟨o ++ os, []⟩ := by
  induction os with
  | nil => intro o; simp
  | cons d os ih =>
    intro o
    simp only [List.foldl_cons]
    have : Reduced.fill ⟨o, []⟩ d = ⟨o ++ [d], []⟩ := by simp [Reduced.fill, extractLast]
    rw [this, ih]; simp

lemma reduce_orders (os : List Demand) : reduce (os.map Demand.toSym) = ⟨os, []⟩ := by
  rw [reduce, Sheffield.Proved.Frac.foldl_toSym]
  simpa [Reduced.empty] using foldl_fill_nil os []

lemma reduce_burgersW (bs : List Burger) : reduce (bs.map Sym.burger) = ⟨[], bs⟩ := by
  rw [reduce, Sheffield.Proved.Frac.foldl_burgers]; simp [Reduced.empty]

/-- Half `H`, half `C`. -/
def halfB (N : ℕ) : List Burger := List.replicate (N / 2) .H ++ List.replicate (N - N / 2) .C

lemma halfB_length (N : ℕ) : (halfB N).length = N := by simp [halfB]; omega

lemma halfB_count (N : ℕ) (b : Burger) : N / 2 ≤ (halfB N).count b := by
  rcases burger_cases b with rfl | rfl <;> simp [halfB, List.count_replicate] <;> omega

lemma halfO_count (N : ℕ) (b : Burger) :
    N / 2 ≤ ((halfB N).map Demand.ord).count (.ord b) := by
  rw [List.count_map_of_injective _ _ (fun x y h => Demand.ord.inj h)]
  exact halfB_count N b

lemma floor_le_half {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (N : ℕ) : ⌊θ * √N⌋₊ ≤ N / 2 := by
  set k := ⌊θ * √(N : ℝ)⌋₊
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · rw [h0]; exact Nat.zero_le _
  · have hk' : (k : ℝ) ≤ θ * √N := Nat.floor_le (by positivity)
    have hs : (k : ℝ) ≤ √N / 4 := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hsq : (k : ℝ) ^ 2 * 16 ≤ N := by
      have := pow_le_pow_left₀ (by positivity) hs 2
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (2 * k : ℝ) ≤ N := by nlinarith
    have : 2 * k ≤ N := by exact_mod_cast this
    omega

lemma segment_one (X : Seq) (N : ℕ) : segment X 1 N = Sheffield.Proved.segN X 1 N := by
  rw [Sheffield.Proved.segment_eq_segN, show ((N : ℤ) - 1 + 1).toNat = N by omega]

lemma segment_take (X : Seq) {j N : ℕ} (hj : j ≤ N) :
    segment X 1 j = (segment X 1 N).take j := by
  have h1 := segment_range' X 1 j
  have h2 := segment_range' X 1 N
  rw [show (1 : ℤ) + j - 1 = j by ring] at h1
  rw [show (1 : ℤ) + N - 1 = N by ring] at h2
  rw [h1, h2, ← List.map_take, List.take_range, min_eq_left hj]

/-- `P(X(1..N) = w) ≥ ((1−p)/4)^N` for a word of burgers and `h`/`c` orders. -/
lemma measure_word_ge (p : unitInterval) (w : List Sym) (hw : Sym.flex ∉ w) :
    ((1 - (p : ℝ)) / 4) ^ w.length ≤ (mu p {X | segment X 1 w.length = w}).toReal := by
  have hset : {X : Seq | segment X 1 w.length = w} = {X | Sheffield.Proved.segN X 1 w.length = w} := by
    ext X; simp only [Set.mem_setOf_eq, segment_one]
  rw [hset]
  have hmu := Sheffield.Proved.mu_segN p w.length w rfl
  have h0 : 0 ≤ (1 - (p : ℝ)) / 4 := by linarith [p.2.2]
  have key : ∀ w : List Sym, Sym.flex ∉ w →
      ENNReal.ofReal ((1 - (p : ℝ)) / 4) ^ w.length ≤ (w.map fun s => symLaw p {s}).prod := by
    intro w hw
    induction w with
    | nil => simp
    | cons s w ih =>
      simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
      rw [mul_comm]
      refine mul_le_mul' ?_ (ih fun h => hw (List.mem_cons_of_mem _ h))
      rw [Sheffield.Proved.SE.symLaw_singleton]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases s with b | b | _
      · simp only [symWeight]; linarith [p.2.1]
      · simp [symWeight]
      · exact absurd (List.mem_cons_self) hw
  have h : ENNReal.ofReal ((1 - (p : ℝ)) / 4) ^ w.length ≤ mu p {X | Sheffield.Proved.segN X 1 w.length = w} :=
    hmu ▸ key w hw
  calc ((1 - (p : ℝ)) / 4) ^ w.length
      = (ENNReal.ofReal ((1 - (p : ℝ)) / 4) ^ w.length).toReal := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) h

/-! ### Block estimates -/

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma two_kappa {C : ℝ} (hC : 1 ≤ C) : 2 * (3 * (1 / (6 * C))) = 1 / C := by
  have : C ≠ 0 := by linarith
  field_simp; ring

lemma theta_facts {C : ℝ} (hC : 1 ≤ C) : 0 < 1 / (6 * C) ∧ 1 / (6 * C) ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma int_pt (k L : ℕ) (hk : k ≤ L) : |((k : ℤ))| ≤ L := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk

lemma int_pt_neg (k L : ℕ) (hk : k ≤ L) : |((k : ℤ) - L)| ≤ L := by
  rw [abs_le]; constructor <;> omega

/-- **Block estimate for `R_n^*`.** -/
theorem blockB (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu p ≤ (mu p {X | fB θ δ L (window X 1 L)}).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 B hB hind p hp0 hp 1 (Or.inl rfl)
  simp only [ite_true] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, b, hb, min_le_left _ _, min (1 / 2) (256 * δa / θ ^ 2),
    lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NP rhoP) tOne η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tOne hη hκ B hB p _
      (Eventually.of_forall fun ω hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    refine ⟨NP_le (by positivity) fun t => ?_, ?_, ?_⟩
    · have := hE (rhoP t) (le_max_right _ _)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · have := hG.2.1; change 1 / C ≤ (Zlimit B p 1 ω tOne).1 at this; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit B p 1 ω tOne).2 at this; linarith
  have hev := block_of_limit p hp B hB hind (continuous_NP rhoP) tOne hη hκ
    (fun L => {X | fB θ δ L (window X 1 L)})
    (fun L => (depOn_window (fB θ δ L)).measurableSet) (fun _ => 1) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hN, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    push Not at hbad
    rw [win_fwd] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    intro b'
    constructor
    · have hO := cO_le_of_walk hX b' 1 L (η * √L) (by positivity) (fun k hk => by
        rw [show (1 : ℤ) + k - 1 = k by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero,
          dB_Zn hL hX (int_pt k L hk) b']
        have := NP_lt_crd hN ⟨((k : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt k L hk)⟩ b'
        rw [rhoP_of_nonneg _ (by positivity)] at this
        nlinarith)
      rw [win_fwd] at hO
      calc (cO (window X 1 L) b' : ℝ) + cF (window X 1 L) ≤ η * √L + η * √L :=
            add_le_add hO hbad.le
        _ = 2 * (θ * √δ / 8 * √L) := by ring
        _ ≤ θ * √(δ * L / 2) := two_eta_le hθ hδ hL0.le
    · have hBg := cB_ge hX b' 1 L
      rw [win_fwd, show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero,
        sub_zero, dB_Zn hL hX (int_pt L L le_rfl) b'] at hBg
      have hpt : (⟨(((L : ℕ) : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt L L le_rfl)⟩ :
          Set.Icc (-1 : ℝ) 1) = tOne := pt_one hL (int_pt L L le_rfl)
      rw [hpt] at hBg
      have := hκb b'
      calc θ * √(2 * L) ≤ 3 * θ * √L := sqrt_two_le hθ hL0.le 3 (by norm_num) (by norm_num)
        _ = √L * κ := by ring
        _ ≤ √L * crd b' (ZnPath L X 1 tOne) := mul_le_mul_of_nonneg_left this.le hsL
        _ ≤ _ := hBg

/-- **Block estimate for `R_n`** (block read backward: negative times of `Z`). -/
theorem blockA (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu p ≤ (mu p {X | fA θ δ L (window X (1 - L) 0)}).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 (Bs B) (hB_s hB) (hind_s hind) p hp0 hp 1 (Or.inl rfl)
  simp only [ite_true] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, b, hb, min_le_left _ _, min (1 / 2) (256 * δa / θ ^ 2),
    lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NP rhoN) tNeg η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tNeg hη hκ B hB p _
      ((Zlimit_neg B hB p).mono fun ω hneg hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    have hrep : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
        Zlimit B p 1 ω t = Zlimit (Bs B) p 1 ω ⟨-(t : ℝ), neg_mem⟩ := by
      intro t ht
      rw [← hneg _ (by simp only; linarith)]
      congr 1; apply Subtype.ext; simp only [neg_neg]
    have hone : Zlimit B p 1 ω tNeg = Zlimit (Bs B) p 1 ω tOne := by
      rw [hrep tNeg (by simp [tNeg])]; congr 1
    refine ⟨NP_le (by positivity) fun t => ?_, ?_, ?_⟩
    · have hle : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := min_le_right _ _
      rw [hrep _ hle]
      have := hE ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ (by simp only; linarith)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · have := hG.2.1; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).1 at this; rw [hone]; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).2 at this; rw [hone]; linarith
  have hev := block_of_limit p hp B hB hind (continuous_NP rhoN) tNeg hη hκ
    (fun L => {X | fA θ δ L (window X (1 - L) 0)})
    (fun L => (depOn_window (fA θ δ L)).measurableSet) (fun L => 1 - L) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hN, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    push Not at hbad
    rw [win_back] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hηθ : η ≤ θ := eta_le_theta hθ hδ (by linarith)
    intro b'
    constructor
    · have hBu := cB_le_of_walk hX b' (1 - L) L (η * √L) (by positivity) (fun k hk => by
        rw [show (1 - L : ℤ) + L - 1 = 0 by ring, show (1 - L : ℤ) + k - 1 = k - L by ring,
          dB_zero, zero_sub]
        push_cast
        rw [show ((dB X b' ((k : ℤ) - L) : ℤ) : ℝ) = (dB X b' ((k : ℤ) - L) : ℝ) from rfl,
          dB_Zn hL hX (int_pt_neg k L hk) b']
        have := NP_lt_crd hN ⟨(((k : ℤ) - L : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt_neg k L hk)⟩ b'
        rw [rhoN_of_nonpos _ (by
          simp only; push_cast
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [(by exact_mod_cast hk : (k : ℝ) ≤ L)])
            hL0.le)] at this
        nlinarith)
      rw [win_back] at hBu
      calc (cB (window X (1 - L) 0) b' : ℝ) ≤ η * √L := hBu
        _ ≤ 2 * (η * √L) := by nlinarith [mul_nonneg hη.le hsL]
        _ ≤ θ * √(δ * L / 2) := two_eta_le hθ hδ hL0.le
    · have hOg := cO_add_cF_ge hX b' (1 - L) L
      rw [win_back, show (1 - L : ℤ) - 1 = -L by ring, show (1 - L : ℤ) + L - 1 = 0 by ring,
        dB_zero, sub_zero] at hOg
      have hLL : |(-(L : ℤ))| ≤ L := by simp
      rw [dB_Zn hL hX hLL b', pt_neg hL hLL] at hOg
      have := hκb b'
      calc θ * √(2 * L) ≤ 2 * θ * √L := sqrt_two_le hθ hL0.le 2 (by norm_num) (by norm_num)
        _ ≤ √L * κ - η * √L := by nlinarith
        _ ≤ √L * crd b' (ZnPath L X 1 tNeg) - cF (window X (1 - L) 0) := by
          have := mul_le_mul_of_nonneg_left this.le hsL
          linarith
        _ ≤ _ := by linarith

/-- **Block estimate for `R'_n`.** -/
theorem blockC (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu' p ≤ (mu p (SC θ δ L)).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 B hB hind p hp0 hp (-1) (Or.inr rfl)
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [hne, ite_false] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu' p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, b, hb, min_le_left _ _, min (1 / 2) (256 * δa / θ ^ 2),
    lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi continuous_NM tOne η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tOne hη hκ B hB p _
      (Eventually.of_forall fun ω hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    refine ⟨NM_le (by positivity) fun t => ?_, ?_, ?_⟩
    · have := hE (rhoP t) (le_max_right _ _)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · have := hG.2.1; change 1 / C ≤ (Zlimit B p 1 ω tOne).1 at this; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit B p 1 ω tOne).2 at this; linarith
  have hev := block_of_limit p hp B hB hind continuous_NM tOne hη hκ
    (fun L => SC θ δ L) (fun L => (depOn_SC θ δ L).measurableSet) (fun _ => 1) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · obtain ⟨L₁, hL₁⟩ := exists_nat_gt (16 / (θ ^ 2 * δ))
    filter_upwards [eventually_ge_atTop (max 1 L₁)] with L hLm
    have hL : 1 ≤ L := (le_max_left _ _).trans hLm
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hN, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    push Not at hbad
    rw [win_fwd] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    -- `2η√L + 1 ≤ θ√(δL/2)` for large `L`
    have hbig : 2 * (θ * √δ / 8 * √L) + 1 ≤ θ * √(δ * L / 2) := by
      have hLge : 16 / (θ ^ 2 * δ) < L := by
        have : (L₁ : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLm
        linarith
      set A := 2 * (θ * √δ / 8 * √L)
      have hA2 : A ^ 2 = θ ^ 2 * δ * L / 16 := by
        rw [show A = θ / 4 * (√δ * √L) by ring, mul_pow, mul_pow, Real.sq_sqrt hδ.le,
          Real.sq_sqrt hL0.le]; ring
      have hA1 : 1 ≤ A := by
        refine le_of_sq_le' zero_le_one (by positivity) ?_
        rw [hA2, one_pow]
        rw [div_lt_iff₀ (by positivity)] at hLge
        nlinarith
      have h2A : 2 * A ≤ θ * √(δ * L / 2) := by
        refine le_of_sq_le' (by positivity) (by positivity) ?_
        rw [sq_mul_sqrt _ _ (by positivity), mul_pow, hA2]
        nlinarith [mul_pos (mul_pos (pow_pos hθ 2) hδ) hL0]
      linarith
    constructor
    · intro j hj1 hjL
      by_cases h0 : (window X 1 j).burgers = []
      · right
        obtain ⟨b', hb'⟩ := NM_lt_crd hN ⟨((j : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt j L hjL)⟩
        rw [rhoP_of_nonneg _ (by positivity)] at hb'
        refine ⟨b', ?_⟩
        have hO := cO_le_of_noBurger hX b' 1 j (by rwa [win_fwd])
        rw [win_fwd, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + j - 1 = j by ring, dB_zero,
          zero_sub] at hO
        push_cast at hO
        rw [dB_Zn hL hX (int_pt j L hjL) b'] at hO
        have hF : cF (window X 1 j) ≤ cF (window X 1 L) := by
          have := cF_le_uv (segment X 1 j) (segment X (j + 1) L)
          rw [← Sheffield.Proved.segment_append X 1 j L (by omega) (by exact_mod_cast hjL)] at this
          exact this
        have hF' : (cF (window X 1 j) : ℝ) ≤ cF (window X 1 L) := by exact_mod_cast hF
        calc (cO (window X 1 j) b' : ℝ) + cF (window X 1 j) + 1
            ≤ η * √L + η * √L + 1 := by
              have : -(√L * crd b' (ZnPath L X 1 ⟨((j : ℤ) : ℝ) / L,
                  mem_Icc_div hL (int_pt j L hjL)⟩)) ≤ η * √L := by nlinarith
              linarith
          _ = 2 * (θ * √δ / 8 * √L) + 1 := by ring
          _ ≤ _ := hbig
      · exact Or.inl h0
    · intro b'
      have hBg := cB_ge hX b' 1 L
      rw [win_fwd, show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero,
        sub_zero, dB_Zn hL hX (int_pt L L le_rfl) b'] at hBg
      have hpt : (⟨(((L : ℕ) : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt L L le_rfl)⟩ :
          Set.Icc (-1 : ℝ) 1) = tOne := pt_one hL (int_pt L L le_rfl)
      rw [hpt] at hBg
      have := hκb b'
      calc θ * √(2 * L) ≤ 3 * θ * √L := sqrt_two_le hθ hL0.le 3 (by norm_num) (by norm_num)
        _ = √L * κ := by ring
        _ ≤ √L * crd b' (ZnPath L X 1 tOne) := mul_le_mul_of_nonneg_left this.le hsL
        _ ≤ _ := hBg

end blocks

/-! ### The recursion events -/

/-- `Q_A(N)`: `X(1,N)` has no burgers and at least `⌊θ√N⌋` orders of each type. -/
def gA (θ : ℝ) (N : ℕ) (r : Reduced) : Prop := r.burgers = [] ∧ ∀ b, ⌊θ * √(N : ℝ)⌋₊ ≤ cO r b
/-- `Q_B(N)`: `X(1,N)` has no orders and at least `⌊θ√N⌋` burgers of each type. -/
def gB (θ : ℝ) (N : ℕ) (r : Reduced) : Prop := r.orders = [] ∧ ∀ b, ⌊θ * √(N : ℝ)⌋₊ ≤ cB r b
/-- `Q_C(N)`: every `X(1,j)`, `j ≤ N`, has a burger, and `X(1,N)` has at least `⌊θ√N⌋` burgers
of each type. -/
def QC (θ : ℝ) (N : ℕ) : Set Seq :=
  {X | (∀ j : ℕ, 1 ≤ j → j ≤ N → (window X 1 j).burgers ≠ []) ∧
    ∀ b, ⌊θ * √(N : ℝ)⌋₊ ≤ cB (window X 1 N) b}

lemma depOn_QC (θ : ℝ) (N : ℕ) : DepOn (Finset.Icc 1 (N : ℤ)) (QC θ N) := by
  intro X X' h
  have hw : ∀ j : ℕ, j ≤ N → window X 1 j = window X' 1 j := fun j hj =>
    window_eq_of_agree fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
  simp only [QC, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => ?_) ?_
  · rw [hw j hj]
  · rw [hw N le_rfl]

lemma sqrt_mono_mul {θ x y : ℝ} (hθ : 0 ≤ θ) (h : x ≤ y) : θ * √x ≤ θ * √y :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hθ

lemma floor_le_of {θ x : ℝ} {k : ℕ} (hθ : 0 ≤ θ) (h : θ * √x ≤ k) : ⌊θ * √x⌋₊ ≤ k := by
  have := Nat.floor_le (mul_nonneg hθ (Real.sqrt_nonneg x))
  exact_mod_cast this.trans h

lemma seg_split (X : Seq) {L N : ℕ} (h : L ≤ N) :
    segment X 1 N = segment X 1 L ++ segment X ((L : ℤ) + 1) N :=
  Sheffield.Proved.segment_append X 1 L N (by omega) (by exact_mod_cast h)

lemma win_shift (X : Seq) {L M N : ℕ} (h : N = L + M) :
    window (fun n => X (n + L)) 1 M = window X ((L : ℤ) + 1) N := by
  rw [window_translate]; congr 1 <;> push_cast [h] <;> ring

theorem stepA_incl {θ δ : ℝ} (hθ : 0 ≤ θ) {N M L : ℕ} (hNL : N = L + M)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (X : Seq) (h1 : fA θ δ L (window X 1 L))
    (h2 : gA θ M (window (fun n => X (n + L)) 1 M)) : gA θ N (window X 1 N) := by
  rw [win_shift X hNL] at h2
  obtain ⟨hvb, hvo⟩ := h2
  have hseg := seg_split X (show L ≤ N by omega)
  unfold window at *
  rw [hseg]
  refine ⟨compA _ _ hvb ?_ ?_, fun b => ?_⟩
  · exact (Nat.le_floor ((h1 .H).1.trans (sqrt_mono_mul hθ hM))).trans (hvo .H)
  · exact (Nat.le_floor ((h1 .C).1.trans (sqrt_mono_mul hθ hM))).trans (hvo .C)
  · refine le_trans ?_ (cO_le_uv _ _ b)
    exact floor_le_of hθ ((sqrt_mono_mul hθ hN).trans (h1 b).2)

theorem stepB_incl {θ δ : ℝ} (hθ : 0 ≤ θ) {N M L : ℕ} (hNL : N = M + L)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (X : Seq) (h1 : gB θ M (window X 1 M))
    (h2 : fB θ δ L (window (fun n => X (n + M)) 1 L)) : gB θ N (window X 1 N) := by
  rw [win_shift X (show N = M + L from hNL)] at h2
  obtain ⟨huo, hub⟩ := h1
  have hseg := seg_split X (show M ≤ N by omega)
  unfold window at *
  rw [hseg]
  have hle : ∀ b, cO (reduce (segment X ((M : ℤ) + 1) N)) b + cF (reduce (segment X ((M : ℤ) + 1) N))
      ≤ cB (reduce (segment X 1 M)) b := by
    intro b
    refine (Nat.le_floor ?_).trans (hub b)
    push_cast
    exact (h2 b).1.trans (sqrt_mono_mul hθ hM)
  refine ⟨compB _ _ huo (hle .H) (hle .C), fun b => ?_⟩
  refine le_trans ?_ (cB_le_uv _ _ b)
  exact floor_le_of hθ ((sqrt_mono_mul hθ hN).trans (h2 b).2)

theorem stepC_incl {θ δ : ℝ} (hθ : 0 ≤ θ) {N M L : ℕ} (hNL : N = M + L)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (X : Seq) (h1 : X ∈ QC θ M)
    (h2 : (fun n => X (n + M)) ∈ SC θ δ L) : X ∈ QC θ N := by
  obtain ⟨hu1, hu2⟩ := h1
  obtain ⟨hv1, hv2⟩ := h2
  refine ⟨fun j hj1 hjN => ?_, fun b => ?_⟩
  · by_cases hjM : j ≤ M
    · exact hu1 j hj1 hjM
    · push Not at hjM
      have hv := hv1 (j - M) (by omega) (by omega)
      rw [win_shift X (show j = M + (j - M) by omega)] at hv
      have hseg := seg_split X (show M ≤ j by omega)
      have hw : window X 1 j = reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) j) := by
        unfold window; rw [hseg]
      rw [hw]
      refine compC _ _ ?_
      rcases hv with hv | ⟨b, hb⟩
      · exact Or.inl hv
      · refine Or.inr ⟨b, ?_⟩
        have : cO (reduce (segment X ((M : ℤ) + 1) j)) b +
            cF (reduce (segment X ((M : ℤ) + 1) j)) + 1 ≤ cB (window X 1 M) b := by
          refine (Nat.le_floor ?_).trans (hu2 b)
          push_cast
          exact hb.trans (sqrt_mono_mul hθ hM)
        unfold window at this
        omega
  · rw [win_shift X hNL] at hv2
    have hseg := seg_split X (show M ≤ N by omega)
    have hw : window X 1 N = reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) N) := by
      unfold window; rw [hseg]
    rw [hw]
    refine le_trans ?_ (cB_le_uv _ _ b)
    exact floor_le_of hθ ((sqrt_mono_mul hθ hN).trans (hv2 b))

/-! ### Base words -/

lemma flex_not_mem_ordW (N : ℕ) : Sym.flex ∉ ((halfB N).map Demand.ord).map Demand.toSym := by
  simp [Demand.toSym]

lemma flex_not_mem_burW (N : ℕ) : Sym.flex ∉ (halfB N).map Sym.burger := by simp

lemma q_facts (p : unitInterval) (hp : (p : ℝ) < 1 / 2) :
    0 < (1 - (p : ℝ)) / 4 ∧ (1 - (p : ℝ)) / 4 ≤ 1 := ⟨by linarith, by linarith [p.2.1]⟩

lemma base_bound (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (Q : ℕ → Set Seq)
    (w : ℕ → List Sym) (hw : ∀ N, Sym.flex ∉ w N) (hlen : ∀ N, (w N).length = N)
    (hincl : ∀ N : ℕ, 1 ≤ N → {X | segment X 1 N = w N} ⊆ Q N) (N₁ : ℕ) :
    ∃ q : ℝ, 0 < q ∧ ∀ N, 1 ≤ N → N < N₁ → q ≤ (mu p (Q N)).toReal := by
  obtain ⟨hq0, hq1⟩ := q_facts p hp
  refine ⟨((1 - (p : ℝ)) / 4) ^ N₁, by positivity, fun N hN hNN => ?_⟩
  have h := measure_word_ge p (w N) (hw N)
  rw [hlen N] at h
  calc ((1 - (p : ℝ)) / 4) ^ N₁ ≤ ((1 - (p : ℝ)) / 4) ^ N := pow_le_pow_of_le_one hq0.le hq1 hNN.le
    _ ≤ _ := h
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hincl N hN))

/-! ### Main theorems -/

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-X-asymp`, eq. `eqn-X-burger-asymp`** (lower bound, without the regularity
conditions of `R_n(C)`): `P(X(−n,−1) has no burgers) ≥ n^{−μ+o(1)}`. Conditional on
[Shi, (4.3), Thm 2] (`Imported.Shimura43`, `Imported.Shimura2`). -/
theorem X_asymp_noBurger (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu p - ε) ≤
        (mu p {X | (window X (-(n : ℤ)) (-1)).burgers = []}).toReal := by
  obtain ⟨θ, hθ, hθ4, hblk⟩ := blockA Shi Shi2 B hB hind p hp0 hp
  have key := assemble (p := p) coneMu_nonneg (fun N => {X | gA θ N (window X 1 N)})
    (fun δ L => {X | fA θ δ L (window X (1 - L) 0)}) hblk ?_ ?_
  · intro ε hε
    obtain ⟨c, hc, h⟩ := key ε hε
    refine ⟨c, hc, fun n hn => ?_⟩
    rw [measure_window_back p (fun r => r.burgers = []) n]
    exact (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun X hX => hX.1))
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    have hshift : mu p {X | fA θ δ L (window X (1 - L) 0)} = mu p {X | fA θ δ L (window X 1 L)} := by
      have := measure_window_shift (p := p) (fA θ δ L) (1 - L) 0 L
      rw [← this]; congr 2 <;> ring_nf
    rw [hshift, ← measure_block_inter p (depOn_window (a := 1) (b := (L : ℤ)) (fA θ δ L))
      (depOn_window (a := 1) (b := (M : ℤ)) (gA θ M))]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
      stepA_incl hθ.le (show N = L + M by omega) hM hN2 X hX.1 hX.2)
  · intro N₁
    refine base_bound p hp _ (fun N => ((halfB N).map Demand.ord).map Demand.toSym)
      flex_not_mem_ordW (fun N => by simp [halfB_length]) (fun N hN X hX => ?_) N₁
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [window, hX, reduce_orders]
    exact ⟨rfl, fun b => (floor_le_half hθ.le hθ4 N).trans (halfO_count N b)⟩

/-- **Lemma `prop-X-asymp`, eq. `eqn-X-order-asymp`** (lower bound, without the regularity
conditions of `R_n^*(C)`): `P(X(1,n) has no orders) ≥ n^{−μ+o(1)}`. -/
theorem X_asymp_noOrder (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p {X | (window X 1 n).orders = []}).toReal := by
  obtain ⟨θ, hθ, hθ4, hblk⟩ := blockB Shi Shi2 B hB hind p hp0 hp
  have key := assemble (p := p) coneMu_nonneg (fun N => {X | gB θ N (window X 1 N)})
    (fun δ L => {X | fB θ δ L (window X 1 L)}) hblk ?_ ?_
  · intro ε hε
    obtain ⟨c, hc, h⟩ := key ε hε
    exact ⟨c, hc, fun n hn => (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun X hX => hX.1))⟩
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    rw [mul_comm, ← measure_block_inter p (depOn_window (a := 1) (b := (M : ℤ)) (gB θ M))
      (depOn_window (a := 1) (b := (L : ℤ)) (fB θ δ L))]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
      stepB_incl hθ.le (show N = M + L by omega) hM hN2 X hX.1 hX.2)
  · intro N₁
    refine base_bound p hp _ (fun N => (halfB N).map Sym.burger)
      flex_not_mem_burW (fun N => by simp [halfB_length]) (fun N hN X hX => ?_) N₁
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [window, hX, reduce_burgersW]
    exact ⟨rfl, fun b => (floor_le_half hθ.le hθ4 N).trans (halfB_count N b)⟩

/-- **Lemma `prop-X-asymp'`, eq. `eqn-X-burger-asymp'`** (lower bound, without the regularity
conditions of `R'_n(C)`): `P(X(1,i) has a burger for each i ∈ [1,n]) ≥ n^{−μ'+o(1)}`. -/
theorem X_asymp' (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤
        (mu p {X | ∀ i ∈ Finset.Icc 1 n, (window X 1 i).burgers ≠ []}).toReal := by
  obtain ⟨θ, hθ, hθ4, hblk⟩ := blockC Shi Shi2 B hB hind p hp0 hp
  have key := assemble (p := p) coneMu'_nonneg (QC θ) (fun δ L => SC θ δ L) hblk ?_ ?_
  · intro ε hε
    obtain ⟨c, hc, h⟩ := key ε hε
    refine ⟨c, hc, fun n hn => (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun X hX => ?_))⟩
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    exact hX.1 i h1 h2
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    rw [mul_comm, ← measure_block_inter p (depOn_QC θ M) (depOn_SC θ δ L)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
      stepC_incl hθ.le (show N = M + L by omega) hM hN2 X hX.1 hX.2)
  · intro N₁
    refine base_bound p hp _ (fun N => (halfB N).map Sym.burger)
      flex_not_mem_burW (fun N => by simp [halfB_length]) (fun N hN X hX => ?_) N₁
    simp only [Set.mem_ofPred_eq] at hX
    refine ⟨fun j hj1 hjN => ?_, fun b => ?_⟩
    · rw [window, segment_take X hjN, hX, ← List.map_take, reduce_burgersW]
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      refine ⟨by omega, ?_⟩
      intro h; have := halfB_length N; rw [h] at this; simp at this; omega
    · rw [window, hX, reduce_burgersW]
      exact (floor_le_half hθ.le hθ4 N).trans (halfB_count N b)

/-! ### Consequences: `prop-infinite-F` and `prop-few-F` without the `prop-X-asymp` premise -/

/-- **Proposition `prop-infinite-F`, first assertion**, conditional only on Shimura's results. -/
theorem infinite_noBurger_of_shimura (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ i > n, (window X 1 i).burgers = [] :=
  infinite_noBurger p hp0 (X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp)

/-- **Proposition `prop-infinite-F`, second assertion**, conditional only on Shimura's results. -/
theorem infinite_noOrder_of_shimura (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ X ∂(mu p), ∀ n : ℕ, ∃ j > n, (window X (-(j : ℤ)) (-1)).orders = [] :=
  infinite_noOrder p hp0 (X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp)

/-- **Proposition `prop-infinite-F`, third assertion**, conditional only on Shimura's results. -/
theorem infinite_flex_of_shimura (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ X ∂(mu p), ∀ m : ℕ, ∃ i : ℕ, m ≤ (window X 1 i).orders.count .flex :=
  infinite_flex p hp0 (X_asymp_noBurger Shi Shi2 B hB hind p hp0 hp)

/-- **Lemma `prop-few-F`** (unconditional form), conditional only on Shimura's results. -/
theorem few_F_of_shimura (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (ν : ℝ) (hν : coneMu' p < ν) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) :=
  few_F p ν hν (X_asymp' Shi Shi2 B hB hind p hp0 hp) coneMu'_nonneg k

end main

end XA
end GMS
