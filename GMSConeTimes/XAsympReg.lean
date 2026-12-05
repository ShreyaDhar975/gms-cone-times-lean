import GMSConeTimes.XAsymp

/-!
# Lemma `prop-X-asymp` with the full regularity conditions

`XAsymp.lean` proves the lower bounds of Lemma `prop-X-asymp` without the upper bounds in
`R_n(C)` and `R_n^*(C)`. This file adds them.

* `RA C n`: the event `R_n(C)`. `X(−n,−1)` has no burgers, at least `C⁻¹ n^{1/2}` orders of
  each type, and at most `C n^{1/2}` orders in total (`F`'s included).
* `X_asymp_R`: there is `C₀` such that for every `C ≥ C₀`, `P(R_n(C)) ≥ n^{−μ+o(1)}`.

The route is the paper's, organized as in `XAsymp.lean`. The block event also bounds the total
number of orders by `K L^{1/2}`. The test function's functional `NPU` adds the sup norm of the path
on the block's time range, so the endpoint `Z(−1)` of the block is bounded. The recursion event
`gAU` carries the bound `2K N^{1/2}`. This is preserved because `K L^{1/2} + 2K M^{1/2} ≤
2K N^{1/2}` when `M ≤ N/4`.

FAITHFULNESS: the paper states the bound for every `C > 4`. Here it is for every `C ≥ C₀`, for a
`C₀` depending on `p`. The paper's own proof gives `R_n(4C+4)` for the `C` of Lemma
`prop-bm-cone-asymp`, and that lemma only holds for large `C` (`GZ_empty`). The lower bound is
asymptotic (`∀ᶠ n`), which is the meaning of `n^{−μ+o(1)}`. For small `n` the event can be empty:
`R_1(C) = ∅`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace XA

/-! ### Counting orders -/

lemma length_demands (l : List Demand) :
    l.length = l.count (.ord .H) + l.count (.ord .C) + l.count .flex := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with b | _
    · cases b <;> simp [ih] <;> omega
    · simp [ih]; omega

lemma orders_length_eq (r : Reduced) : r.orders.length = cO r .H + cO r .C + cF r :=
  length_demands r.orders

lemma fill_orders_length (s : Reduced) (o : Demand) :
    (s.fill o).orders.length ≤ s.orders.length + 1 := by
  unfold Reduced.fill
  split <;> simp

lemma foldl_fill_length (os : List Demand) : ∀ s : Reduced,
    (os.foldl Reduced.fill s).orders.length ≤ s.orders.length + os.length := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.length_cons]
    have := ih (s.fill o)
    have := fill_orders_length s o
    omega

lemma orders_length_uv (u v : List Sym) :
    (reduce (u ++ v)).orders.length ≤ (reduce u).orders.length + (reduce v).orders.length := by
  rw [reduce_uv]
  exact foldl_fill_length _ _

section walk

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

/-- Orders of type `b` are at most the burgers of type `b` plus the total decrease. -/
theorem cO_le_cB_add (b : Burger) (a : ℤ) (m : ℕ) :
    (cO (window X a (a + m - 1)) b : ℝ) ≤
      (cB (window X a (a + m - 1)) b : ℝ) + ((dB X b (a - 1) - dB X b (a + m - 1) : ℤ) : ℝ) := by
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  have h1 := cO_window_le_Y X a (a + m - 1) b
  have h3 := cB_window_Y X a (a + m - 1) b
  have : (cO (window X a (a + m - 1)) b : ℤ) ≤
      (cB (window X a (a + m - 1)) b : ℤ) + (dB X b (a - 1) - dB X b (a + m - 1)) := by
    have : ((cO (window X a (a + m - 1)) b : ℕ) : ℤ) ≤
        ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) := by exact_mod_cast h1
    rw [h3]
    linarith
  exact_mod_cast this

end walk

/-! ### The test functional with an upper bound -/

/-- `max(NP_ρ(γ), ‖γ ∘ ρ‖ − K)`. -/
def NPU (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) (K : ℝ) (γ : PathT) : ℝ :=
  max (NP ρ γ) (‖γ.comp ρ‖ - K)

lemma continuous_NPU (ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)) (K : ℝ) :
    Continuous (NPU ρ K) :=
  (continuous_NP ρ).max
    ((continuous_norm.comp (ContinuousMap.continuous_precomp ρ)).sub continuous_const)

lemma NPU_lt {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {K η : ℝ} {γ : PathT}
    (h : NPU ρ K γ < η) : NP ρ γ < η ∧ ∀ t b, |crd b (γ (ρ t))| < K + η := by
  refine ⟨lt_of_le_of_lt (le_max_left _ _) h, fun t b => ?_⟩
  have h2 : ‖γ.comp ρ‖ < K + η := by
    have := lt_of_le_of_lt (le_max_right _ _) h; linarith
  have h3 := (ContinuousMap.norm_coe_le_norm (γ.comp ρ) t).trans_lt h2
  simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at h3
  cases b
  · exact h3.2
  · exact h3.1

lemma NPU_le {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {K c : ℝ} {γ : PathT}
    (hK : 0 ≤ K) (h1 : NP ρ γ ≤ c) (h2 : ∀ t, |(γ (ρ t)).1| ≤ K ∧ |(γ (ρ t)).2| ≤ K) (hc : 0 ≤ c) :
    NPU ρ K γ ≤ c := by
  refine max_le h1 ?_
  have : ‖γ.comp ρ‖ ≤ K := by
    refine (ContinuousMap.norm_le _ hK).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (h2 t).1 (h2 t).2
  linarith

lemma abs_le_of_sq_add {x y C : ℝ} (hC : 0 ≤ C) (h : x ^ 2 + y ^ 2 ≤ C ^ 2) :
    |x| ≤ C ∧ |y| ≤ C := by
  constructor
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg y, sq_nonneg (x + C)],
      by nlinarith [sq_nonneg y, sq_nonneg (x - C)]⟩
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg x, sq_nonneg (y + C)],
      by nlinarith [sq_nonneg x, sq_nonneg (y - C)]⟩

/-! ### Block estimate -/

/-- Block event for `R_n(C)`: `fA` and at most `K L^{1/2}` orders in total. -/
def fAU (θ δ K : ℝ) (L : ℕ) (r : Reduced) : Prop :=
  fA θ δ L r ∧ (r.orders.length : ℝ) ≤ K * √(L : ℝ)

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Block estimate for `R_n(C)`**, with the upper bound on the number of orders. -/
theorem blockAU (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 1 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu p ≤ (mu p {X | fAU θ δ K L (window X (1 - L) 0)}).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 (Bs B) (hB_s hB) (hind_s hind) p hp0 hp 1 (Or.inl rfl)
  simp only [ite_true] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, 2 * C + 5, by linarith, b, hb, min_le_left _ _,
    min (1 / 2) (256 * δa / θ ^ 2), lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NPU rhoN C) tNeg η κ (Zlimit B p 1 ω) ∂P' := by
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
    refine ⟨NPU_le hC0 (NP_le (by positivity) fun t => ?_) (fun t => ?_) (by positivity), ?_, ?_⟩
    · have hle : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := min_le_right _ _
      rw [hrep _ hle]
      have := hE ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ (by simp only; linarith)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · have hle : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := min_le_right _ _
      rw [hrep _ hle]
      exact abs_le_of_sq_add hC0
        (hG.1 ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ (by simp only; linarith))
    · have := hG.2.1; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).1 at this; rw [hone]; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit (Bs B) p 1 ω tOne).2 at this; rw [hone]; linarith
  have hev := block_of_limit p hp B hB hind (continuous_NPU rhoN C) tNeg hη hκ
    (fun L => {X | fAU θ δ (2 * C + 5) L (window X (1 - L) 0)})
    (fun L => (depOn_window (fAU θ δ (2 * C + 5) L)).measurableSet) (fun L => 1 - L) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    obtain ⟨hN, hsup⟩ := NPU_lt hNU
    push Not at hbad
    rw [win_back] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hηθ : η ≤ θ := eta_le_theta hθ hδ (by linarith)
    have hBu : ∀ b', (cB (window X (1 - L) 0) b' : ℝ) ≤ η * √L := by
      intro b'
      have hBu := cB_le_of_walk hX b' (1 - L) L (η * √L) (by positivity) (fun k hk => by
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
      rwa [win_back] at hBu
    refine ⟨fun b' => ⟨?_, ?_⟩, ?_⟩
    · calc (cB (window X (1 - L) 0) b' : ℝ) ≤ η * √L := hBu b'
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
    · have hO : ∀ b', (cO (window X (1 - L) 0) b' : ℝ) ≤ η * √L + (C + η) * √L := by
        intro b'
        have h1 := cO_le_cB_add hX b' (1 - L) L
        rw [win_back, show (1 - L : ℤ) - 1 = -L by ring, show (1 - L : ℤ) + L - 1 = 0 by ring,
          dB_zero, sub_zero] at h1
        have hLL : |(-(L : ℤ))| ≤ L := by simp
        rw [dB_Zn hL hX hLL b', pt_neg hL hLL] at h1
        have hs := hsup tNeg b'
        rw [rhoN_of_nonpos tNeg (by simp [tNeg])] at hs
        have hs' : crd b' (ZnPath L X 1 tNeg) ≤ C + η := (le_abs_self _).trans hs.le
        have := mul_le_mul_of_nonneg_left hs' hsL
        linarith [hBu b']
      rw [orders_length_eq]
      push_cast
      have hη1 : η * √L ≤ √L := by nlinarith
      nlinarith [hO .H, hO .C, hbad]

end blocks

/-! ### The recursion -/

/-- `Q(N)` for `R_n(C)`: `gA` and at most `K N^{1/2}` orders in total. -/
def gAU (θ K : ℝ) (N : ℕ) (r : Reduced) : Prop :=
  gA θ N r ∧ (r.orders.length : ℝ) ≤ K * √(N : ℝ)

lemma two_sqrt_le {M N : ℕ} (h : 4 * (M : ℝ) ≤ N) : 2 * √(M : ℝ) ≤ √(N : ℝ) := by
  refine le_of_sq_le' (by positivity) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

theorem stepAU_incl {θ δ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) {N M L : ℕ} (hNL : N = L + M)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (hM4 : 4 * (M : ℝ) ≤ N) (X : Seq)
    (h1 : fAU θ δ K L (window X 1 L))
    (h2 : gAU θ (2 * K) M (window (fun n => X (n + L)) 1 M)) :
    gAU θ (2 * K) N (window X 1 N) := by
  refine ⟨stepA_incl hθ hNL hM hN X h1.1 h2.1, ?_⟩
  have h2' := h2.2
  rw [win_shift X hNL] at h2'
  have h1' := h1.2
  have hseg := seg_split X (show L ≤ N by omega)
  have hlen := orders_length_uv (segment X 1 L) (segment X ((L : ℤ) + 1) N)
  unfold window at h1' h2' ⊢
  rw [hseg]
  have hLN : √(L : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ N by omega))
  have hMN := two_sqrt_le hM4
  have hlen' : ((reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) N)).orders.length : ℝ) ≤
      (reduce (segment X 1 L)).orders.length +
        (reduce (segment X ((L : ℤ) + 1) N)).orders.length := by
    exact_mod_cast hlen
  nlinarith [mul_le_mul_of_nonneg_left hLN hK, mul_le_mul_of_nonneg_left hMN hK]

/-! ### Base words -/

/-- `j` cancelling pairs `H h`. -/
def pairsH (j : ℕ) : List Sym := (List.replicate j [Sym.burger .H, Sym.order .H]).flatten

lemma pairsH_length (j : ℕ) : (pairsH j).length = 2 * j := by
  induction j with
  | zero => simp [pairsH]
  | succ j ih =>
    simp only [pairsH, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    simp only [List.length_cons, List.length_nil] at ⊢
    omega

lemma flex_not_mem_pairsH (j : ℕ) : Sym.flex ∉ pairsH j := by
  simp [pairsH, List.mem_flatten, List.mem_replicate]

lemma foldl_pairsH (os : List Demand) (j : ℕ) :
    (pairsH j).foldl Reduced.step ⟨os, []⟩ = ⟨os, []⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pairsH, List.replicate_succ, List.flatten_cons, List.foldl_append] at ih ⊢
    rw [show [Sym.burger .H, Sym.order .H].foldl Reduced.step (⟨os, []⟩ : Reduced) = ⟨os, []⟩ by
      rfl]
    exact ih

/-- The base word for `R_n(C)`: `m + e` `h`'s, `m` `c`'s, then cancelling pairs, where
`m = ⌊θ√N⌋` and `e = (N − 2m) mod 2`. -/
def baseOrdA (θ : ℝ) (N : ℕ) : List Demand :=
  List.replicate (⌊θ * √(N : ℝ)⌋₊ + (N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2) (.ord .H) ++
    List.replicate ⌊θ * √(N : ℝ)⌋₊ (.ord .C)

def baseA (θ : ℝ) (N : ℕ) : List Sym :=
  (baseOrdA θ N).map Demand.toSym ++ pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊) / 2)

lemma reduce_baseA (θ : ℝ) (N : ℕ) : reduce (baseA θ N) = ⟨baseOrdA θ N, []⟩ := by
  have : reduce (baseA θ N) = (pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊) / 2)).foldl Reduced.step
      (reduce ((baseOrdA θ N).map Demand.toSym)) := by
    simp [baseA, reduce, List.foldl_append]
  rw [this, reduce_orders, foldl_pairsH]

lemma baseA_length {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (N : ℕ) : (baseA θ N).length = N := by
  have h := floor_le_half hθ hθ4 N
  simp only [baseA, baseOrdA, List.length_append, List.length_map, List.length_replicate,
    pairsH_length]
  omega

lemma flex_not_mem_baseA (θ : ℝ) (N : ℕ) : Sym.flex ∉ baseA θ N := by
  simp only [baseA, List.mem_append, not_or]
  exact ⟨by simp [baseOrdA, Demand.toSym], flex_not_mem_pairsH _⟩

lemma baseA_gAU {θ K : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hK : 1 ≤ K) {N : ℕ} (hN : 1 ≤ N) :
    gAU θ (2 * K) N ⟨baseOrdA θ N, []⟩ := by
  have hm : (⌊θ * √(N : ℝ)⌋₊ : ℝ) ≤ θ * √(N : ℝ) := Nat.floor_le (by positivity)
  have hs : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  refine ⟨⟨rfl, fun b => ?_⟩, ?_⟩
  · cases b <;> simp [cO, baseOrdA, List.count_replicate]
  · simp only [baseOrdA, List.length_append, List.length_replicate]
    have he : (N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have he' : (((N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast he
    push_cast
    nlinarith

/-! ### The event `R_n(C)` and the main estimate -/

/-- The predicate of `R_n(C)` on the reduced word `X(−n,−1)`. -/
def RAp (C : ℝ) (n : ℕ) (r : Reduced) : Prop :=
  r.burgers = [] ∧ (∀ b, C⁻¹ * √(n : ℝ) ≤ cO r b) ∧ (r.orders.length : ℝ) ≤ C * √(n : ℝ)

/-- The event `R_n(C)` of Lemma `prop-X-asymp`. -/
def RA (C : ℝ) (n : ℕ) : Set Seq := {X | RAp C n (window X (-(n : ℤ)) (-1))}

lemma gAU_RAp {θ K C : ℝ} (hθ : 0 < θ) (_hK : 0 ≤ K) (hC1 : 2 / θ ≤ C) (hC2 : 2 * K ≤ C)
    {n : ℕ} (hn : 4 / θ ^ 2 ≤ n) {r : Reduced} (h : gAU θ (2 * K) n r) : RAp C n r := by
  obtain ⟨⟨hb, hO⟩, hl⟩ := h
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsn : 2 / θ ≤ √(n : ℝ) := by
    rw [show 2 / θ = √((2 / θ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact hn)
  have hθs : 2 ≤ θ * √(n : ℝ) := by
    rw [div_le_iff₀ hθ] at hsn; linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  refine ⟨hb, fun b => ?_, ?_⟩
  · have hfl : θ * √(n : ℝ) - 1 ≤ (⌊θ * √(n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (θ * √(n : ℝ)); linarith
    have hfl' : (⌊θ * √(n : ℝ)⌋₊ : ℝ) ≤ cO r b := by exact_mod_cast hO b
    have hCi : C⁻¹ ≤ θ / 2 := by
      rw [inv_le_comm₀ hCpos (by positivity), inv_div]; exact hC1
    calc C⁻¹ * √(n : ℝ) ≤ θ / 2 * √(n : ℝ) := mul_le_mul_of_nonneg_right hCi hs0
      _ ≤ θ * √(n : ℝ) - 1 := by linarith
      _ ≤ _ := hfl.trans hfl'
  · exact hl.trans (mul_le_mul_of_nonneg_right hC2 hs0)

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-X-asymp`, eq. `eqn-X-burger-asymp`**, with the full regularity conditions of
`R_n(C)`: there is `C₀` such that for every `C ≥ C₀` and `ε > 0`, `P(R_n(C)) ≥ c n^{−μ−ε}` for
all large `n`. Conditional on [Shi, (4.3), Thm 2]. -/
theorem X_asymp_R (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p (RA C n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, b, hb, hb1, δ₀, hδ₀, hblk⟩ := blockAU Shi Shi2 B hB hind p hp0 hp
  have hK0 : 0 ≤ K := by linarith
  let Blk : ℝ → ℕ → Set Seq := fun δ L =>
    {X | (fun r => δ ≤ 1 / 4 ∧ fAU θ δ K L r) (window X (1 - L) 0)}
  have key := assemble (p := p) (μ := coneMu p) coneMu_nonneg
    (fun N => {X | gAU θ (2 * K) N (window X 1 N)})
    Blk ?_ ?_ ?_
  · refine ⟨max (2 / θ) (2 * K), lt_max_of_lt_left (by positivity), fun C hC ε hε => ?_⟩
    obtain ⟨c, hc, h⟩ := key ε hε
    refine ⟨c, hc, ?_⟩
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈4 / θ ^ 2⌉₊] with n hn hn'
    refine (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
    rw [RA, measure_window_back p (RAp C n) n]
    exact measure_mono fun X hX => gAU_RAp hθ hK0 ((le_max_left _ _).trans hC)
      ((le_max_right _ _).trans hC) ((Nat.ceil_le.1 hn')) hX
  · refine ⟨b, hb, hb1, min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun δ hδ hlt => ?_⟩
    filter_upwards [hblk δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))] with L hL
    refine hL.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
    exact ⟨(lt_of_lt_of_le hlt (min_le_right _ _)).le, hX⟩
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    by_cases hδ4 : δ ≤ 1 / 4
    · have hM4 : 4 * (M : ℝ) ≤ N := by
        have := Nat.floor_le (show 0 ≤ δ * N by positivity)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hshift : mu p (Blk δ L) =
          mu p {X | (fun r => δ ≤ 1 / 4 ∧ fAU θ δ K L r) (window X 1 L)} := by
        have := measure_window_shift (p := p) (fun r => δ ≤ 1 / 4 ∧ fAU θ δ K L r) (1 - L) 0 L
        rw [← this]; congr 2; ring_nf
      rw [hshift, ← measure_block_inter p
        (depOn_window (a := 1) (b := (L : ℤ)) (fun r => δ ≤ 1 / 4 ∧ fAU θ δ K L r))
        (depOn_window (a := 1) (b := (M : ℤ)) (gAU θ (2 * K) M))]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        stepAU_incl hθ.le hK0 (show N = L + M by omega) hM hN2 hM4 X hX.1.2 hX.2)
    · have h0 : Blk δ L = ∅ := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hδ4
      rw [h0, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact ENNReal.toReal_nonneg
  · intro N₁
    refine base_bound p hp _ (baseA θ) (flex_not_mem_baseA θ) (baseA_length hθ.le hθ4)
      (fun N hN X hX => ?_) N₁
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [window, hX, reduce_baseA]
    exact baseA_gAU hθ.le hθ4 hK hN

end main

/-! ## `R_n^*(C)` -/

lemma burgers_length_eq (r : Reduced) : r.burgers.length = cB r .H + cB r .C := by
  unfold cB
  induction r.burgers with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih] <;> omega

lemma fill_burgers_length (s : Reduced) (o : Demand) :
    (s.fill o).burgers.length ≤ s.burgers.length := by
  unfold Reduced.fill
  split
  · rename_i h; have := extractLast_length _ _ h; simp only; omega
  · simp

lemma foldl_fill_burgers (os : List Demand) : ∀ s : Reduced,
    (os.foldl Reduced.fill s).burgers.length ≤ s.burgers.length := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons]
    exact (ih _).trans (fill_burgers_length s o)

lemma burgers_length_uv (u v : List Sym) :
    (reduce (u ++ v)).burgers.length ≤ (reduce u).burgers.length + (reduce v).burgers.length := by
  rw [reduce_uv]
  simp only [List.length_append]
  have := foldl_fill_burgers (reduce v).orders (reduce u)
  omega

section walk

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

/-- Burgers of type `b` are at most the orders of type `b` plus `F`'s plus the total increase. -/
theorem cB_le_cO_add (b : Burger) (a : ℤ) (m : ℕ) :
    (cB (window X a (a + m - 1)) b : ℝ) ≤ (cO (window X a (a + m - 1)) b : ℝ) +
      cF (window X a (a + m - 1)) + ((dB X b (a + m - 1) - dB X b (a - 1) : ℤ) : ℝ) := by
  have hfl := flex_not_mem_seg X hX a (a + m - 1)
  have h2 := cB_sub_cO b _ hfl
  rw [sum_seg] at h2
  have h1 := cO_Y_le_window X a (a + m - 1) b
  have h3 := cB_window_Y X a (a + m - 1) b
  have : (cB (window X a (a + m - 1)) b : ℤ) ≤ (cO (window X a (a + m - 1)) b : ℤ) +
      cF (window X a (a + m - 1)) + (dB X b (a + m - 1) - dB X b (a - 1)) := by
    have : ((cO (reduce (segment (Y X) a (a + m - 1))) b : ℕ) : ℤ) ≤
        ((cO (window X a (a + m - 1)) b + cF (window X a (a + m - 1)) : ℕ) : ℤ) := by
      exact_mod_cast h1
    push_cast at this
    rw [h3]
    linarith
  exact_mod_cast this

end walk

/-- Block event for `R_n^*(C)`: `fB` and at most `K L^{1/2}` burgers in total. -/
def fBU (θ δ K : ℝ) (L : ℕ) (r : Reduced) : Prop :=
  fB θ δ L r ∧ (r.burgers.length : ℝ) ≤ K * √(L : ℝ)

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Block estimate for `R_n^*(C)`**, with the upper bound on the number of burgers. -/
theorem blockBU (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 1 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu p ≤ (mu p {X | fBU θ δ K L (window X 1 L)}).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 B hB hind p hp0 hp 1 (Or.inl rfl)
  simp only [ite_true] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, 2 * C + 5, by linarith, b, hb, min_le_left _ _,
    min (1 / 2) (256 * δa / θ ^ 2), lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NPU rhoP C) tOne η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tOne hη hκ B hB p _
      (Eventually.of_forall fun ω hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    refine ⟨NPU_le hC0 (NP_le (by positivity) fun t => ?_) (fun t => ?_) (by positivity), ?_, ?_⟩
    · have := hE (rhoP t) (le_max_right _ _)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · exact abs_le_of_sq_add hC0 (hG.1 (rhoP t) (le_max_right _ _))
    · have := hG.2.1; change 1 / C ≤ (Zlimit B p 1 ω tOne).1 at this; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit B p 1 ω tOne).2 at this; linarith
  have hev := block_of_limit p hp B hB hind (continuous_NPU rhoP C) tOne hη hκ
    (fun L => {X | fBU θ δ (2 * C + 5) L (window X 1 L)})
    (fun L => (depOn_window (fBU θ δ (2 * C + 5) L)).measurableSet) (fun _ => 1) ?_
    (v := c * (θ ^ 2 / 256) ^ μ * δ ^ μ) (by positivity) hI
  · filter_upwards [hev] with L hL
    calc b * δ ^ μ ≤ c * (θ ^ 2 / 256) ^ μ / 2 * δ ^ μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (θ ^ 2 / 256) ^ μ * δ ^ μ / 2 := by ring
      _ ≤ _ := hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    obtain ⟨hN, hsup⟩ := NPU_lt hNU
    push Not at hbad
    rw [win_fwd] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hηθ : η ≤ θ := eta_le_theta hθ hδ (by linarith)
    have hOu : ∀ b', (cO (window X 1 L) b' : ℝ) ≤ η * √L := by
      intro b'
      have hO := cO_le_of_walk hX b' 1 L (η * √L) (by positivity) (fun k hk => by
        rw [show (1 : ℤ) + k - 1 = k by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero,
          dB_Zn hL hX (int_pt k L hk) b']
        have := NP_lt_crd hN ⟨((k : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt k L hk)⟩ b'
        rw [rhoP_of_nonneg _ (by positivity)] at this
        nlinarith)
      rwa [win_fwd] at hO
    refine ⟨fun b' => ⟨?_, ?_⟩, ?_⟩
    · calc (cO (window X 1 L) b' : ℝ) + cF (window X 1 L) ≤ η * √L + η * √L :=
            add_le_add (hOu b') hbad.le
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
    · have hBo : ∀ b', (cB (window X 1 L) b' : ℝ) ≤ 2 * η * √L + (C + η) * √L := by
        intro b'
        have h1 := cB_le_cO_add hX b' 1 L
        rw [win_fwd, show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero,
          sub_zero, dB_Zn hL hX (int_pt L L le_rfl) b'] at h1
        have hpt : (⟨(((L : ℕ) : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt L L le_rfl)⟩ :
            Set.Icc (-1 : ℝ) 1) = tOne := pt_one hL (int_pt L L le_rfl)
        rw [hpt] at h1
        have hs := hsup tOne b'
        rw [rhoP_of_nonneg tOne (by simp [tOne])] at hs
        have hs' : crd b' (ZnPath L X 1 tOne) ≤ C + η := (le_abs_self _).trans hs.le
        have := mul_le_mul_of_nonneg_left hs' hsL
        linarith [hOu b']
      rw [burgers_length_eq]
      push_cast
      have hη1 : η * √L ≤ √L := by nlinarith
      nlinarith [hBo .H, hBo .C]

end blocks

/-- `Q(N)` for `R_n^*(C)`: `gB` and at most `K N^{1/2}` burgers in total. -/
def gBU (θ K : ℝ) (N : ℕ) (r : Reduced) : Prop :=
  gB θ N r ∧ (r.burgers.length : ℝ) ≤ K * √(N : ℝ)

theorem stepBU_incl {θ δ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) {N M L : ℕ} (hNL : N = M + L)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (hM4 : 4 * (M : ℝ) ≤ N) (X : Seq)
    (h1 : gBU θ (2 * K) M (window X 1 M))
    (h2 : fBU θ δ K L (window (fun n => X (n + M)) 1 L)) :
    gBU θ (2 * K) N (window X 1 N) := by
  refine ⟨stepB_incl hθ hNL hM hN X h1.1 h2.1, ?_⟩
  have h2' := h2.2
  rw [win_shift X (show N = M + L from hNL)] at h2'
  have h1' := h1.2
  have hseg := seg_split X (show M ≤ N by omega)
  have hlen := burgers_length_uv (segment X 1 M) (segment X ((M : ℤ) + 1) N)
  unfold window at h1' h2' ⊢
  rw [hseg]
  have hLN : √(L : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ N by omega))
  have hMN := two_sqrt_le hM4
  have hlen' : ((reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) N)).burgers.length : ℝ) ≤
      (reduce (segment X 1 M)).burgers.length +
        (reduce (segment X ((M : ℤ) + 1) N)).burgers.length := by
    exact_mod_cast hlen
  nlinarith [mul_le_mul_of_nonneg_left hLN hK, mul_le_mul_of_nonneg_left hMN hK]

lemma extractLast_append_last {α : Type*} (P : α → Bool) (l : List α) (a : α) (ha : P a = true) :
    extractLast P (l ++ [a]) = some (a, l) := by
  induction l with
  | nil => simp [extractLast, ha]
  | cons x l ih => simp [extractLast, ih]

lemma foldl_pairsH' (r : Reduced) (j : ℕ) : (pairsH j).foldl Reduced.step r = r := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    simp only [pairsH, List.replicate_succ, List.flatten_cons, List.foldl_append] at ih ⊢
    have : [Sym.burger .H, Sym.order .H].foldl Reduced.step r = r := by
      simp only [List.foldl_cons, List.foldl_nil, Reduced.step, Reduced.fill]
      rw [extractLast_append_last _ _ _ (by rfl)]
    rw [this]; exact ih r

/-- The base word for `R_n^*(C)`: `m + e` `H`'s, `m` `C`'s, then cancelling pairs. -/
def baseBurB (θ : ℝ) (N : ℕ) : List Burger :=
  List.replicate (⌊θ * √(N : ℝ)⌋₊ + (N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2) .H ++
    List.replicate ⌊θ * √(N : ℝ)⌋₊ .C

def baseB (θ : ℝ) (N : ℕ) : List Sym :=
  (baseBurB θ N).map Sym.burger ++ pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊) / 2)

lemma reduce_baseB (θ : ℝ) (N : ℕ) : reduce (baseB θ N) = ⟨[], baseBurB θ N⟩ := by
  have : reduce (baseB θ N) = (pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊) / 2)).foldl Reduced.step
      (reduce ((baseBurB θ N).map Sym.burger)) := by
    simp [baseB, reduce, List.foldl_append]
  rw [this, reduce_burgersW, foldl_pairsH']

lemma baseB_length {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (N : ℕ) : (baseB θ N).length = N := by
  have h := floor_le_half hθ hθ4 N
  simp only [baseB, baseBurB, List.length_append, List.length_map, List.length_replicate,
    pairsH_length]
  omega

lemma flex_not_mem_baseB (θ : ℝ) (N : ℕ) : Sym.flex ∉ baseB θ N := by
  simp only [baseB, List.mem_append, not_or]
  exact ⟨by simp, flex_not_mem_pairsH _⟩

lemma baseB_gBU {θ K : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hK : 1 ≤ K) {N : ℕ} (hN : 1 ≤ N) :
    gBU θ (2 * K) N ⟨[], baseBurB θ N⟩ := by
  have hm : (⌊θ * √(N : ℝ)⌋₊ : ℝ) ≤ θ * √(N : ℝ) := Nat.floor_le (by positivity)
  have hs : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  refine ⟨⟨rfl, fun b => ?_⟩, ?_⟩
  · cases b <;> simp [cB, baseBurB, List.count_replicate]
  · simp only [baseBurB, List.length_append, List.length_replicate]
    have he : (N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have he' : (((N - 2 * ⌊θ * √(N : ℝ)⌋₊) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast he
    push_cast
    nlinarith

/-- The predicate of `R_n^*(C)` on the reduced word `X(1,n)`. -/
def RBp (C : ℝ) (n : ℕ) (r : Reduced) : Prop :=
  r.orders = [] ∧ (∀ b, C⁻¹ * √(n : ℝ) ≤ cB r b) ∧ (r.burgers.length : ℝ) ≤ C * √(n : ℝ)

/-- The event `R_n^*(C)` of Lemma `prop-X-asymp`. -/
def RB (C : ℝ) (n : ℕ) : Set Seq := {X | RBp C n (window X 1 n)}

/-- `⌊θ√n⌋ ≥ C⁻¹√n` for `C ≥ 2/θ` and `n ≥ 4/θ²`. -/
lemma floor_ge_inv {θ C : ℝ} (hθ : 0 < θ) (hC1 : 2 / θ ≤ C) {n : ℕ} (hn : 4 / θ ^ 2 ≤ n) :
    C⁻¹ * √(n : ℝ) ≤ (⌊θ * √(n : ℝ)⌋₊ : ℝ) := by
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsn : 2 / θ ≤ √(n : ℝ) := by
    rw [show 2 / θ = √((2 / θ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact hn)
  have hθs : 2 ≤ θ * √(n : ℝ) := by
    rw [div_le_iff₀ hθ] at hsn; linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  have hfl : θ * √(n : ℝ) - 1 ≤ (⌊θ * √(n : ℝ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (θ * √(n : ℝ)); linarith
  have hCi : C⁻¹ ≤ θ / 2 := by
    rw [inv_le_comm₀ hCpos (by positivity), inv_div]; exact hC1
  calc C⁻¹ * √(n : ℝ) ≤ θ / 2 * √(n : ℝ) := mul_le_mul_of_nonneg_right hCi hs0
    _ ≤ θ * √(n : ℝ) - 1 := by linarith
    _ ≤ _ := hfl

lemma gBU_RBp {θ K C : ℝ} (hθ : 0 < θ) (hC1 : 2 / θ ≤ C) (hC2 : 2 * K ≤ C)
    {n : ℕ} (hn : 4 / θ ^ 2 ≤ n) {r : Reduced} (h : gBU θ (2 * K) n r) : RBp C n r := by
  obtain ⟨⟨hb, hO⟩, hl⟩ := h
  refine ⟨hb, fun b => (floor_ge_inv hθ hC1 hn).trans (by exact_mod_cast hO b), ?_⟩
  exact hl.trans (mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _))

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-X-asymp`, eq. `eqn-X-order-asymp`**, with the full regularity conditions of
`R_n^*(C)`: there is `C₀` such that for every `C ≥ C₀` and `ε > 0`, `P(R_n^*(C)) ≥ c n^{−μ−ε}`
for all large `n`. -/
theorem X_asymp_RStar (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-coneMu p - ε) ≤ (mu p (RB C n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, b, hb, hb1, δ₀, hδ₀, hblk⟩ := blockBU Shi Shi2 B hB hind p hp0 hp
  have hK0 : 0 ≤ K := by linarith
  let Blk : ℝ → ℕ → Set Seq := fun δ L =>
    {X | (fun r => δ ≤ 1 / 4 ∧ fBU θ δ K L r) (window X 1 L)}
  have key := assemble (p := p) (μ := coneMu p) coneMu_nonneg
    (fun N => {X | gBU θ (2 * K) N (window X 1 N)}) Blk ?_ ?_ ?_
  · refine ⟨max (2 / θ) (2 * K), lt_max_of_lt_left (by positivity), fun C hC ε hε => ?_⟩
    obtain ⟨c, hc, h⟩ := key ε hε
    refine ⟨c, hc, ?_⟩
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈4 / θ ^ 2⌉₊] with n hn hn'
    refine (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
    exact measure_mono fun X hX => gBU_RBp hθ ((le_max_left _ _).trans hC)
      ((le_max_right _ _).trans hC) ((Nat.ceil_le.1 hn')) hX
  · refine ⟨b, hb, hb1, min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun δ hδ hlt => ?_⟩
    filter_upwards [hblk δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))] with L hL
    refine hL.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
    exact ⟨(lt_of_lt_of_le hlt (min_le_right _ _)).le, hX⟩
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    by_cases hδ4 : δ ≤ 1 / 4
    · have hM4 : 4 * (M : ℝ) ≤ N := by
        have := Nat.floor_le (show 0 ≤ δ * N by positivity)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      rw [mul_comm, ← measure_block_inter p (depOn_window (a := 1) (b := (M : ℤ)) (gBU θ (2 * K) M))
        (depOn_window (a := 1) (b := (L : ℤ)) (fun r => δ ≤ 1 / 4 ∧ fBU θ δ K L r))]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        stepBU_incl hθ.le hK0 (show N = M + L by omega) hM hN2 hM4 X hX.1 hX.2.2)
    · have h0 : Blk δ L = ∅ := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hδ4
      rw [h0, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact ENNReal.toReal_nonneg
  · intro N₁
    refine base_bound p hp _ (baseB θ) (flex_not_mem_baseB θ) (baseB_length hθ.le hθ4)
      (fun N hN X hX => ?_) N₁
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [window, hX, reduce_baseB]
    exact baseB_gBU hθ.le hθ4 hK hN

end main

/-! ## `R'_n(C)` -/

/-- `|r|`, the length of a reduced word. -/
def lenR (r : Reduced) : ℕ := r.orders.length + r.burgers.length

lemma lenR_uv (u v : List Sym) : lenR (reduce (u ++ v)) ≤ lenR (reduce u) + lenR (reduce v) := by
  unfold lenR
  have := orders_length_uv u v
  have := burgers_length_uv u v
  omega

/-- `max(NM(γ), ‖γ ∘ ρ₊‖ − K)`. -/
def NMU (K : ℝ) (γ : PathT) : ℝ := max (NM γ) (‖γ.comp rhoP‖ - K)

lemma continuous_NMU (K : ℝ) : Continuous (NMU K) :=
  continuous_NM.max
    ((continuous_norm.comp (ContinuousMap.continuous_precomp rhoP)).sub continuous_const)

lemma NMU_lt {K η : ℝ} {γ : PathT} (h : NMU K γ < η) :
    NM γ < η ∧ ∀ t b, |crd b (γ (rhoP t))| < K + η := by
  refine ⟨lt_of_le_of_lt (le_max_left _ _) h, fun t b => ?_⟩
  have h2 : ‖γ.comp rhoP‖ < K + η := by
    have := lt_of_le_of_lt (le_max_right _ _) h; linarith
  have h3 := (ContinuousMap.norm_coe_le_norm (γ.comp rhoP) t).trans_lt h2
  simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at h3
  cases b
  · exact h3.2
  · exact h3.1

lemma NMU_le {K c : ℝ} {γ : PathT} (hK : 0 ≤ K) (h1 : NM γ ≤ c)
    (h2 : ∀ t, |(γ (rhoP t)).1| ≤ K ∧ |(γ (rhoP t)).2| ≤ K) (hc : 0 ≤ c) : NMU K γ ≤ c := by
  refine max_le h1 ?_
  have : ‖γ.comp rhoP‖ ≤ K := by
    refine (ContinuousMap.norm_le _ hK).2 fun t => ?_
    simp only [ContinuousMap.comp_apply, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (h2 t).1 (h2 t).2
  linarith

/-- Block event for `R'_n(C)`: `SC` and `|X(1,L)| ≤ K L^{1/2}`. -/
def SCU (θ δ K : ℝ) (L : ℕ) : Set Seq :=
  {X | X ∈ SC θ δ L ∧ (lenR (window X 1 L) : ℝ) ≤ K * √(L : ℝ)}

lemma depOn_SCU (θ δ K : ℝ) (L : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (SCU θ δ K L) := by
  intro X X' h
  have h1 := depOn_SC θ δ L X X' h
  have h2 := depOn_window (a := 1) (b := (L : ℤ))
    (fun r => (lenR r : ℝ) ≤ K * √(L : ℝ)) X X' h
  simp only [Set.mem_ofPred_eq] at h2
  simp only [SCU, Set.mem_ofPred_eq]
  exact and_congr h1 h2

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Block estimate for `R'_n(C)`**, with the bound on `|X(1,L)|`. -/
theorem blockCU (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 2 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L in atTop,
        b * δ ^ coneMu' p ≤ (mu p (SCU θ δ K L)).toReal := by
  obtain ⟨C, hC, c, hc, δa, hδa, hcone⟩ :=
    cone_constants Shi Shi2 B hB hind p hp0 hp (-1) (Or.inr rfl)
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [hne, ite_false] at hcone
  set θ := 1 / (6 * C)
  obtain ⟨hθ, hθ4⟩ := theta_facts hC
  set μ := coneMu' p
  set b := min 1 (c * (θ ^ 2 / 256) ^ μ / 2)
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨θ, hθ, hθ4, 6 * C + 7, by linarith, b, hb, min_le_left _ _,
    min (1 / 2) (256 * δa / θ ^ 2), lt_min (by norm_num) (by positivity), fun δ hδ hlt => ?_⟩
  have hδ12 : δ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hδ' : θ ^ 2 * δ / 256 < δa := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := θ * √δ / 8
  set κ := 3 * θ
  have hη : 0 < η := by positivity
  have hκ : 0 < κ := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hI : c * (θ ^ 2 / 256) ^ μ * δ ^ μ ≤
      ∫ ω, Phi (continuous_NMU C) tOne η κ (Zlimit B p 1 ω) ∂P' := by
    have h1 := hcone (θ ^ 2 * δ / 256) (by positivity) hδ'
    rw [rpow_delta' hθ hδ] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans (integral_Phi_ge _ tOne hη hκ B hB p _
      (Eventually.of_forall fun ω hω => ?_)))
    obtain ⟨hE, hG⟩ := hω
    have h2k := two_kappa hC
    refine ⟨NMU_le hC0 (NM_le (by positivity) fun t => ?_) (fun t => ?_) (by positivity), ?_, ?_⟩
    · have := hE (rhoP t) (le_max_right _ _)
      rw [sqrt_delta' hθ hδ] at this
      exact this
    · exact abs_le_of_sq_add hC0 (hG.1 (rhoP t) (le_max_right _ _))
    · have := hG.2.1; change 1 / C ≤ (Zlimit B p 1 ω tOne).1 at this; linarith
    · have := hG.2.2; change 1 / C ≤ (Zlimit B p 1 ω tOne).2 at this; linarith
  have hev := block_of_limit p hp B hB hind (continuous_NMU C) tOne hη hκ
    (fun L => SCU θ δ (6 * C + 7) L) (fun L => (depOn_SCU θ δ _ L).measurableSet) (fun _ => 1) ?_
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
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    obtain ⟨hN, hsup⟩ := NMU_lt hNU
    push Not at hbad
    rw [win_fwd] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hηθ : η ≤ θ := eta_le_theta hθ hδ (by linarith)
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
    -- the path bound at the integer points
    have hpt : ∀ (k : ℕ) (hk : k ≤ L) (b' : Burger), |crd b' (ZnPath L X 1 ⟨((k : ℤ) : ℝ) / L,
        mem_Icc_div hL (int_pt k L hk)⟩)| < C + η := by
      intro k hk b'
      have := hsup ⟨((k : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt k L hk)⟩ b'
      rwa [rhoP_of_nonneg _ (by positivity)] at this
    refine ⟨⟨fun j hj1 hjL => ?_, fun b' => ?_⟩, ?_⟩
    · by_cases h0 : (window X 1 j).burgers = []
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
    · have hBg := cB_ge hX b' 1 L
      rw [win_fwd, show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero,
        sub_zero, dB_Zn hL hX (int_pt L L le_rfl) b'] at hBg
      have hpt1 : (⟨(((L : ℕ) : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt L L le_rfl)⟩ :
          Set.Icc (-1 : ℝ) 1) = tOne := pt_one hL (int_pt L L le_rfl)
      rw [hpt1] at hBg
      have := hκb b'
      calc θ * √(2 * L) ≤ 3 * θ * √L := sqrt_two_le hθ hL0.le 3 (by norm_num) (by norm_num)
        _ = √L * κ := by ring
        _ ≤ √L * crd b' (ZnPath L X 1 tOne) := mul_le_mul_of_nonneg_left this.le hsL
        _ ≤ _ := hBg
    · -- `|X(1,L)| ≤ (6C + 7) L^{1/2}`
      have hBo : ∀ b', (cB (window X 1 L) b' : ℝ) ≤ 2 * (C + η) * √L := by
        intro b'
        have h := cB_le_of_walk hX b' 1 L (2 * (C + η) * √L) (by positivity) (fun k hk => by
          rw [show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) + k - 1 = k by ring]
          push_cast
          rw [dB_Zn hL hX (int_pt L L le_rfl) b', dB_Zn hL hX (int_pt k L hk) b']
          have h1 := hpt L le_rfl b'
          have h2 := hpt k hk b'
          have h1' := abs_lt.1 h1
          have h2' := abs_lt.1 h2
          nlinarith [mul_le_mul_of_nonneg_left h1'.2.le hsL,
            mul_le_mul_of_nonneg_left h2'.1.le hsL])
        rwa [win_fwd] at h
      have hOo : ∀ b', (cO (window X 1 L) b' : ℝ) ≤ (C + η) * √L := by
        intro b'
        have h := cO_le_of_walk hX b' 1 L ((C + η) * √L) (by positivity) (fun k hk => by
          rw [show (1 : ℤ) + k - 1 = k by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero,
            dB_Zn hL hX (int_pt k L hk) b']
          have h2' := abs_lt.1 (hpt k hk b')
          nlinarith [mul_le_mul_of_nonneg_left h2'.1.le hsL])
        rwa [win_fwd] at h
      unfold lenR
      rw [orders_length_eq, burgers_length_eq]
      push_cast
      have hη1 : η * √L ≤ √L := by nlinarith
      have e1 : 2 * (C + η) * √L = 2 * (C * √L) + 2 * (η * √L) := by ring
      have e2 : (C + η) * √L = C * √L + η * √L := by ring
      have e3 : (6 * C + 7) * √L = 6 * (C * √L) + 7 * √L := by ring
      have := hBo .H; have := hBo .C; have := hOo .H; have := hOo .C
      rw [e3]
      linarith

end blocks

/-- `Q(N)` for `R'_n(C)`: `QC` and `|X(1,N)| ≤ K N^{1/2}`. -/
def QCU (θ K : ℝ) (N : ℕ) : Set Seq :=
  {X | X ∈ QC θ N ∧ (lenR (window X 1 N) : ℝ) ≤ K * √(N : ℝ)}

lemma depOn_QCU (θ K : ℝ) (N : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (N : ℤ)) (QCU θ K N) := by
  intro X X' h
  have h1 := depOn_QC θ N X X' h
  have h2 := depOn_window (a := 1) (b := (N : ℤ))
    (fun r => (lenR r : ℝ) ≤ K * √(N : ℝ)) X X' h
  simp only [Set.mem_ofPred_eq] at h2
  simp only [QCU, Set.mem_ofPred_eq]
  exact and_congr h1 h2

theorem stepCU_incl {θ δ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) {N M L : ℕ} (hNL : N = M + L)
    (hM : δ * L / 2 ≤ M) (hN : (N : ℝ) ≤ 2 * L) (hM4 : 4 * (M : ℝ) ≤ N) (X : Seq)
    (h1 : X ∈ QCU θ (2 * K) M) (h2 : (fun n => X (n + M)) ∈ SCU θ δ K L) :
    X ∈ QCU θ (2 * K) N := by
  refine ⟨stepC_incl hθ hNL hM hN X h1.1 h2.1, ?_⟩
  have h2' := h2.2
  rw [win_shift X (show N = M + L from hNL)] at h2'
  have h1' := h1.2
  have hseg := seg_split X (show M ≤ N by omega)
  have hlen := lenR_uv (segment X 1 M) (segment X ((M : ℤ) + 1) N)
  unfold window at h1' h2' ⊢
  rw [hseg]
  have hLN : √(L : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ N by omega))
  have hMN := two_sqrt_le hM4
  have hlen' : (lenR (reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) N)) : ℝ) ≤
      lenR (reduce (segment X 1 M)) + lenR (reduce (segment X ((M : ℤ) + 1) N)) := by
    exact_mod_cast hlen
  nlinarith [mul_le_mul_of_nonneg_left hLN hK, mul_le_mul_of_nonneg_left hMN hK]

/-! ### Base words for `R'_n(C)` -/

lemma pair_step (r : Reduced) : [Sym.burger .H, Sym.order .H].foldl Reduced.step r = r := by
  simp only [List.foldl_cons, List.foldl_nil, Reduced.step, Reduced.fill]
  rw [extractLast_append_last _ _ _ (by rfl)]

lemma pairsH_succ (j : ℕ) : pairsH (j + 1) = Sym.burger .H :: Sym.order .H :: pairsH j := by
  simp [pairsH, List.replicate_succ]

/-- Every prefix of the pairs word leaves at most one extra `H` on the stack. -/
lemma foldl_take_pairsH (j : ℕ) : ∀ (k : ℕ) (r : Reduced), ∃ e : List Burger,
    ((pairsH j).take k).foldl Reduced.step r = ⟨r.orders, r.burgers ++ e⟩ := by
  induction j with
  | zero => intro k r; exact ⟨[], by simp [pairsH]⟩
  | succ j ih =>
    intro k r
    rcases k with _ | _ | k
    · exact ⟨[], by simp⟩
    · exact ⟨[.H], by simp [pairsH_succ, Reduced.step]⟩
    · rw [pairsH_succ, List.take_succ_cons, List.take_succ_cons, List.foldl_cons, List.foldl_cons]
      have := pair_step r
      simp only [List.foldl_cons, List.foldl_nil] at this
      rw [this]
      exact ih k r

/-- The base burgers: `m + 1 + e` `H`'s and `m` `C`'s, with `m = ⌊θ√N⌋` and
`e = (N − 2m − 1) mod 2`. -/
def baseBurC (θ : ℝ) (N : ℕ) : List Burger :=
  List.replicate (⌊θ * √(N : ℝ)⌋₊ + 1 + (N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) % 2) .H ++
    List.replicate ⌊θ * √(N : ℝ)⌋₊ .C

def baseC (θ : ℝ) (N : ℕ) : List Sym :=
  if N = 0 then [] else
    (baseBurC θ N).map Sym.burger ++ pairsH ((N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) / 2)

lemma four_floor_le {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) {N : ℕ} (hN : 1 ≤ N) :
    4 * ⌊θ * √(N : ℝ)⌋₊ ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : √(N : ℝ) ≤ N := by
    have := Real.sqrt_le_sqrt hN1
    rw [Real.sqrt_one] at this
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ N by linarith)]
  have hm : (⌊θ * √(N : ℝ)⌋₊ : ℝ) ≤ θ * √(N : ℝ) := Nat.floor_le (by positivity)
  have : (4 * ⌊θ * √(N : ℝ)⌋₊ : ℝ) ≤ N := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
  exact_mod_cast this

lemma baseC_length {θ : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (N : ℕ) : (baseC θ N).length = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [baseC]
  have h := four_floor_le hθ hθ4 hN
  simp only [baseC, show N ≠ 0 by omega, ite_false, baseBurC, List.length_append, List.length_map,
    List.length_replicate, pairsH_length]
  omega

lemma flex_not_mem_baseC (θ : ℝ) (N : ℕ) : Sym.flex ∉ baseC θ N := by
  unfold baseC
  split_ifs
  · simp
  · simp only [List.mem_append, not_or]
    exact ⟨by simp, flex_not_mem_pairsH _⟩

lemma baseC_QCU {θ K : ℝ} (hθ : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hK : 2 ≤ K) {N : ℕ} (hN : 1 ≤ N)
    {X : Seq} (hX : segment X 1 N = baseC θ N) : X ∈ QCU θ (2 * K) N := by
  have hN0 : N ≠ 0 := by omega
  simp only [baseC, hN0, ite_false] at hX
  set bs := baseBurC θ N
  set j := (N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) / 2
  have hred : window X 1 N = ⟨[], bs⟩ := by
    rw [window, hX]
    have : reduce (bs.map Sym.burger ++ pairsH j) = (pairsH j).foldl Reduced.step
        (reduce (bs.map Sym.burger)) := by simp [reduce, List.foldl_append]
    rw [this, reduce_burgersW, foldl_pairsH']
  have hm : (⌊θ * √(N : ℝ)⌋₊ : ℝ) ≤ θ * √(N : ℝ) := Nat.floor_le (by positivity)
  have hs : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  refine ⟨⟨fun i hi1 hiN => ?_, fun b => ?_⟩, ?_⟩
  · rw [window, segment_take X hiN, hX, List.take_append]
    have : reduce (List.take i (bs.map Sym.burger) ++
        List.take (i - (bs.map Sym.burger).length) (pairsH j)) =
        (List.take (i - (bs.map Sym.burger).length) (pairsH j)).foldl Reduced.step
          (reduce (List.take i (bs.map Sym.burger))) := by simp [reduce, List.foldl_append]
    rw [this, ← List.map_take, reduce_burgersW]
    obtain ⟨e, he⟩ := foldl_take_pairsH j (i - (bs.map Sym.burger).length) ⟨[], bs.take i⟩
    rw [he]
    simp only [ne_eq, List.append_eq_nil_iff, not_and_or, List.take_eq_nil_iff, not_or]
    left
    refine ⟨by omega, ?_⟩
    simp [bs, baseBurC]
  · rw [hred]
    cases b
    · simp [cB, bs, baseBurC, List.count_replicate]
    · simp [cB, bs, baseBurC, List.count_replicate]; omega
  · rw [hred]
    simp only [lenR, List.length_nil, zero_add, bs, baseBurC, List.length_append,
      List.length_replicate]
    have he : (N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) % 2 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have he' : (((N - 2 * ⌊θ * √(N : ℝ)⌋₊ - 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast he
    push_cast
    nlinarith

/-- The event of items 1 and 3 of `R'_n(C)`: every `X(1,i)`, `i ∈ [1,n]`, contains a burger, and
`|X(1,n)| ≤ C n^{1/2}`. -/
def RC (C : ℝ) (n : ℕ) : Set Seq :=
  {X | (∀ i ∈ Finset.Icc 1 n, (window X 1 i).burgers ≠ []) ∧
    (lenR (window X 1 n) : ℝ) ≤ C * √(n : ℝ)}

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-X-asymp'`, eq. `eqn-X-burger-asymp'`**, with conditions 1 and 3 of `R'_n(C)`:
there is `C₀` such that for every `C ≥ C₀` and `ε > 0`,
`P(every X(1,i), i ≤ n, has a burger, and |X(1,n)| ≤ C n^{1/2}) ≥ c n^{−μ'−ε}` for all `n ≥ 1`. -/
theorem X_asymp'_R (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (RC C n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, b, hb, hb1, δ₀, hδ₀, hblk⟩ := blockCU Shi Shi2 B hB hind p hp0 hp
  have hK0 : 0 ≤ K := by linarith
  let Blk : ℝ → ℕ → Set Seq := fun δ L => {X | δ ≤ 1 / 4 ∧ X ∈ SCU θ δ K L}
  have key := assemble (p := p) (μ := coneMu' p) coneMu'_nonneg (QCU θ (2 * K)) Blk ?_ ?_ ?_
  · refine ⟨2 * K, by positivity, fun C hC ε hε => ?_⟩
    obtain ⟨c, hc, h⟩ := key ε hε
    refine ⟨c, hc, fun n hn => (h n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun X hX => ⟨fun i hi => ?_, ?_⟩))⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      exact hX.1.1 i h1 h2
    · exact hX.2.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  · refine ⟨b, hb, hb1, min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), fun δ hδ hlt => ?_⟩
    filter_upwards [hblk δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))] with L hL
    refine hL.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_))
    exact ⟨(lt_of_lt_of_le hlt (min_le_right _ _)).le, hX⟩
  · intro δ hδ hδ2 N hN
    obtain ⟨hM1, hMN, hM, hN2, -⟩ := floor_facts hδ hδ2 hN
    set M := ⌊δ * N⌋₊
    set L := N - M
    by_cases hδ4 : δ ≤ 1 / 4
    · have hM4 : 4 * (M : ℝ) ≤ N := by
        have := Nat.floor_le (show 0 ≤ δ * N by positivity)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hBlk : Blk δ L = SCU θ δ K L := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, hδ4, true_and]
      rw [hBlk, mul_comm, ← measure_block_inter p (depOn_QCU θ (2 * K) M) (depOn_SCU θ δ K L)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX =>
        stepCU_incl hθ.le hK0 (show N = M + L by omega) hM hN2 hM4 X hX.1 hX.2)
    · have h0 : Blk δ L = ∅ := by
        ext X; simp only [Blk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hδ4
      rw [h0, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact ENNReal.toReal_nonneg
  · intro N₁
    exact base_bound p hp _ (baseC θ) (flex_not_mem_baseC θ) (baseC_length hθ.le hθ4)
      (fun N hN X hX => baseC_QCU hθ.le hθ4 hK hN hX) N₁

end main

end XA
end GMS
