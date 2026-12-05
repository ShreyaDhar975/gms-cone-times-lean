import GMSConeTimes.XAsympReg
import GMSConeTimes.NBCompare
import GMSConeTimes.BMImports

/-!
# Lemma `prop-X-asymp'`: item 2 of `R'_n(C)`

`XAsympReg.lean` proves items 1 and 3 of `R'_n(C)` (`X_asymp'_R`). This file adds item 2:
`X(1,n)` contains at least `C⁻¹ n^{1/2}` hamburger orders and at least `C⁻¹ n^{1/2}` cheeseburger
orders (`X_asymp'_full`).

ROUTE (differs from the paper). The paper gets item 2 from condition `item-nonempty-orders'` of
its block events: the walk dips by `C⁻¹(δ^{k−1}n)^{1/2}` in both coordinates. It asserts the
probability is `⪰ δ^{μ'}` "by `eqn-bm-cone-asymp'`", but that estimate only controls the sup and
the endpoint of the path, not the running infima. Here the multi-scale event of `X_asymp'_R` is
kept as it is, on `[1, M]` with `M = ⌊n/2⌋`, and one more block is added on `[M+1, n]`:
* its path stays in the `η`-neighbourhood of the `3π/2`-cone, so every prefix keeps a burger;
* it ends in the first quadrant, as the blocks of `X_asymp'_R` do;
* each coordinate dips below `−A` (at the times `1/3` and `2/3`). This creates more orders of each
  type than the prefix `X(1,M)` has burgers (at most `2K M^{1/2}`).

This block has probability bounded below by a constant, by Theorem `prop-burger-limit` and the
support theorem for `Z` (`Imported.BMSupport`, an import already used in Appendix A). The
`n^{−μ'+o(1)}` rate is unchanged.

FAITHFULNESS: as in `X_asymp'_R`, the bound is for every `C ≥ C₀` rather than every `C > 4`, and
for all large `n`. Item 2 forces `n ≥ 2C⁻²`-type lower bounds, so `R'_1(C) = ∅`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace XA

/-! ### Unmatched orders of a concatenation -/

/-- Orders of type `b` in `v` that are not matched by `b`-burgers of `s` stay unmatched. -/
lemma foldl_fill_cO (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cO s b + os.count (.ord b) ≤ cO (os.foldl Reduced.fill s) b + cB s b := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    have h := ih (s.fill o)
    rcases fill_cases s o with ⟨y, hy, ho, hc⟩ | ⟨hz, ho, hbur⟩
    · have hcO : cO (s.fill o) b = cO s b := by simp only [cO, ho]
      have hcb := hc b
      split_ifs with hob
      · subst hob
        have : y = b := (fills_ord b y).1 hy
        subst this
        simp only [ite_true] at hcb
        omega
      · omega
    · have hcB : cB (s.fill o) b = cB s b := by simp only [cB, hbur]
      have hcO : cO (s.fill o) b = cO s b + (if o = .ord b then 1 else 0) := by
        simp only [cO, ho, List.count_append, List.count_singleton, beq_iff_eq]
      split_ifs at hcO ⊢ <;> omega

/-- `N_b^{order}(v) ≤ N_b^{order}(uv) + N_b^{burger}(u)`. -/
lemma cO_uv_ge (u v : List Sym) (b : Burger) :
    cO (reduce v) b ≤ cO (reduce (u ++ v)) b + cB (reduce u) b := by
  rw [reduce_uv]
  have := foldl_fill_cO b (reduce v).orders (reduce u)
  change cO (reduce v) b ≤ cO ((reduce v).orders.foldl Reduced.fill (reduce u)) b + _
  unfold cO at this ⊢
  omega

/-- Each order removes at most one burger. -/
lemma foldl_fill_cB (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB s b ≤ cB (os.foldl Reduced.fill s) b + os.length := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (s.fill o)
    rcases fill_cases s o with ⟨y, -, -, hc⟩ | ⟨-, -, hbur⟩
    · have := hc b
      split_ifs at this <;> omega
    · have hcB : cB (s.fill o) b = cB s b := by simp only [cB, hbur]
      omega

/-- `N_b^{burger}(u) ≤ N_b^{burger}(uv) + |orders of v|`. -/
lemma cB_uv_ge (u v : List Sym) (b : Burger) :
    cB (reduce u) b ≤ cB (reduce (u ++ v)) b + (reduce v).orders.length := by
  rw [reduce_uv]
  have := foldl_fill_cB b (reduce v).orders (reduce u)
  simp only [cB, List.count_append] at this ⊢
  omega

lemma cB_le_lenR (r : Reduced) (b : Burger) : cB r b ≤ lenR r := by
  unfold cB lenR
  have := List.count_le_length (a := b) (l := r.burgers)
  omega

lemma cO_le_lenR (r : Reduced) (b : Burger) : cO r b ≤ lenR r := by
  unfold cO lenR
  have := List.count_le_length (a := Demand.ord b) (l := r.orders)
  omega

/-! ### The target path for the support theorem -/

/-- Hat function of height `1` and half-width `1/6` centred at `c`. -/
def hat (c t : ℝ) : ℝ := max 0 (1 - 6 * |t - c|)

lemma continuous_hat (c : ℝ) : Continuous (hat c) := by
  unfold hat; fun_prop

lemma hat_nonneg (c t : ℝ) : 0 ≤ hat c t := le_max_left _ _

lemma hat_le_one (c t : ℝ) : hat c t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (t - c)])

lemma hat_disj (t : ℝ) : hat (1 / 3) t = 0 ∨ hat (2 / 3) t = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have p1 : 0 < 1 - 6 * |t - 1 / 3| := by
    by_contra hc; push Not at hc; exact h1 (max_eq_left hc)
  have p2 : 0 < 1 - 6 * |t - 2 / 3| := by
    by_contra hc; push Not at hc; exact h2 (max_eq_left hc)
  have a1 := le_abs_self (t - 1 / 3)
  have a2 := neg_abs_le (t - 2 / 3)
  linarith

lemma hat_zero_of {c t : ℝ} (h : 1 / 6 ≤ |t - c|) : hat c t = 0 :=
  max_eq_left (by linarith)

/-- The target path: `ψ(t) − a·(hat_{1/3}, hat_{2/3})` with `ψ(t) = 2 max(t, 0)`. -/
def fDip (a : ℝ) : PathT :=
  ⟨fun t => (2 * max (t : ℝ) 0 - a * hat (1 / 3) t, 2 * max (t : ℝ) 0 - a * hat (2 / 3) t), by
    have h1 := continuous_hat (1 / 3)
    have h2 := continuous_hat (2 / 3)
    fun_prop⟩

lemma fDip_apply (a : ℝ) (t : Set.Icc (-1 : ℝ) 1) :
    fDip a t = (2 * max (t : ℝ) 0 - a * hat (1 / 3) t, 2 * max (t : ℝ) 0 - a * hat (2 / 3) t) :=
  rfl

/-- Times `1/3` and `2/3`. -/
def tq1 : Set.Icc (-1 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
def tq2 : Set.Icc (-1 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩

/-- Test functional of the dip block: `NMU`, plus `A + U(1/3)` and `A + V(2/3)`. -/
def NDip (A K : ℝ) (γ : PathT) : ℝ := max (NMU K γ) (max (A + (γ tq1).1) (A + (γ tq2).2))

lemma continuous_NDip (A K : ℝ) : Continuous (NDip A K) := by
  have e1 : Continuous fun γ : PathT => γ tq1 := continuous_eval_const _
  have e2 : Continuous fun γ : PathT => γ tq2 := continuous_eval_const _
  exact (continuous_NMU K).max ((continuous_const.add (continuous_fst.comp e1)).max
    (continuous_const.add (continuous_snd.comp e2)))

/-! ### The dip block -/

/-- The dip block on `[1, L]`: `SC θ 1 L`, `|X(1,L)| ≤ K L^{1/2}`, and at least `A L^{1/2}` orders
of each type. -/
def TDip (θ K A : ℝ) (L : ℕ) : Set Seq :=
  {X | X ∈ SC θ 1 L ∧ ((lenR (window X 1 L) : ℝ) ≤ K * √(L : ℝ) ∧
    ∀ b, A * √(L : ℝ) ≤ cO (window X 1 L) b)}

lemma depOn_TDip (θ K A : ℝ) (L : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (TDip θ K A L) := by
  intro X X' h
  have h1 := depOn_SC θ 1 L X X' h
  have h2 := depOn_window (a := 1) (b := (L : ℤ))
    (fun r => (lenR r : ℝ) ≤ K * √(L : ℝ) ∧ ∀ b, A * √(L : ℝ) ≤ cO r b) X X' h
  simp only [Set.mem_ofPred_eq] at h2
  simp only [TDip, Set.mem_ofPred_eq]
  exact and_congr h1 h2

/-- A walk dip at a time near `j/L` gives `b`-orders in `X(1,j)`. -/
lemma dip_orders {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger)
    (t : Set.Icc (-1 : ℝ) 1) (j : ℕ) (hj : j ≤ L) (hjt : |(t : ℝ) - (j : ℝ) / L| ≤ 1 / L)
    {D : ℝ} (hD : crd b (ZnPath L X 1 t) ≤ -D) :
    D * √(L : ℝ) - 1 ≤ (cO (window X 1 j) b : ℝ) + cF (window X 1 j) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  set u : Set.Icc (-1 : ℝ) 1 := ⟨((j : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt j L hj)⟩
  have hlip := PS.Zn_lip hL hX t u
  have hu : ((u : Set.Icc (-1 : ℝ) 1) : ℝ) = (j : ℝ) / L := by simp [u]
  rw [hu] at hlip
  have hcrd : crd b (ZnPath L X 1 u) ≤ crd b (ZnPath L X 1 t) + 1 / √(L : ℝ) := by
    have h1 : |crd b (ZnPath L X 1 u) - crd b (ZnPath L X 1 t)| ≤
        ‖ZnPath L X 1 t - ZnPath L X 1 u‖ := by
      rw [abs_sub_comm]
      cases b
      · simpa [crd] using norm_snd_le (ZnPath L X 1 t - ZnPath L X 1 u)
      · simpa [crd] using norm_fst_le (ZnPath L X 1 t - ZnPath L X 1 u)
    have h2 : √(L : ℝ) * |(t : ℝ) - j / L| ≤ 1 / √(L : ℝ) := by
      calc √(L : ℝ) * |(t : ℝ) - j / L| ≤ √(L : ℝ) * (1 / L) :=
            mul_le_mul_of_nonneg_left hjt hs.le
        _ = 1 / √(L : ℝ) := by
          field_simp
          rw [Real.sq_sqrt hL0.le]
    have := (abs_le.1 (h1.trans (hlip.trans h2))).2
    linarith
  have hO := cO_add_cF_ge hX b 1 j
  rw [win_fwd, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + j - 1 = j by ring, dB_zero,
    zero_sub] at hO
  push_cast at hO
  rw [dB_Zn hL hX (int_pt j L hj) b] at hO
  have : √(L : ℝ) * crd b (ZnPath L X 1 u) ≤ -D * √(L : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left hcrd hs.le
    rw [mul_add, mul_one_div_cancel hs.ne'] at this
    nlinarith
  linarith

lemma floor_third {L : ℕ} (hL : 1 ≤ L) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ⌊q * L⌋₊ ≤ L ∧ |q - (⌊q * L⌋₊ : ℝ) / L| ≤ 1 / L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := Nat.floor_le (show 0 ≤ q * L by positivity)
  have h2 := Nat.lt_floor_add_one (q * L)
  refine ⟨?_, ?_⟩
  · have : (⌊q * L⌋₊ : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  · rw [abs_le]
    constructor
    · rw [show q - (⌊q * L⌋₊ : ℝ) / L = (q * L - ⌊q * L⌋₊) / L by field_simp]
      rw [le_div_iff₀ hL0]
      have : -(1 / (L : ℝ)) * L = -1 := by field_simp
      linarith
    · rw [show q - (⌊q * L⌋₊ : ℝ) / L = (q * L - ⌊q * L⌋₊) / L by field_simp]
      rw [div_le_div_iff_of_pos_right hL0]
      linarith

lemma third_mem : (1 / 3 : ℝ) = ((tq1 : Set.Icc (-1 : ℝ) 1) : ℝ) := rfl
lemma twothird_mem : (2 / 3 : ℝ) = ((tq2 : Set.Icc (-1 : ℝ) 1) : ℝ) := rfl

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 1600000 in
/-- **The dip block has probability bounded below** (support theorem + Theorem
`prop-burger-limit`). -/
theorem blockDip (Sup : Imported.BMSupport)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (hp : (p : ℝ) < 1 / 2) {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {A : ℝ} (hA : 0 ≤ A) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ L in atTop, q ≤ (mu p (TDip θ (6 * (A + 6) + 7) A L)).toReal := by
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = θ / 4 := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = η / 2 := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = A + 3 := ⟨_, rfl⟩
  obtain ⟨C', hCd⟩ : ∃ C' : ℝ, C' = A + 6 := ⟨_, rfl⟩
  rw [show 6 * (A + 6) + 7 = 6 * C' + 7 by rw [hCd]]
  have hη : 0 < η := by rw [hηd]; positivity
  have hκ : (0 : ℝ) < κ := by rw [hκd]; norm_num
  have hr : 0 < r := by rw [hrd]; positivity
  have hη16 : η ≤ 1 / 16 := by rw [hηd]; linarith
  have hC0 : 0 ≤ C' := by linarith
  have ha : 0 ≤ a := by linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf0 : fDip a ⟨0, h0⟩ = 0 := by
    rw [fDip_apply]
    simp only [max_self, mul_zero, zero_sub]
    rw [hat_zero_of (by norm_num [abs_of_neg]), hat_zero_of (by norm_num [abs_of_neg])]
    simp
  set Aset := {ω | dist (Zlimit B p 1 ω) (fDip a) < r}
  have hpos : 0 < P' Aset := Sup P' B hB hind p hp 1 h0 (fDip a) hf0 r hr
  set v := (P' Aset).toReal
  have hv : 0 < v := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hI : v ≤ ∫ ω, Phi (continuous_NDip (A + 1) C') tOne η κ (Zlimit B p 1 ω) ∂P' := by
    refine integral_Phi_ge _ tOne hη hκ B hB p Aset (Eventually.of_forall fun ω hω => ?_)
    have hd : ∀ t, |(Zlimit B p 1 ω t).1 - (fDip a t).1| < r ∧
        |(Zlimit B p 1 ω t).2 - (fDip a t).2| < r := by
      intro t
      have := (ContinuousMap.dist_apply_le_dist t).trans_lt hω
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
      exact this
    have hfb : ∀ t : Set.Icc (-1 : ℝ) 1, |(fDip a t).1| ≤ a + 2 ∧ |(fDip a t).2| ≤ a + 2 := by
      intro t
      rw [fDip_apply]
      have ht1 := t.2.2
      have hm0 : 0 ≤ max (t : ℝ) 0 := le_max_right _ _
      have hm1 : max (t : ℝ) 0 ≤ 1 := max_le ht1 zero_le_one
      have := hat_nonneg (1 / 3) t; have := hat_le_one (1 / 3) t
      have := hat_nonneg (2 / 3) t; have := hat_le_one (2 / 3) t
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
    have hη2 : 0 ≤ η / 2 := by linarith
    refine ⟨max_le (NMU_le hC0 (NM_le hη2 fun t => ?_) (fun t => ?_)
      hη2) (max_le ?_ ?_), ?_, ?_⟩
    · have hm0 : 0 ≤ max ((rhoP t : Set.Icc (-1 : ℝ) 1) : ℝ) 0 := le_max_right _ _
      rcases hat_disj (rhoP t) with h | h
      · left
        have := (abs_lt.1 (hd (rhoP t)).1).1
        rw [fDip_apply, h] at this
        simp only [mul_zero, sub_zero] at this
        linarith
      · right
        have := (abs_lt.1 (hd (rhoP t)).2).1
        rw [fDip_apply, h] at this
        simp only [mul_zero, sub_zero] at this
        linarith
    · obtain ⟨h1, h2⟩ := hd (rhoP t)
      obtain ⟨f1, f2⟩ := hfb (rhoP t)
      have hr1 : r ≤ 1 := by linarith
      refine ⟨?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (Zlimit B p 1 ω (rhoP t)).1 (fDip a (rhoP t)).1
        linarith
      · have := abs_sub_abs_le_abs_sub (Zlimit B p 1 ω (rhoP t)).2 (fDip a (rhoP t)).2
        linarith
    · have := (abs_lt.1 (hd tq1).1).2
      rw [fDip_apply] at this
      have hh : hat (1 / 3) ((tq1 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := by
        simp [hat, tq1]
      have e : ((tq1 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 / 3 := rfl
      rw [hh, e, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 3)] at this
      linarith
    · have := (abs_lt.1 (hd tq2).2).2
      rw [fDip_apply] at this
      have hh : hat (2 / 3) ((tq2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := by
        simp [hat, tq2]
      have e : ((tq2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 2 / 3 := rfl
      rw [hh, e, max_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 3)] at this
      linarith
    · have := (abs_lt.1 (hd tOne).1).1
      rw [fDip_apply] at this
      have e1 : ((tOne : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := rfl
      rw [e1, hat_zero_of (c := 1 / 3) (t := 1) (by norm_num [abs_of_pos]),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
      linarith
    · have := (abs_lt.1 (hd tOne).2).1
      rw [fDip_apply] at this
      have e1 : ((tOne : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := rfl
      rw [e1, hat_zero_of (c := 2 / 3) (t := 1) (by norm_num [abs_of_pos]),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
      linarith
  have hev := block_of_limit p hp B hB hind (continuous_NDip (A + 1) C') tOne hη hκ
    (fun L => TDip θ (6 * C' + 7) A L) (fun L => (depOn_TDip θ _ A L).measurableSet)
    (fun _ => 1) ?_ hv hI
  · exact ⟨v / 2, by linarith, hev⟩
  · obtain ⟨L₁, hL₁⟩ := exists_nat_gt (36 / θ ^ 2)
    filter_upwards [eventually_ge_atTop (max 4 L₁)] with L hLm
    have hL : 1 ≤ L := le_trans (by norm_num) ((le_max_left _ _).trans hLm)
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    have hNU1 : NMU C' (ZnPath L X 1) < η := lt_of_le_of_lt (le_max_left _ _) hNU
    have hq1 : A + 1 + (ZnPath L X 1 tq1).1 < η :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hNU
    have hq2 : A + 1 + (ZnPath L X 1 tq2).2 < η :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hNU
    obtain ⟨hN, hsup⟩ := NMU_lt hNU1
    push Not at hbad
    rw [win_fwd] at hbad
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hLm
    have hs2 : 2 ≤ √(L : ℝ) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL4
    have hθL : 6 ≤ θ * √(L : ℝ) := by
      have hLge : 36 / θ ^ 2 < L := by
        have : (L₁ : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLm
        linarith
      rw [div_lt_iff₀ (by positivity)] at hLge
      refine le_of_sq_le' (by norm_num) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hL0.le]; nlinarith
    have hhalf : 2 / 3 * √(L : ℝ) ≤ √(1 * L / 2) := by
      rw [one_mul]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hL0.le]; nlinarith
    have hbig : 2 * (η * √L) + 1 ≤ θ * √(1 * L / 2) := by
      have := mul_le_mul_of_nonneg_left hhalf hθ.le
      rw [hηd]
      nlinarith
    have hpt : ∀ (k : ℕ) (hk : k ≤ L) (b' : Burger), |crd b' (ZnPath L X 1 ⟨((k : ℤ) : ℝ) / L,
        mem_Icc_div hL (int_pt k L hk)⟩)| < C' + η := by
      intro k hk b'
      have := hsup ⟨((k : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt k L hk)⟩ b'
      rwa [rhoP_of_nonneg _ (by positivity)] at this
    refine ⟨⟨fun j hj1 hjL => ?_, fun b' => ?_⟩, ?_, fun b' => ?_⟩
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
          _ = 2 * (η * √L) + 1 := by ring
          _ ≤ _ := hbig
      · exact Or.inl h0
    · have hBg := cB_ge hX b' 1 L
      rw [win_fwd, show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero,
        sub_zero, dB_Zn hL hX (int_pt L L le_rfl) b'] at hBg
      have hpt1 : (⟨(((L : ℕ) : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt L L le_rfl)⟩ :
          Set.Icc (-1 : ℝ) 1) = tOne := pt_one hL (int_pt L L le_rfl)
      rw [hpt1] at hBg
      have := hκb b'
      calc θ * √(2 * L) ≤ 2 * θ * √L := sqrt_two_le hθ hL0.le 2 (by norm_num) (by norm_num)
        _ ≤ √L * κ := by
          have := mul_le_mul_of_nonneg_right hθ4 hsL
          rw [hκd]; linarith
        _ ≤ √L * crd b' (ZnPath L X 1 tOne) := mul_le_mul_of_nonneg_left this.le hsL
        _ ≤ _ := hBg
    · -- `|X(1,L)| ≤ (6C' + 7) L^{1/2}`
      have hBo : ∀ b', (cB (window X 1 L) b' : ℝ) ≤ 2 * (C' + η) * √L := by
        intro b'
        have h := cB_le_of_walk hX b' 1 L (2 * (C' + η) * √L)
          (mul_nonneg (by linarith) hsL) (fun k hk => by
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
      have hOo : ∀ b', (cO (window X 1 L) b' : ℝ) ≤ (C' + η) * √L := by
        intro b'
        have h := cO_le_of_walk hX b' 1 L ((C' + η) * √L)
          (mul_nonneg (by linarith) hsL) (fun k hk => by
          rw [show (1 : ℤ) + k - 1 = k by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero,
            dB_Zn hL hX (int_pt k L hk) b']
          have h2' := abs_lt.1 (hpt k hk b')
          nlinarith [mul_le_mul_of_nonneg_left h2'.1.le hsL])
        rwa [win_fwd] at h
      unfold lenR
      rw [orders_length_eq, burgers_length_eq]
      push_cast
      have hη1 : η * √L ≤ √L := by nlinarith
      have e1 : 2 * (C' + η) * √L = 2 * (C' * √L) + 2 * (η * √L) := by ring
      have e2 : (C' + η) * √L = C' * √L + η * √L := by ring
      have e3 : (6 * C' + 7) * √L = 6 * (C' * √L) + 7 * √L := by ring
      have := hBo .H; have := hBo .C; have := hOo .H; have := hOo .C
      rw [e3]
      linarith
    · -- the dips
      have key : ∀ (q : ℝ) (tq : Set.Icc (-1 : ℝ) 1), (tq : ℝ) = q → 0 ≤ q → q ≤ 1 →
          crd b' (ZnPath L X 1 tq) ≤ -(A + 1 - η) → A * √L ≤ cO (window X 1 L) b' := by
        intro q tq htq hq0 hq1 hcrd
        obtain ⟨hjL, hjt⟩ := floor_third hL q hq0 hq1
        set j := ⌊q * L⌋₊
        have h := dip_orders hL hX b' tq j hjL (by rw [htq]; exact hjt) hcrd
        have hF : cF (window X 1 j) ≤ cF (window X 1 L) := by
          have := cF_le_uv (segment X 1 j) (segment X (j + 1) L)
          rw [← Sheffield.Proved.segment_append X 1 j L (by omega) (by exact_mod_cast hjL)] at this
          exact this
        have hO : cO (window X 1 j) b' ≤ cO (window X 1 L) b' := by
          have := cO_le_uv (segment X 1 j) (segment X (j + 1) L) b'
          rw [← Sheffield.Proved.segment_append X 1 j L (by omega) (by exact_mod_cast hjL)] at this
          exact this
        have hF' : (cF (window X 1 j) : ℝ) ≤ cF (window X 1 L) := by exact_mod_cast hF
        have hO' : (cO (window X 1 j) b' : ℝ) ≤ cO (window X 1 L) b' := by exact_mod_cast hO
        have h16 := mul_le_mul_of_nonneg_right hη16 hsL
        have : (1 - 2 * η) * √L ≥ 1 := by linarith
        linarith
      cases b'
      · exact key (2 / 3) tq2 rfl (by norm_num) (by norm_num) (by
          change (ZnPath L X 1 tq2).2 ≤ _; linarith)
      · exact key (1 / 3) tq1 rfl (by norm_num) (by norm_num) (by
          change (ZnPath L X 1 tq1).1 ≤ _; linarith)

end blocks

/-! ### Item 2 of `R'_n(C)` -/

/-- The full event `R'_n(C)`: every `X(1,i)`, `i ∈ [1,n]`, contains a burger; `X(1,n)` contains at
least `C⁻¹ n^{1/2}` orders of each type; `|X(1,n)| ≤ C n^{1/2}`. -/
def RCfull (C : ℝ) (n : ℕ) : Set Seq :=
  {X | (∀ i ∈ Finset.Icc 1 n, (window X 1 i).burgers ≠ []) ∧
    (∀ b, C⁻¹ * √(n : ℝ) ≤ cO (window X 1 n) b) ∧
    (lenR (window X 1 n) : ℝ) ≤ C * √(n : ℝ)}

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The multi-scale part of `X_asymp'_R`, with its constants exposed. -/
theorem X_asymp'_Q (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ K : ℝ, 2 ≤ K ∧ ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (QCU θ (2 * K) n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, b, hb, hb1, δ₀, hδ₀, hblk⟩ := blockCU Shi Shi2 B hB hind p hp0 hp
  have hK0 : 0 ≤ K := by linarith
  let Blk : ℝ → ℕ → Set Seq := fun δ L => {X | δ ≤ 1 / 4 ∧ X ∈ SCU θ δ K L}
  have key := assemble (p := p) (μ := coneMu' p) coneMu'_nonneg (QCU θ (2 * K)) Blk ?_ ?_ ?_
  · exact ⟨θ, hθ, hθ4, K, hK, key⟩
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

/-- **Lemma `prop-X-asymp'`, eq. `eqn-X-burger-asymp'`, with all three conditions of `R'_n(C)`**,
conditional on Shimura's results and the support theorem for `Z`: there is `C₀` such that for
every `C ≥ C₀` and `ε > 0`, `P(R'_n(C)) ≥ c n^{−μ'−ε}` for all large `n`. -/
theorem X_asymp'_full (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (RCfull C n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, hQ⟩ := X_asymp'_Q Shi Shi2 B hB hind p hp0 hp
  set A := 2 * (2 * K) + 1
  have hA : 0 ≤ A := by positivity
  set KD := 6 * (A + 6) + 7
  obtain ⟨q, hq, hT⟩ := blockDip Sup B hB hind p hp hθ hθ4 hA
  have hKD : 0 ≤ KD := by positivity
  refine ⟨2 * K + KD + 2, by positivity, fun C hC ε hε => ?_⟩
  obtain ⟨c, hc, hQc⟩ := hQ ε hε
  obtain ⟨L₀, hLL₀⟩ := eventually_atTop.1 hT
  refine ⟨c * q, mul_pos hc hq, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * L₀ + 2)] with n hn
  set M := n / 2
  set L := n - M
  have hM1 : 1 ≤ M := by omega
  have hML : M ≤ L := by omega
  have hLM : L ≤ 2 * M := by omega
  have hnL : n = M + L := by omega
  have hL₀ : L₀ ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hMn : M ≤ n := by omega
  have hTL := hLL₀ L hL₀
  have hQM := hQc M hM1
  have hC2 : 2 ≤ C := by linarith
  have hCpos : 0 < C := by linarith
  -- probability
  have hprob : (mu p (QCU θ (2 * K) M ∩ {X | (fun k => X (k + M)) ∈ TDip θ KD A L})).toReal ≤
      (mu p (RCfull C n)).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)
    obtain ⟨h1, h2⟩ := hX
    have hQC := stepC_incl (δ := 1) hθ.le hnL (by
      have : (L : ℝ) ≤ 2 * M := by exact_mod_cast hLM
      linarith) (by
      have : (n : ℝ) = M + L := by exact_mod_cast hnL
      have : (M : ℝ) ≤ L := by exact_mod_cast hML
      linarith) X h1.1 h2.1
    have hMr : (M : ℝ) ≤ L := by exact_mod_cast hML
    have hsM : √(M : ℝ) ≤ √(L : ℝ) := Real.sqrt_le_sqrt hMr
    have hsLn : √(L : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ n by omega))
    have hsMn : √(M : ℝ) ≤ √(n : ℝ) := hsM.trans hsLn
    have hsn2 : √(n : ℝ) ≤ 2 * √(L : ℝ) := by
      have hn2 : (n : ℝ) ≤ 2 * L := by
        have : (n : ℝ) = M + L := by exact_mod_cast hnL
        linarith
      calc √(n : ℝ) ≤ √(2 * L) := Real.sqrt_le_sqrt hn2
        _ ≤ 2 * √(L : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]
          have : √(2 : ℝ) ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg (L : ℝ)]
    have hseg := seg_split X (show M ≤ n by omega)
    have hwin : window X 1 n = reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) n) := by
      unfold window; rw [hseg]
    have htail : window (fun k => X (k + M)) 1 L = reduce (segment X ((M : ℤ) + 1) n) := by
      rw [win_shift X hnL]; rfl
    have hpre : window X 1 M = reduce (segment X 1 M) := rfl
    have hlenP : (lenR (window X 1 M) : ℝ) ≤ 2 * K * √(M : ℝ) := h1.2
    have hlenT : (lenR (window (fun k => X (k + M)) 1 L) : ℝ) ≤ KD * √(L : ℝ) := h2.2.1
    refine ⟨fun i hi => ?_, fun b => ?_, ?_⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      exact hQC.1 i hi1 hi2
    · have h3 := cO_uv_ge (segment X 1 M) (segment X ((M : ℤ) + 1) n) b
      have h4 := cB_le_lenR (window X 1 M) b
      have h5 := h2.2.2 b
      rw [htail] at h5
      rw [hpre] at h4 hlenP
      rw [hwin]
      have h3' : (cO (reduce (segment X ((M : ℤ) + 1) n)) b : ℝ) ≤
          cO (reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) n)) b +
            cB (reduce (segment X 1 M)) b := by exact_mod_cast h3
      have h4' : (cB (reduce (segment X 1 M)) b : ℝ) ≤ lenR (reduce (segment X 1 M)) := by
        exact_mod_cast h4
      have hCinv : C⁻¹ * √(n : ℝ) ≤ √(n : ℝ) / 2 := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hC2
      have hK0 : 0 ≤ K := by linarith
      have : 2 * K * √(M : ℝ) ≤ 2 * K * √(L : ℝ) := mul_le_mul_of_nonneg_left hsM (by positivity)
      simp only [A] at h5
      nlinarith
    · have hl := lenR_uv (segment X 1 M) (segment X ((M : ℤ) + 1) n)
      rw [hwin]
      rw [hpre] at hlenP
      rw [htail] at hlenT
      have hl' : (lenR (reduce (segment X 1 M ++ segment X ((M : ℤ) + 1) n)) : ℝ) ≤
          lenR (reduce (segment X 1 M)) + lenR (reduce (segment X ((M : ℤ) + 1) n)) := by
        exact_mod_cast hl
      have hK0 : 0 ≤ K := by linarith
      have e1 : 2 * K * √(M : ℝ) ≤ 2 * K * √(n : ℝ) := mul_le_mul_of_nonneg_left hsMn (by positivity)
      have e2 : KD * √(L : ℝ) ≤ KD * √(n : ℝ) := mul_le_mul_of_nonneg_left hsLn hKD
      have e3 : (2 * K + KD) * √(n : ℝ) ≤ C * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      nlinarith
  rw [measure_block_inter p (depOn_QCU θ (2 * K) M) (depOn_TDip θ KD A L)] at hprob
  refine le_trans ?_ hprob
  have hMpow : (n : ℝ) ^ (-coneMu' p - ε) ≤ (M : ℝ) ^ (-coneMu' p - ε) := by
    have hμ : 0 ≤ coneMu' p := coneMu'_nonneg
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hM1) (by exact_mod_cast hMn)
      (by linarith)
  calc c * q * (n : ℝ) ^ (-coneMu' p - ε) ≤ c * q * (M : ℝ) ^ (-coneMu' p - ε) :=
        mul_le_mul_of_nonneg_left hMpow (by positivity)
    _ = (c * (M : ℝ) ^ (-coneMu' p - ε)) * q := by ring
    _ ≤ _ := mul_le_mul hQM hTL hq.le ENNReal.toReal_nonneg

end main

end XA
end GMS
