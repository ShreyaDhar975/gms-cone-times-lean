import GMSConeTimes.XAsympRegStar

/-!
# Lemma `prop-X-asymp'`, eq. `eqn-X-order-asymp'`: the full event `(R'_n)^*(C)`

The dip block at the far end of the window, and the main estimate `X_asymp'_star`. See
`XAsympRegStar.lean` for the route.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction ENNReal

noncomputable section

namespace GMS
namespace XA

/-! ### The target path on negative times -/

lemma hat_disj' (t : ℝ) : hat (-1 / 3) t = 0 ∨ hat (-2 / 3) t = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have p1 : 0 < 1 - 6 * |t - -1 / 3| := by
    by_contra hc; push Not at hc; exact h1 (max_eq_left hc)
  have p2 : 0 < 1 - 6 * |t - -2 / 3| := by
    by_contra hc; push Not at hc; exact h2 (max_eq_left hc)
  have a1 := neg_abs_le (t - -1 / 3)
  have a2 := le_abs_self (t - -2 / 3)
  linarith

/-- `4 max(−t, 0) − a·(hat_{−1/3}, hat_{−2/3})`. -/
def gDip (a : ℝ) : PathT :=
  ⟨fun t => (4 * max (-(t : ℝ)) 0 - a * hat (-1 / 3) t, 4 * max (-(t : ℝ)) 0 - a * hat (-2 / 3) t),
    by
    have h1 := continuous_hat (-1 / 3)
    have h2 := continuous_hat (-2 / 3)
    fun_prop⟩

lemma gDip_apply (a : ℝ) (t : Set.Icc (-1 : ℝ) 1) :
    gDip a t = (4 * max (-(t : ℝ)) 0 - a * hat (-1 / 3) t,
      4 * max (-(t : ℝ)) 0 - a * hat (-2 / 3) t) := rfl

def tm1 : Set.Icc (-1 : ℝ) 1 := ⟨-1 / 3, by norm_num, by norm_num⟩
def tm2 : Set.Icc (-1 : ℝ) 1 := ⟨-2 / 3, by norm_num, by norm_num⟩

/-- Test functional of the negative dip block. -/
def NDipS (A K : ℝ) (γ : PathT) : ℝ := max (NMUn K γ) (max (A + (γ tm1).1) (A + (γ tm2).2))

lemma continuous_NDipS (A K : ℝ) : Continuous (NDipS A K) := by
  have e1 : Continuous fun γ : PathT => γ tm1 := continuous_eval_const _
  have e2 : Continuous fun γ : PathT => γ tm2 := continuous_eval_const _
  exact (continuous_NMUn K).max ((continuous_const.add (continuous_fst.comp e1)).max
    (continuous_const.add (continuous_snd.comp e2)))

/-- The dip block for `(R'_n)^*` on `[1, L]`. -/
def TDipS (θ K A : ℝ) (L : ℕ) : Set Seq :=
  {X | X ∈ SSU θ 1 K L ∧ ∀ b, A * √(L : ℝ) ≤ cB (window X 1 L) b}

lemma depOn_TDipS (θ K A : ℝ) (L : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (TDipS θ K A L) := by
  intro X X' h
  have h1 := depOn_SSU θ 1 K L X X' h
  have h2 := win_agree h (i := 1) le_rfl
  simp only [Nat.cast_one] at h2
  simp only [TDipS, Set.mem_ofPred_eq]
  rw [h2]
  exact and_congr h1 Iff.rfl

/-- A walk dip at a negative time near `−j/L` gives `b`-burgers in `X(1−L, 0)`. -/
lemma dip_burgers {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger)
    (t : Set.Icc (-1 : ℝ) 1) (j : ℕ) (hj : j ≤ L) (hjt : |(t : ℝ) - (-(j : ℝ)) / L| ≤ 1 / L)
    {D : ℝ} (hD : crd b (ZnPath L X 1 t) ≤ -D) :
    D * √(L : ℝ) - 1 ≤ (cB (window X (1 - L) 0) b : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hjm : |(-(j : ℤ))| ≤ L := by simp; exact_mod_cast hj
  set u : Set.Icc (-1 : ℝ) 1 := ⟨((-(j : ℤ) : ℤ) : ℝ) / L, mem_Icc_div hL hjm⟩
  have hlip := PS.Zn_lip hL hX t u
  have hu : ((u : Set.Icc (-1 : ℝ) 1) : ℝ) = (-(j : ℝ)) / L := by simp [u]
  rw [hu] at hlip
  have hcrd : crd b (ZnPath L X 1 u) ≤ crd b (ZnPath L X 1 t) + 1 / √(L : ℝ) := by
    have h1 : |crd b (ZnPath L X 1 u) - crd b (ZnPath L X 1 t)| ≤
        ‖ZnPath L X 1 t - ZnPath L X 1 u‖ := by
      rw [abs_sub_comm]
      cases b
      · simpa [crd] using norm_snd_le (ZnPath L X 1 t - ZnPath L X 1 u)
      · simpa [crd] using norm_fst_le (ZnPath L X 1 t - ZnPath L X 1 u)
    have h2 : √(L : ℝ) * |(t : ℝ) - (-(j : ℝ)) / L| ≤ 1 / √(L : ℝ) := by
      calc √(L : ℝ) * |(t : ℝ) - (-(j : ℝ)) / L| ≤ √(L : ℝ) * (1 / L) :=
            mul_le_mul_of_nonneg_left hjt hs.le
        _ = 1 / √(L : ℝ) := by
          field_simp
          rw [Real.sq_sqrt hL0.le]
    have := (abs_le.1 (h1.trans (hlip.trans h2))).2
    linarith
  -- burgers of the suffix `X(1−j, 0)`
  have hB := cB_ge hX b (1 - (j : ℤ)) j
  rw [show (1 - (j : ℤ)) + j - 1 = 0 by ring, show (1 - (j : ℤ)) - 1 = -(j : ℤ) by ring,
    dB_zero, zero_sub] at hB
  push_cast at hB
  rw [dB_Zn hL hX hjm b] at hB
  have hsuf : cB (window X (1 - (j : ℤ)) 0) b ≤ cB (window X (1 - L) 0) b := by
    have := cB_le_uv (segment X (1 - L) (-(j : ℤ))) (segment X (1 - (j : ℤ)) 0) b
    have hsa := Sheffield.Proved.segment_append X (1 - L) (-(j : ℤ)) 0 (by omega) (by omega)
    rw [show -(j : ℤ) + 1 = 1 - j by ring] at hsa
    rw [← hsa] at this
    exact this
  have hsuf' : (cB (window X (1 - (j : ℤ)) 0) b : ℝ) ≤ cB (window X (1 - L) 0) b := by
    exact_mod_cast hsuf
  have : -(√(L : ℝ) * crd b (ZnPath L X 1 u)) ≥ D * √(L : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hcrd hs.le
    rw [mul_add, mul_one_div_cancel hs.ne'] at this
    nlinarith
  push_cast at this
  linarith

section blocks

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 1600000 in
/-- **The negative dip block has probability bounded below.** -/
theorem blockDipS (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {A : ℝ} (hA : 0 ≤ A) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ L in atTop,
      q ≤ (mu p (TDipS θ (10 * (A + 9) + 11) A L)).toReal := by
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = θ / 4 := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 3 / 2 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = η / 2 := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = A + 4 := ⟨_, rfl⟩
  obtain ⟨C', hCd⟩ : ∃ C' : ℝ, C' = A + 9 := ⟨_, rfl⟩
  rw [show 10 * (A + 9) + 11 = 10 * C' + 11 by rw [hCd]]
  have hη : 0 < η := by rw [hηd]; positivity
  have hκ : (0 : ℝ) < κ := by rw [hκd]; norm_num
  have hr : 0 < r := by rw [hrd]; positivity
  have hη16 : η ≤ 1 / 16 := by rw [hηd]; linarith
  have hC0 : 0 ≤ C' := by linarith
  have ha : 0 ≤ a := by linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg0 : gDip a ⟨0, h0⟩ = 0 := by
    rw [gDip_apply]
    simp only [neg_zero, max_self, mul_zero, zero_sub]
    rw [hat_zero_of (by norm_num [abs_of_pos]), hat_zero_of (by norm_num [abs_of_pos])]
    simp
  set Aset := {ω | dist (Zlimit B p 1 ω) (gDip a) < r}
  have hpos : 0 < P' Aset := Sup P' B hB hind p hp 1 h0 (gDip a) hg0 r hr
  set v := (P' Aset).toReal
  have hv : 0 < v := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hI : v ≤ ∫ ω, Phi (continuous_NDipS (A + 1) C') tNeg η κ (Zlimit B p 1 ω) ∂P' := by
    refine integral_Phi_ge _ tNeg hη hκ B hB p Aset (Eventually.of_forall fun ω hω => ?_)
    have hd : ∀ t, |(Zlimit B p 1 ω t).1 - (gDip a t).1| < r ∧
        |(Zlimit B p 1 ω t).2 - (gDip a t).2| < r := by
      intro t
      have := (ContinuousMap.dist_apply_le_dist t).trans_lt hω
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
      exact this
    have hfb : ∀ t : Set.Icc (-1 : ℝ) 1, |(gDip a t).1| ≤ a + 4 ∧ |(gDip a t).2| ≤ a + 4 := by
      intro t
      rw [gDip_apply]
      have ht1 := t.2.1
      have hm0 : 0 ≤ max (-(t : ℝ)) 0 := le_max_right _ _
      have hm1 : max (-(t : ℝ)) 0 ≤ 1 := max_le (by linarith) zero_le_one
      have := hat_nonneg (-1 / 3) t; have := hat_le_one (-1 / 3) t
      have := hat_nonneg (-2 / 3) t; have := hat_le_one (-2 / 3) t
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
    have hη2 : 0 ≤ η / 2 := by linarith
    refine ⟨max_le (NMUn_le hC0 (NMr_le hη2 fun t => ?_) (fun t => ?_)
      hη2) (max_le ?_ ?_), ?_, ?_⟩
    · have hm0 : 0 ≤ max (-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ)) 0 := le_max_right _ _
      rcases hat_disj' (rhoN t) with h | h
      · left
        have := (abs_lt.1 (hd (rhoN t)).1).1
        rw [gDip_apply, h] at this
        simp only [mul_zero, sub_zero] at this
        linarith
      · right
        have := (abs_lt.1 (hd (rhoN t)).2).1
        rw [gDip_apply, h] at this
        simp only [mul_zero, sub_zero] at this
        linarith
    · obtain ⟨h1, h2⟩ := hd (rhoN t)
      obtain ⟨f1, f2⟩ := hfb (rhoN t)
      have hr1 : r ≤ 1 := by linarith
      refine ⟨?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (Zlimit B p 1 ω (rhoN t)).1 (gDip a (rhoN t)).1
        linarith
      · have := abs_sub_abs_le_abs_sub (Zlimit B p 1 ω (rhoN t)).2 (gDip a (rhoN t)).2
        linarith
    · have := (abs_lt.1 (hd tm1).1).2
      rw [gDip_apply] at this
      have hh : hat (-1 / 3) ((tm1 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := by
        simp [hat, tm1]
      have e : ((tm1 : Set.Icc (-1 : ℝ) 1) : ℝ) = -1 / 3 := rfl
      rw [hh, e, max_eq_left (by norm_num : (0 : ℝ) ≤ -(-1 / 3))] at this
      linarith
    · have := (abs_lt.1 (hd tm2).2).2
      rw [gDip_apply] at this
      have hh : hat (-2 / 3) ((tm2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := by
        simp [hat, tm2]
      have e : ((tm2 : Set.Icc (-1 : ℝ) 1) : ℝ) = -2 / 3 := rfl
      rw [hh, e, max_eq_left (by norm_num : (0 : ℝ) ≤ -(-2 / 3))] at this
      linarith
    · have := (abs_lt.1 (hd tNeg).1).1
      rw [gDip_apply] at this
      have e1 : ((tNeg : Set.Icc (-1 : ℝ) 1) : ℝ) = -1 := rfl
      rw [e1, hat_zero_of (c := -1 / 3) (t := -1) (by norm_num [abs_of_neg]),
        max_eq_left (by norm_num : (0 : ℝ) ≤ -(-1))] at this
      linarith
    · have := (abs_lt.1 (hd tNeg).2).1
      rw [gDip_apply] at this
      have e1 : ((tNeg : Set.Icc (-1 : ℝ) 1) : ℝ) = -1 := rfl
      rw [e1, hat_zero_of (c := -2 / 3) (t := -1) (by norm_num [abs_of_neg]),
        max_eq_left (by norm_num : (0 : ℝ) ≤ -(-1))] at this
      linarith
  have hev := block_of_limit_bad p B hB hind (continuous_NDipS (A + 1) C') tNeg
    (fun L => {X | (fun n => X (n + -(L : ℤ))) ∈ TDipS θ (10 * C' + 11) A L}) (BadS η)
    (fun L => (RW.mp_translate p (-(L : ℤ))).measurable (depOn_TDipS θ _ A L).measurableSet)
    (measurableSet_BadS η) (tendsto_badS Shi Shi2 B hB hind p hp0 hp hη) ?_ hv hI
  · refine ⟨v / 2, by linarith, ?_⟩
    filter_upwards [hev] with L hL
    rwa [measure_shift_neg p _ (depOn_TDipS θ _ A L).measurableSet] at hL
  · obtain ⟨L₁, hL₁⟩ := exists_nat_gt (36 / θ ^ 2)
    filter_upwards [eventually_ge_atTop (max 4 L₁)] with L hLm
    have hL : 1 ≤ L := le_trans (by norm_num) ((le_max_left _ _).trans hLm)
    filter_upwards [ae_noflex p] with X hX hΦ hbad
    rw [Phi_apply] at hΦ
    obtain ⟨hNU, hκb⟩ := PhiF_pos_crd hη hκ hΦ
    have hNU1 : NMUn C' (ZnPath L X 1) < η := lt_of_le_of_lt (le_max_left _ _) hNU
    have hq1 : A + 1 + (ZnPath L X 1 tm1).1 < η :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hNU
    have hq2 : A + 1 + (ZnPath L X 1 tm2).2 < η :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hNU
    obtain ⟨hN, hsup⟩ := NMUn_lt hNU1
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
    have hbad' : ∀ j : ℕ, 1 ≤ j → j ≤ L → (cF (window X (1 - (j : ℤ)) 0) : ℝ) < η * √(L : ℝ) := by
      intro j hj1 hjL
      by_contra hc'
      push Not at hc'
      exact hbad (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hj1, hjL⟩)) hc')
    have hκ' : θ * √(2 * L) ≤ √(L : ℝ) * (κ - η) := by
      have := sqrt_two_le hθ hL0.le 2 (by norm_num) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right hθ4 hsL
      have h2 := mul_le_mul_of_nonneg_right hη16 hsL
      rw [hκd]
      nlinarith
    refine ⟨neg_block_incl hL hX hθ hη (by linarith) hC0 hN hsup hκb hbad' hbig hκ', fun b => ?_⟩
    rw [win_neg1]
    have key : ∀ (q : ℝ) (tq : Set.Icc (-1 : ℝ) 1), (tq : ℝ) = -q → 0 ≤ q → q ≤ 1 →
        crd b (ZnPath L X 1 tq) ≤ -(A + 1 - η) → A * √L ≤ cB (window X (1 - L) 0) b := by
      intro q tq htq hq0 hq1 hcrd
      obtain ⟨hjL, hjt⟩ := floor_third hL q hq0 hq1
      set j := ⌊q * L⌋₊
      have h := dip_burgers hL hX b tq j hjL (by
        rw [htq, show -q - -(j : ℝ) / L = -(q - (j : ℝ) / L) by ring, abs_neg]; exact hjt) hcrd
      have h16 := mul_le_mul_of_nonneg_right hη16 hsL
      have : (1 - η) * √L ≥ 1 := by linarith
      linarith
    cases b
    · exact key (2 / 3) tm2 (by simp [tm2]; ring) (by norm_num) (by norm_num) (by
        change (ZnPath L X 1 tm2).2 ≤ _; linarith)
    · exact key (1 / 3) tm1 (by simp [tm1]; ring) (by norm_num) (by norm_num) (by
        change (ZnPath L X 1 tm1).1 ≤ _; linarith)

end blocks

/-! ### The event `(R'_n)^*(C)` -/

/-- `(R'_n)^*(C)` moved to the window `X(1,n)`: every suffix `X(i,n)` has an `H`/`C` order,
`X(1,n)` has at least `C⁻¹ n^{1/2}` burgers of each type and at most `C n^{1/2}` burgers, and
`|X(1,n)| ≤ C n^{1/2}`. -/
def RCSpos (C : ℝ) (n : ℕ) : Set Seq :=
  {X | (∀ i : ℕ, 1 ≤ i → i ≤ n → 0 < cO (window X i n) .H + cO (window X i n) .C) ∧
    (∀ b, C⁻¹ * √(n : ℝ) ≤ cB (window X 1 n) b) ∧
    ((window X 1 n).burgers.length : ℝ) ≤ C * √(n : ℝ) ∧
    (lenR (window X 1 n) : ℝ) ≤ C * √(n : ℝ)}

/-- **The event `(R'_n)^*(C)`** of Lemma `prop-X-asymp'`. -/
def RCS (C : ℝ) (n : ℕ) : Set Seq :=
  {X | (∀ j : ℕ, 1 ≤ j → j ≤ n →
      0 < cO (window X (-(j : ℤ)) (-1)) .H + cO (window X (-(j : ℤ)) (-1)) .C) ∧
    (∀ b, C⁻¹ * √(n : ℝ) ≤ cB (window X (-(n : ℤ)) (-1)) b) ∧
    ((window X (-(n : ℤ)) (-1)).burgers.length : ℝ) ≤ C * √(n : ℝ) ∧
    (lenR (window X (-(n : ℤ)) (-1)) : ℝ) ≤ C * √(n : ℝ)}

lemma depOn_RCSpos (C : ℝ) (n : ℕ) :
    Sheffield.Proved.IS.DepOn (Finset.Icc 1 (n : ℤ)) (RCSpos C n) := by
  intro X X' h
  have h2 := win_agree h (i := 1) le_rfl
  simp only [Nat.cast_one] at h2
  simp only [RCSpos, Set.mem_ofPred_eq]
  rw [h2]
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => imp_congr_right fun _ => ?_)
    Iff.rfl
  rw [win_agree h hi]

lemma measure_RCS (p : unitInterval) (C : ℝ) (n : ℕ) : mu p (RCS C n) = mu p (RCSpos C n) := by
  have hm := (depOn_RCSpos C n).measurableSet
  rw [← (RW.mp_translate p (-(n : ℤ) - 1)).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext X
  simp only [Set.mem_preimage, RCS, RCSpos, Set.mem_ofPred_eq, window_translate]
  have e1 : (n : ℤ) + (-(n : ℤ) - 1) = -1 := by ring
  have e2 : (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) := by ring
  rw [e1, e2]
  refine and_congr ⟨fun h i hi1 hin => ?_, fun h j hj1 hjn => ?_⟩ Iff.rfl
  · have := h (n + 1 - i) (by omega) (by omega)
    rwa [show -((n + 1 - i : ℕ) : ℤ) = (i : ℤ) + (-(n : ℤ) - 1) by
      push_cast [Nat.cast_sub (show i ≤ n + 1 by omega)]; ring] at this
  · have := h (n + 1 - j) (by omega) (by omega)
    rwa [show ((n + 1 - j : ℕ) : ℤ) + (-(n : ℤ) - 1) = -(j : ℤ) by
      push_cast [Nat.cast_sub (show j ≤ n + 1 by omega)]; ring] at this

section main

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-X-asymp'`, eq. `eqn-X-order-asymp'`**, with all three conditions of
`(R'_n)^*(C)`, conditional on Shimura's results and the support theorem for `Z`: there is `C₀` such
that for every `C ≥ C₀` and `ε > 0`, `P((R'_n)^*(C)) ≥ c n^{−μ'−ε}` for all large `n`. -/
theorem X_asymp'_star (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-coneMu' p - ε) ≤ (mu p (RCS C n)).toReal := by
  obtain ⟨θ, hθ, hθ4, K, hK, hQ⟩ := X_asymp'_QS Shi Shi2 B hB hind p hp0 hp
  set A := 2 * (2 * K) + 1
  have hA : 0 ≤ A := by positivity
  set KD := 10 * (A + 9) + 11
  obtain ⟨q, hq, hT⟩ := blockDipS Shi Shi2 Sup B hB hind p hp0 hp hθ hθ4 hA
  have hKD : 0 ≤ KD := by positivity
  refine ⟨2 * K + KD + 2, by positivity, fun C hC ε hε => ?_⟩
  obtain ⟨c, hc, hQc⟩ := hQ ε hε
  obtain ⟨L₀, hLL₀⟩ := eventually_atTop.1 hT
  refine ⟨c * q, mul_pos hc hq, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * L₀ + 2)] with n hn
  rw [measure_RCS]
  set M := n / 2
  set L := n - M
  have hM1 : 1 ≤ M := by omega
  have hML : M ≤ L := by omega
  have hLM : L ≤ 2 * M := by omega
  have hnL : n = L + M := by omega
  have hL₀ : L₀ ≤ L := by omega
  have hMn : M ≤ n := by omega
  have hTL := hLL₀ L hL₀
  have hQM := hQc M hM1
  have hC2 : 2 ≤ C := by linarith
  have hprob : (mu p (TDipS θ KD A L ∩ {X | (fun k => X (k + L)) ∈ QSU θ (2 * K) M})).toReal ≤
      (mu p (RCSpos C n)).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)
    obtain ⟨h1, h2⟩ := hX
    have hQS := stepS_incl (δ := 1) hθ.le hnL (by
      have : (L : ℝ) ≤ 2 * M := by exact_mod_cast hLM
      linarith) (by
      have : (n : ℝ) = L + M := by exact_mod_cast hnL
      have : (M : ℝ) ≤ L := by exact_mod_cast hML
      linarith) X h1.1.1 h2.1
    have hMr : (M : ℝ) ≤ L := by exact_mod_cast hML
    have hsM : √(M : ℝ) ≤ √(L : ℝ) := Real.sqrt_le_sqrt hMr
    have hsLn : √(L : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ n by omega))
    have hsMn : √(M : ℝ) ≤ √(n : ℝ) := hsM.trans hsLn
    have hsn2 : √(n : ℝ) ≤ 2 * √(L : ℝ) := by
      have hn2 : (n : ℝ) ≤ 2 * L := by
        have : (n : ℝ) = L + M := by exact_mod_cast hnL
        linarith
      calc √(n : ℝ) ≤ √(2 * L) := Real.sqrt_le_sqrt hn2
        _ ≤ 2 * √(L : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]
          have : √(2 : ℝ) ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg (L : ℝ)]
    have hseg := seg_split X (show L ≤ n by omega)
    have hwin : window X 1 n = reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) n) := by
      unfold window; rw [hseg]
    have htail : window (fun k => X (k + L)) 1 M = reduce (segment X ((L : ℤ) + 1) n) := by
      rw [win_shift X hnL]; rfl
    have hpre : window X 1 L = reduce (segment X 1 L) := rfl
    have hlenP : (lenR (window X 1 L) : ℝ) ≤ KD * √(L : ℝ) := h1.1.2
    have hlenT : (lenR (window (fun k => X (k + L)) 1 M) : ℝ) ≤ 2 * K * √(M : ℝ) := h2.2
    rw [htail] at hlenT
    rw [hpre] at hlenP
    have hlen : (lenR (window X 1 n) : ℝ) ≤ C * √(n : ℝ) := by
      have hl := lenR_uv (segment X 1 L) (segment X ((L : ℤ) + 1) n)
      rw [hwin]
      have hl' : (lenR (reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) n)) : ℝ) ≤
          lenR (reduce (segment X 1 L)) + lenR (reduce (segment X ((L : ℤ) + 1) n)) := by
        exact_mod_cast hl
      have hK0 : 0 ≤ K := by linarith
      have e1 : 2 * K * √(M : ℝ) ≤ 2 * K * √(n : ℝ) := mul_le_mul_of_nonneg_left hsMn (by positivity)
      have e2 : KD * √(L : ℝ) ≤ KD * √(n : ℝ) := mul_le_mul_of_nonneg_left hsLn hKD
      have e3 : (2 * K + KD) * √(n : ℝ) ≤ C * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      nlinarith
    refine ⟨hQS.1, fun b => ?_, ?_, hlen⟩
    · have h3 := cB_uv_ge (segment X 1 L) (segment X ((L : ℤ) + 1) n) b
      have h4 : (reduce (segment X ((L : ℤ) + 1) n)).orders.length ≤
          lenR (reduce (segment X ((L : ℤ) + 1) n)) := by unfold lenR; omega
      have h5 := h1.2 b
      rw [hpre] at h5
      rw [hwin]
      have h3' : (cB (reduce (segment X 1 L)) b : ℝ) ≤
          cB (reduce (segment X 1 L ++ segment X ((L : ℤ) + 1) n)) b +
            (reduce (segment X ((L : ℤ) + 1) n)).orders.length := by exact_mod_cast h3
      have h4' : ((reduce (segment X ((L : ℤ) + 1) n)).orders.length : ℝ) ≤
          lenR (reduce (segment X ((L : ℤ) + 1) n)) := by exact_mod_cast h4
      have hCinv : C⁻¹ * √(n : ℝ) ≤ √(n : ℝ) / 2 := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hC2
      have hK0 : 0 ≤ K := by linarith
      have : 2 * K * √(M : ℝ) ≤ 2 * K * √(L : ℝ) := mul_le_mul_of_nonneg_left hsM (by positivity)
      simp only [A] at h5
      nlinarith
    · have : ((window X 1 n).burgers.length : ℝ) ≤ lenR (window X 1 n) := by
        unfold lenR; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (window X 1 n).orders.length)]
      linarith
  rw [measure_block_inter p (depOn_TDipS θ KD A L) (depOn_QSU θ (2 * K) M)] at hprob
  refine le_trans ?_ hprob
  have hMpow : (n : ℝ) ^ (-coneMu' p - ε) ≤ (M : ℝ) ^ (-coneMu' p - ε) := by
    have hμ : 0 ≤ coneMu' p := coneMu'_nonneg
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hM1) (by exact_mod_cast hMn)
      (by linarith)
  calc c * q * (n : ℝ) ^ (-coneMu' p - ε) ≤ c * q * (M : ℝ) ^ (-coneMu' p - ε) :=
        mul_le_mul_of_nonneg_left hMpow (by positivity)
    _ = q * (c * (M : ℝ) ^ (-coneMu' p - ε)) := by ring
    _ ≤ _ := mul_le_mul hTL hQM (by positivity) ENNReal.toReal_nonneg

end main

end XA
end GMS
