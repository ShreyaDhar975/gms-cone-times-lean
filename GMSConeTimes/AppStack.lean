import GMSConeTimes.AppRegSub

/-!
# Appendix A: forward windows and Brownian motion started inside the quadrant

The window `X(1, L)`, read forward, is the walk `D` on `[0, L]`, i.e. the path `Zᴸ` on `[0, 1]`;
reflected in time (`refl γ = γ ∘ (t ↦ −t)`) it becomes a path on `[−1, 0]`, and its limit there is
the negative-time half of `Z(Bs B)` (`XA.Zlimit_neg`). For a starting point `w`:

* `LowWB L a δ`: `cO_b + cF ≤ a_b √L` and `δ √L ≤ cB_b + a_b √L − cO_b − cF` (what a future word
  must satisfy so that a past `X(1,m)` with `a_b √L` burgers of type `b` keeps `X(1,n)` order-free
  with `δ √L` burgers left, `XA.compB`, `XA.foldC`);
* `UpWB L a`: `cO_b ≤ a_b √L` (necessary, `AO.noOrd_uv`).

Transfers `T1B`, `T2B` compare them with `Klow w δ κ`, `K2 w` under the law of `Z(Bs B)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace AO

open XA FS KR PS Sheffield.Proved.IS

/-! ### The forward Lindley bound -/

theorem lindleyO (b : Burger) (w : List Sym) (hw : Sym.flex ∉ w) (a : ℤ) (ha : 0 ≤ a)
    (h : ∀ k ≤ w.length, -((w.take k).map (val b)).sum ≤ a) : (cO (reduce w) b : ℤ) ≤ a := by
  induction w using List.reverseRecOn with
  | nil => simp [cO, reduce, Reduced.empty]; exact ha
  | append_singleton w x ih =>
    have hx : x ≠ .flex := fun hx => hw (by simp [hx])
    have hw' : Sym.flex ∉ w := fun hm => hw (List.mem_append_left _ hm)
    have ih' := ih hw' fun k hk => by
      have := h k (by simp; omega)
      rwa [List.take_append_of_le_length hk] at this
    have hred : reduce (w ++ [x]) = Reduced.step (reduce w) x := by
      simp [reduce, List.foldl_append]
    rw [hred]
    have hsum := cB_sub_cO b w hw'
    have hfull := h (w.length + 1) (by simp)
    rw [List.take_of_length_le (by simp), List.map_append, List.sum_append] at hfull
    rcases x with c | c | _
    · simpa [Reduced.step, cO] using ih'
    · show (cO ((reduce w).fill (.ord c)) b : ℤ) ≤ a
      rcases XA.fill_cases (reduce w) (.ord c) with ⟨y, -, hord, -⟩ | ⟨h0, hord, -⟩
      · have : cO ((reduce w).fill (.ord c)) b = cO (reduce w) b := by simp only [cO, hord]
        rw [this]; exact ih'
      · by_cases hcb : c = b
        · subst hcb
          have hcB0 : cB (reduce w) c = 0 := h0 c ((fills_ord c c).2 rfl)
          have hcO : cO ((reduce w).fill (.ord c)) c = cO (reduce w) c + 1 := by
            simp only [cO, hord, List.count_append, List.count_singleton', ite_true]
          rw [hcO]
          simp only [List.map_singleton, List.sum_singleton, val_order, ite_true] at hfull
          rw [hcB0] at hsum
          push_cast at hsum ⊢
          linarith
        · have : cO ((reduce w).fill (.ord c)) b = cO (reduce w) b := by
            simp only [cO, hord, List.count_append, List.count_singleton']
            rw [if_neg (by intro h; exact hcb (Demand.ord.inj h))]; simp
          rw [this]; exact ih'
    · exact absurd rfl hx

/-- If `−D_b(k) ≤ c` for `k ∈ [0, L]`, the window `X(1, L)` has at most `c` orders of type `b`. -/
theorem cO_le_of_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (L : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ L → -(dB X b k : ℝ) ≤ c) : (cO (window X 1 L) b : ℝ) ≤ c := by
  have h1 := cO_window_le_Y X 1 L b
  have hfl := flex_not_mem_seg X hX 1 (1 + L - 1)
  rw [show (1 : ℤ) + L - 1 = L by ring] at hfl
  have hl := lindleyO b _ hfl ⌊c⌋ (Int.floor_nonneg.2 hc) (fun k hk => by
    have hlen := length_seg (Y X) 1 L
    rw [show (1 : ℤ) + L - 1 = L by ring] at hlen
    rw [hlen] at hk
    have := sum_take_seg X b 1 L k hk
    rw [show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) + k - 1 = k by ring,
      show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero] at this
    rw [this]
    exact Int.le_floor.2 (by push_cast; exact h k (by omega) (by exact_mod_cast hk)))
  calc (cO (window X 1 L) b : ℝ) ≤ (cO (reduce (segment (Y X) 1 L)) b : ℝ) := by exact_mod_cast h1
    _ = ((cO (reduce (segment (Y X) 1 L)) b : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊c⌋ : ℝ) := by exact_mod_cast hl
    _ ≤ c := Int.floor_le c

/-- `cB_b − cO_b ≥ D_b(L)` for the window `X(1, L)`. -/
theorem cB_sub_cO_ge {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (L : ℕ) :
    (dB X b L : ℝ) ≤ (cB (window X 1 L) b : ℝ) - cO (window X 1 L) b := by
  have h1 := cO_window_le_Y X 1 L b
  have h2 := cB_window_Y X 1 L b
  have hfl := flex_not_mem_seg X hX 1 (1 + L - 1)
  rw [show (1 : ℤ) + L - 1 = L by ring] at hfl
  have h3 := cB_sub_cO b _ hfl
  have h4 := sum_seg X b 1 L
  rw [show (1 : ℤ) + L - 1 = L by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero] at h4
  rw [h4] at h3
  have h1' : (cO (window X 1 L) b : ℤ) ≤ cO (reduce (segment (Y X) 1 L)) b := by exact_mod_cast h1
  have : (dB X b L : ℤ) ≤ (cB (window X 1 L) b : ℤ) - cO (window X 1 L) b := by rw [h2]; linarith
  exact_mod_cast this

/-! ### Reflection -/

def reflP : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t => ⟨-(t : ℝ), neg_mem⟩, (continuous_subtype_val.neg).subtype_mk _⟩

def refl (γ : PathT) : PathT := γ.comp reflP

lemma continuous_refl : Continuous refl := ContinuousMap.continuous_precomp reflP

lemma refl_apply (γ : PathT) (t : Set.Icc (-1 : ℝ) 1) : refl γ t = γ ⟨-(t : ℝ), neg_mem⟩ := rfl

/-- Test functions of negative times only. -/
def NegOnly (Φ : PathT →ᵇ ℝ) : Prop := ∀ γ γ', (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → γ t = γ' t) →
  Φ γ = Φ γ'

lemma Nc_congr {b : Burger} {c : ℝ} {γ γ' : PathT}
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → γ t = γ' t) : Nc b c γ = Nc b c γ' := by
  have : γ.comp rhoN = γ'.comp rhoN := by
    ext1 t; exact h (rhoN t) (by rw [coe_rhoN]; exact min_le_right _ _)
  unfold Nc; rw [this]

lemma eN_congr {w : ℝ × ℝ} {γ γ' : PathT}
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → γ t = γ' t) : eN w γ = eN w γ' := by
  unfold eN; rw [h tNeg (by simp [tNeg])]

lemma N2_congr {w : ℝ × ℝ} {γ γ' : PathT}
    (h : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → γ t = γ' t) : PS.N2 w γ = PS.N2 w γ' := by
  unfold PS.N2; rw [Nc_congr h, Nc_congr h]

lemma negOnly_PhiLow (w : ℝ × ℝ) (δ κ : ℝ) : NegOnly (PhiLow w δ κ) := fun γ γ' h => by
  rw [PhiLow_apply, PhiLow_apply, N2_congr h, eN_congr h]

lemma negOnly_PhiUp (w : ℝ × ℝ) (κ : ℝ) : NegOnly (PhiUp w κ) := fun γ γ' h => by
  rw [PhiUp_apply, PhiUp_apply, N2_congr h]

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The positive-time half of `Z(B)`, reflected, is the negative-time half of `Z(Bs B)`. -/
lemma ae_refl_Zlimit (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) : ∀ᵐ ω ∂P', ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
      refl (Zlimit B p 1 ω) t = Zlimit (Bs B) p 1 ω t := by
  have h := Zlimit_neg (Bs B) (hB_s hB) p
  rw [Bs_Bs] at h
  filter_upwards [h] with ω hω t ht
  rw [refl_apply]
  have := hω ⟨-(t : ℝ), neg_mem⟩ (by show (0 : ℝ) ≤ -(t : ℝ); linarith)
  have e : (⟨-((⟨-(t : ℝ), neg_mem⟩ : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ : Set.Icc (-1 : ℝ) 1) = t :=
    Subtype.ext (by simp)
  rw [e] at this
  exact this.symm

/-- The reflected test function. -/
def reflT (Φ : PathT →ᵇ ℝ) : PathT →ᵇ ℝ := Φ.compContinuous ⟨refl, continuous_refl⟩

lemma reflT_apply (Φ : PathT →ᵇ ℝ) (γ : PathT) : reflT Φ γ = Φ (refl γ) := rfl

lemma integral_reflT (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) {Φ : PathT →ᵇ ℝ} (hΦ : NegOnly Φ) :
    ∫ ω, reflT Φ (Zlimit B p 1 ω) ∂P' = ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' := by
  refine integral_congr_ae ?_
  filter_upwards [ae_refl_Zlimit B hB p] with ω hω
  exact hΦ _ _ hω

/-! ### Discrete events -/

def LowWB (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : Set Seq :=
  {X | ∀ b, (cO (window X 1 L) b : ℝ) + cF (window X 1 L) ≤ crd b a * √(L : ℝ) ∧
    δ * √(L : ℝ) ≤ (cB (window X 1 L) b : ℝ) + crd b a * √(L : ℝ) - cO (window X 1 L) b -
      cF (window X 1 L)}

def UpWB (L : ℕ) (a : ℝ × ℝ) : Set Seq :=
  {X | ∀ b, (cO (window X 1 L) b : ℝ) ≤ crd b a * √(L : ℝ)}

lemma measurableSet_LowWB (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : MeasurableSet (LowWB L a δ) :=
  (depOn_window (a := 1) (b := (L : ℤ)) (fun r => ∀ b, (cO r b : ℝ) + cF r ≤ crd b a * √(L : ℝ) ∧
    δ * √(L : ℝ) ≤ (cB r b : ℝ) + crd b a * √(L : ℝ) - cO r b - cF r)).measurableSet

lemma measurableSet_UpWB (L : ℕ) (a : ℝ × ℝ) : MeasurableSet (UpWB L a) :=
  (depOn_window (a := 1) (b := (L : ℤ))
    (fun r => ∀ b, (cO r b : ℝ) ≤ crd b a * √(L : ℝ))).measurableSet

lemma LowWB_mono {L : ℕ} {a a' : ℝ × ℝ} {δ : ℝ} (h : ∀ b, crd b a ≤ crd b a') :
    LowWB L a δ ⊆ LowWB L a' δ := fun X hX b => by
  have hs := Real.sqrt_nonneg (L : ℝ)
  have h1 := mul_le_mul_of_nonneg_right (h b) hs
  exact ⟨(hX b).1.trans h1, (hX b).2.trans (by linarith)⟩

lemma UpWB_mono {L : ℕ} {a a' : ℝ × ℝ} (h : ∀ b, crd b a ≤ crd b a') : UpWB L a ⊆ UpWB L a' :=
  fun X hX b => (hX b).trans (mul_le_mul_of_nonneg_right (h b) (Real.sqrt_nonneg _))

lemma LowWB_sub_UpWB (L : ℕ) (a : ℝ × ℝ) (δ : ℝ) : LowWB L a δ ⊆ UpWB L a := fun X hX b => by
  have := (hX b).1
  have : (0 : ℝ) ≤ cF (window X 1 L) := Nat.cast_nonneg _
  linarith [(hX b).1]

/-! ### Discrete-to-path bounds -/

lemma refl_Zn_pos {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) {j : ℤ}
    (hj0 : 0 ≤ j) (hjL : j ≤ L) :
    ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 ∧
      (dB X b j : ℝ) = √(L : ℝ) * crd b (refl (ZnPath L X 1) t) := by
  have hm : |j| ≤ L := by rw [abs_le]; omega
  refine ⟨⟨-((j : ℝ) / L), by have := mem_Icc_div hL hm; constructor <;> linarith [this.1, this.2]⟩,
    ?_, ?_⟩
  · show -((j : ℝ) / L) ≤ 0
    have : (0 : ℝ) ≤ (j : ℝ) / L := div_nonneg (by exact_mod_cast hj0) (Nat.cast_nonneg _)
    linarith
  · rw [refl_apply, dB_Zn hL hX hm b]
    congr 3
    apply Subtype.ext; simp

lemma refl_Zn_tNeg {L : ℕ} (hL : 1 ≤ L) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) :
    (dB X b L : ℝ) = √(L : ℝ) * crd b (refl (ZnPath L X 1) tNeg) := by
  have hm : |((L : ℕ) : ℤ)| ≤ L := by rw [abs_of_nonneg (by positivity)]
  rw [refl_apply, dB_Zn hL hX hm b]
  congr 3
  have : (0 : ℝ) < L := by exact_mod_cast hL
  apply Subtype.ext; simp [tNeg, this.ne']

lemma measurable_ZnPath1 (L : ℕ) : Measurable fun X : Seq => ZnPath L X 1 :=
  (ContinuousMap.continuous_postcomp LmapC).measurable.comp
    (Sheffield.Proved.BM.measurable_rescaledPath _ 1)

/-! ### Transfers -/

variable {p : unitInterval}

/-- **Lower transfer** (forward windows). -/
theorem T1B (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) (δ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (nuZ P' (Bs B) p (Klow w δ κ)).toReal - η ≤
      (mu p (LowWB L (w + kk (2 * κ)) δ)).toReal := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set Φ := PhiLow w δ κ
  have hlim := burger_limit p 1 one_pos P' B hB hind (reflT Φ)
  rw [integral_reflT B hB p (negOnly_PhiLow w δ κ)] at hlim
  set Bad : ℕ → Set Seq := fun L => {X | κ * √(L : ℝ) ≤ (cF (window X 1 L) : ℝ)}
  have hBadm : ∀ L, MeasurableSet (Bad L) := fun L =>
    (depOn_window (a := 1) (b := (L : ℤ)) (fun r => κ * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet
  have hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0) := by
    have := tendsto_bad hp hκ (fun _ : ℕ => (1 : ℤ))
    refine this.congr fun L => ?_
    simp only [Bad, show (1 : ℤ) + L - 1 = L by ring]
  have hI : (nuZ P' (Bs B) p (Klow w δ κ)).toReal ≤ ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' := by
    have := integral_ge_closed (Bs B) (hB_s hB) p Φ (fun γ => mkT_nonneg _ _ γ) (Klow w δ κ)
      (isClosed_Klow w δ κ) (fun γ hγ => PhiLow_one hκ hγ.1 hγ.2)
    rwa [nuZ_apply (Bs B) (hB_s hB) (isClosed_Klow w δ κ).measurableSet]
  have hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < reflT Φ (ZnPath L X 1) → X ∉ Bad L →
      X ∈ LowWB L (w + kk (2 * κ)) δ := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_noflex p] with X hX hΦ hBad
    rw [reflT_apply] at hΦ
    obtain ⟨hN, he⟩ := PhiLow_pos hκ hΦ
    have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
    have hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ) := by
      simp only [Bad, Set.mem_ofPred_eq, not_le] at hBad; exact hBad
    intro b
    rw [crd_add_kk]
    have hj : ∀ j : ℤ, 0 ≤ j → j ≤ L → -(dB X b j : ℝ) ≤ (crd b w + κ) * √(L : ℝ) := by
      intro j hj1 hj2
      obtain ⟨t, ht, hdt⟩ := refl_Zn_pos hL hX b hj1 hj2
      have := N2_lt hN b t ht
      rw [hdt]
      nlinarith
    have hc : 0 ≤ (crd b w + κ) * √(L : ℝ) := by
      have := hj 0 le_rfl (by omega)
      simpa [dB_zero] using this
    have hO := cO_le_of_walk hX b L _ hc hj
    refine ⟨by nlinarith, ?_⟩
    have h1 := cB_sub_cO_ge hX b L
    rw [refl_Zn_tNeg hL hX b] at h1
    have h2 := eN_gt he b
    have h3 : √(L : ℝ) * (δ + κ) < √(L : ℝ) * (crd b w + crd b (refl (ZnPath L X 1) tNeg)) :=
      mul_lt_mul_of_pos_left h2 hsL
    nlinarith
  have := eventually_lower_bad (p := p) (reflT Φ) (fun γ => by rw [reflT_apply]; exact mkT_nonneg _ _ _)
    (fun γ => by rw [reflT_apply]; exact mkT_le_one _ _ _) (fun L => LowWB L (w + kk (2 * κ)) δ) Bad
    (fun L => measurableSet_LowWB L _ δ) hBadm hincl hBad0 hlim hη
  filter_upwards [this] with L hL
  linarith

/-- **Upper transfer** (forward windows). -/
theorem T2B (hp : (p : ℝ) < 1 / 2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (w : ℝ × ℝ) {κ : ℝ}
    (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, (mu p (UpWB L w)).toReal ≤
      (nuZ P' (Bs B) p (K2 (w + kk (2 * κ)))).toReal + η := by
  have := nuZ_prob (p := p) (Bs B) (hB_s hB)
  set Φ := PhiUp (w + kk κ) κ
  have hlim := burger_limit p 1 one_pos P' B hB hind (reflT Φ)
  rw [integral_reflT B hB p (negOnly_PhiUp _ κ)] at hlim
  have hI : ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' ≤ (nuZ P' (Bs B) p (K2 (w + kk (2 * κ)))).toReal := by
    rw [integral_nuZ (Bs B) (hB_s hB)]
    refine PS.integral_le_closed _ Φ (fun γ => mkT_le_one _ _ γ) _ (isClosed_K2 _) (fun γ hγ => ?_)
      (fun γ => mkT_nonneg _ _ γ)
    have hN := PhiUp_pos hκ hγ
    refine mem_K2.2 fun t ht b => ?_
    have := N2_lt hN b t ht
    rw [crd_add_kk] at this ⊢; linarith
  set Bad : ℕ → Set Seq := fun L => {X | κ * √(L : ℝ) ≤ (cF (window X 1 L) : ℝ)}
  have hBadm : ∀ L, MeasurableSet (Bad L) := fun L =>
    (depOn_window (a := 1) (b := (L : ℤ)) (fun r => κ * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet
  have hBad0 : Tendsto (fun L => (mu p (Bad L)).toReal) atTop (𝓝 0) := by
    have := tendsto_bad hp hκ (fun _ : ℕ => (1 : ℤ))
    refine this.congr fun L => ?_
    simp only [Bad, show (1 : ℤ) + L - 1 = L by ring]
  -- `P(UpWB \ Bad) ≤ E Φ(refl Zᴸ)`
  have hle : ∀ L, 1 ≤ L → (mu p (UpWB L w)).toReal ≤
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
    have hU := measurableSet_UpWB L w
    rw [← measureReal_def, ← integral_indicator_one hU, ← measureReal_def,
      ← integral_indicator_one (hBadm L), ← integral_add hint hi2]
    refine integral_mono_ae ((integrable_const (μ := mu p) (1 : ℝ)).indicator hU) (hint.add hi2) ?_
    filter_upwards [ae_noflex p] with X hX
    by_cases hXU : X ∈ UpWB L w
    · rw [Set.indicator_of_mem hXU, Pi.one_apply]
      by_cases hB' : X ∈ Bad L
      · rw [Set.indicator_of_mem hB', Pi.one_apply]
        have : 0 ≤ Φ (refl (ZnPath L X 1)) := mkT_nonneg _ _ _
        simp only [reflT_apply]; linarith
      · rw [Set.indicator_of_notMem hB', add_zero, reflT_apply]
        have hF : (cF (window X 1 L) : ℝ) < κ * √(L : ℝ) := by
          simp only [Bad, Set.mem_ofPred_eq, not_le] at hB'; exact hB'
        have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
        refine le_of_eq (PhiUp_one hκ (N2_le_zero fun t ht b => ?_)).symm
        rw [crd_add_kk, refl_apply]
        have ht' : (0 : ℝ) ≤ -(t : ℝ) := by linarith
        have hwalk : ∀ j : ℤ, 0 ≤ j → j ≤ L → -((crd b w + κ) * √(L : ℝ)) ≤ dB X b j := by
          intro j hj0 hjL
          have h1 := neg_dB_le hX b hj0 hjL (m := L)
          have h2 := hXU b
          nlinarith
        have := crd_Zn_ge hL hX b hwalk ⟨-(t : ℝ), neg_mem⟩ ht'
        rw [show -((crd b w + κ) * √(L : ℝ)) / √(L : ℝ) = -(crd b w + κ) by field_simp] at this
        linarith
    · rw [Set.indicator_of_notMem hXU, reflT_apply]
      exact add_nonneg (mkT_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) X)
  have h1 : ∀ᶠ L in atTop, ∫ X, reflT Φ (ZnPath L X 1) ∂(mu p) < ∫ ω, Φ (Zlimit (Bs B) p 1 ω) ∂P' + η / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ L in atTop, (mu p (Bad L)).toReal < η / 2 :=
    hBad0.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L hL1 hL2 hL3
  linarith [hle L hL3]

end AO
end GMS
