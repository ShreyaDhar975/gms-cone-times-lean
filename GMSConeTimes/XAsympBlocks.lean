import GMSConeTimes.XAsympWalk

/-!
# Block estimates for Lemmas `prop-X-asymp` and `prop-X-asymp'`

For a block of `L` letters and a small parameter `δ`, the block events are (with a constant
`θ = 1/(6C)` independent of `δ`):

* `fA` (for `R_n`): at most `θ (δL/2)^{1/2}` burgers and at least `θ (2L)^{1/2}` orders of
  each type;
* `fB` (for `R_n^*`): at most `θ (δL/2)^{1/2}` orders plus `F`'s of each type and at least
  `θ (2L)^{1/2}` burgers of each type;
* `fC` (for `R'_n`): each prefix `X(1,j)` has a burger or, for one type, at most
  `θ (δL/2)^{1/2} − 1` orders plus `F`'s; and at least `θ (2L)^{1/2}` burgers of each type.

`blockA`, `blockB`, `blockC`: there are `b > 0` and `δ₀ > 0` (independent of `δ`) such that for
each `δ < δ₀`, `P(block event) ≥ b δ^μ` (resp. `b δ^{μ'}`) for all large `L`. The proof is the
paper's: the block event contains a walk event (`XAsympWalk`), whose probability converges by
Theorem `prop-burger-limit` to a Brownian probability bounded below by Lemma
`prop-bm-cone-asymp`. For `fA` the block is read backward, which corresponds to the negative-time
half of the two-sided limit `Z`; it is identified with the forward process of the Brownian
motions `B ∘ σ`, `σ = (2 3 0 1)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace XA

/-! ### Coordinates -/

/-- The coordinate of type `b`. -/
def crd : Burger → ℝ × ℝ → ℝ
  | .H => Prod.fst
  | .C => Prod.snd

lemma dB_Zn {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℤ} (hm : |m| ≤ n)
    (b : Burger) :
    (dB X b m : ℝ) = √(n : ℝ) * crd b (ZnPath n X 1 ⟨(m : ℝ) / n, mem_Icc_div hn hm⟩) := by
  cases b
  · exact (dB_eq_Zn n hn X hX m hm).2
  · exact (dB_eq_Zn n hn X hX m hm).1

lemma NP_lt_crd {ρ : C(Set.Icc (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1)} {γ : PathT} {η : ℝ}
    (h : NP ρ γ < η) (t : Set.Icc (-1 : ℝ) 1) (b : Burger) : -η < crd b (γ (ρ t)) := by
  cases b
  · exact (NP_lt h t).2
  · exact (NP_lt h t).1

lemma NM_lt_crd {γ : PathT} {η : ℝ} (h : NM γ < η) (t : Set.Icc (-1 : ℝ) 1) :
    ∃ b, -η < crd b (γ (rhoP t)) := by
  rcases NM_lt h t with h1 | h1
  · exact ⟨.H, h1⟩
  · exact ⟨.C, h1⟩

lemma PhiF_pos_crd {Nf : PathT → ℝ} {e : Set.Icc (-1 : ℝ) 1} {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {γ : PathT} (h : 0 < PhiF Nf e η κ γ) : Nf γ < η ∧ ∀ b, κ < crd b (γ e) := by
  obtain ⟨h1, h2, h3⟩ := PhiF_pos hη hκ h
  exact ⟨h1, fun b => by cases b <;> assumption⟩

/-! ### Square-root arithmetic -/

lemma le_of_sq_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 h

lemma sq_mul_sqrt (θ y : ℝ) (hy : 0 ≤ y) : (θ * √y) ^ 2 = θ ^ 2 * y := by
  rw [mul_pow, Real.sq_sqrt hy]

/-- Parameters: `η = θ √δ / 8`, `κ = 3θ`. -/
lemma two_eta_le {θ δ L : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hL : 0 ≤ L) :
    2 * (θ * √δ / 8 * √L) ≤ θ * √(δ * L / 2) := by
  refine le_of_sq_le' (by positivity) (by positivity) ?_
  rw [sq_mul_sqrt _ _ (by positivity)]
  have : (2 * (θ * √δ / 8 * √L)) ^ 2 = θ ^ 2 * δ * L / 16 := by
    rw [show 2 * (θ * √δ / 8 * √L) = θ / 4 * (√δ * √L) by ring, mul_pow, mul_pow,
      Real.sq_sqrt hδ.le, Real.sq_sqrt hL]
    ring
  rw [this]
  nlinarith [sq_nonneg θ, mul_nonneg hδ.le hL]

lemma eta_le_theta {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : θ * √δ / 8 ≤ θ := by
  have : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  nlinarith

lemma sqrt_two_le {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (c : ℝ) (hc : 2 ≤ c ^ 2) (hc0 : 0 ≤ c) :
    θ * √(2 * L) ≤ c * θ * √L := by
  refine le_of_sq_le' (by positivity) (by positivity) ?_
  rw [sq_mul_sqrt _ _ (by positivity), mul_pow, mul_pow, Real.sq_sqrt hL]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (sq_nonneg θ)) hL]

/-! ### Limit side -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

lemma aemeasurable_Zlimit (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) : AEMeasurable (Zlimit B p 1) P' :=
  (ContinuousMap.continuous_postcomp LmapC).measurable.comp_aemeasurable
    (Sheffield.Proved.BM.aemeasurable_bmLimitPath P' B hB _ 1)

/-- `E Φ(Z) ≥ P(A)` when `Φ(Z) = 1` on `A` by `PhiF_one`. -/
lemma integral_Phi_ge {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) (A : Set Ω')
    (hA : ∀ᵐ ω ∂P', ω ∈ A → Nf (Zlimit B p 1 ω) ≤ η / 2 ∧
      2 * κ ≤ (Zlimit B p 1 ω e).1 ∧ 2 * κ ≤ (Zlimit B p 1 ω e).2) :
    (P' A).toReal ≤ ∫ ω, Phi hN e η κ (Zlimit B p 1 ω) ∂P' := by
  set K : Set PathT := {γ | Nf γ ≤ η / 2 ∧ 2 * κ ≤ (γ e).1 ∧ 2 * κ ≤ (γ e).2}
  have he : Continuous fun γ : PathT => γ e := continuous_eval_const e
  have hK : IsClosed K :=
    (isClosed_le hN continuous_const).inter ((isClosed_le continuous_const
      (continuous_fst.comp he)).inter (isClosed_le continuous_const (continuous_snd.comp he)))
  have hZ := aemeasurable_Zlimit B hB p
  have h1 : P' A ≤ P' (Zlimit B p 1 ⁻¹' K) := measure_mono_ae (hA.mono fun ω h hω => h hω)
  set ν := P'.map (Zlimit B p 1)
  have hν : P' (Zlimit B p 1 ⁻¹' K) = ν K := (Measure.map_apply_of_aemeasurable hZ hK.measurableSet).symm
  rw [← integral_map hZ (Phi hN e η κ).continuous.aestronglyMeasurable]
  have hle : ∫ γ, K.indicator (1 : PathT → ℝ) γ ∂ν ≤ ∫ γ, Phi hN e η κ γ ∂ν := by
    refine integral_mono ((integrable_const (μ := ν) (1 : ℝ)).indicator hK.measurableSet)
      ((Phi hN e η κ).integrable ν) (fun γ => ?_)
    by_cases hγ : γ ∈ K
    · rw [Set.indicator_of_mem hγ, Phi_apply, PhiF_one hη hκ hγ.1 hγ.2.1 hγ.2.2, Pi.one_apply]
    · rw [Set.indicator_of_notMem hγ, Phi_apply]; exact (PhiF_mem _ _ _ _ _).1
  rw [integral_indicator_one hK.measurableSet] at hle
  refine le_trans ?_ hle
  rw [measureReal_def, ← hν]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h1

/-- The permutation `σ = (2 3 0 1)`, exchanging the two halves of the two-sided limit. -/
def sig : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma sig_inj : Function.Injective sig := by decide

/-- `B ∘ σ`. -/
def Bs (B : Fin 4 → ℝ≥0 → Ω' → ℝ) : Fin 4 → ℝ≥0 → Ω' → ℝ := fun i => B (sig i)

lemma hB_s {B : Fin 4 → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (B i) P') :
    ∀ i, IsBrownianReal (Bs B i) P' := fun i => hB _

lemma hind_s {B : Fin 4 → ℝ≥0 → Ω' → ℝ} (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    iIndepFun (fun i ω => fun t => Bs B i t ω) P' :=
  hind.precomp sig_inj

lemma neg_mem {t : Set.Icc (-1 : ℝ) 1} : -(t : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

/-- The negative-time half of `Z` (built from `B`) is the forward half of `Z` built from
`B ∘ σ`. -/
lemma Zlimit_neg (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (p : unitInterval) :
    ∀ᵐ ω ∂P', ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
      Zlimit B p 1 ω ⟨-(t : ℝ), neg_mem⟩ = Zlimit (Bs B) p 1 ω t := by
  have h1 := Sheffield.Proved.BM.ae_bmRaw_continuous P' B hB (alpha p) 1
  have h2 := Sheffield.Proved.BM.ae_bmRaw_continuous P' (Bs B) (hB_s hB) (alpha p) 1
  have h0 : ∀ᵐ ω ∂P', ∀ i, B i 0 ω = 0 := ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [h1, h2, h0] with ω hω1 hω2 hω0 t ht
  simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw B _ 1 ω hω1,
    Sheffield.Proved.BM.bmLimitPath_eq_bmRaw (Bs B) _ 1 ω hω2]
  congr 1
  unfold Sheffield.Proved.BM.bmRaw
  rcases ht.lt_or_eq with htp | ht0
  · have hn : ¬ (0 ≤ -(t : ℝ)) := by linarith
    simp only [hn, ite_false, ht, ite_true, neg_neg, Bs, sig]
    rfl
  · have : (t : ℝ) = 0 := ht0.symm
    simp only [this, neg_zero, le_refl, ite_true, mul_zero, Real.toNNReal_zero, Bs, sig]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hω0]

/-! ### Block events -/

/-- Block event for `R_n`. -/
def fA (θ δ : ℝ) (L : ℕ) (r : Reduced) : Prop :=
  ∀ b, (cB r b : ℝ) ≤ θ * √(δ * L / 2) ∧ θ * √(2 * L) ≤ cO r b

/-- Block event for `R_n^*`. -/
def fB (θ δ : ℝ) (L : ℕ) (r : Reduced) : Prop :=
  ∀ b, (cO r b : ℝ) + cF r ≤ θ * √(δ * L / 2) ∧ θ * √(2 * L) ≤ cB r b

/-- Block event for `R'_n` (on the bi-infinite word). -/
def SC (θ δ : ℝ) (L : ℕ) : Set Seq :=
  {X | (∀ j : ℕ, 1 ≤ j → j ≤ L → (window X 1 j).burgers ≠ [] ∨
      ∃ b, (cO (window X 1 j) b : ℝ) + cF (window X 1 j) + 1 ≤ θ * √(δ * L / 2)) ∧
    ∀ b, θ * √(2 * L) ≤ cB (window X 1 L) b}

lemma window_eq_of_agree {X X' : Seq} {a b : ℤ} (h : ∀ i ∈ Finset.Icc a b, X i = X' i) :
    window X a b = window X' a b := by
  have := depOn_window (a := a) (b := b) (fun r => r = window X a b) X X' h
  simp only [Set.mem_ofPred_eq, true_iff] at this
  exact this.symm

lemma depOn_SC (θ δ : ℝ) (L : ℕ) : Sheffield.Proved.IS.DepOn (Finset.Icc 1 (L : ℤ)) (SC θ δ L) := by
  intro X X' h
  have hw : ∀ j : ℕ, j ≤ L → window X 1 j = window X' 1 j := fun j hj =>
    window_eq_of_agree fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
  simp only [SC, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => ?_) ?_
  · rw [hw j hj]
  · rw [hw L le_rfl]

lemma win_back (X : Seq) (L : ℕ) : window X (1 - L) (1 - L + L - 1) = window X (1 - L) 0 := by
  congr 1; ring

lemma win_fwd (X : Seq) (j : ℕ) : window X 1 (1 + j - 1) = window X 1 j := by
  congr 1; ring

/-- Constants of Lemma `prop-bm-cone-asymp`, for `σ = ±1`, in the form used here. -/
lemma cone_constants (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      c * δ ^ (if σ = 1 then coneMu p else coneMu' p) ≤
        (P' ((if σ = 1 then Edelta B p δ else Edelta' B p δ) ∩ GZ B p C)).toReal := by
  obtain ⟨C₀, -, hG⟩ := bm_cone_asymp_G Shi2 B hB hind p hp σ hσ
  obtain ⟨c, hc, δa, hδa, hGC⟩ := hG (max C₀ 1) (le_max_left _ _)
  obtain ⟨⟨c₁, c₂, δb, hc₁, hc₂, hδb, hE⟩, ⟨c₁', c₂', δb', hc₁', hc₂', hδb', hE'⟩⟩ :=
    bm_cone_asymp_asymp Shi B hB hind p hp0 hp
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  rcases hσ with rfl | rfl
  · refine ⟨c * c₁, mul_pos hc hc₁, min δa δb, lt_min hδa hδb, fun δ hδ hlt => ?_⟩
    have h1 := hGC δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 := (hE δ hδ (lt_of_lt_of_le hlt (min_le_right _ _))).1
    simp only [ite_true] at h1 ⊢
    calc c * c₁ * δ ^ coneMu p = c * (c₁ * δ ^ coneMu p) := by ring
      _ ≤ c * (P' (Edelta B p δ)).toReal := mul_le_mul_of_nonneg_left h2 hc.le
      _ ≤ _ := h1
  · refine ⟨c * c₁', mul_pos hc hc₁', min δa δb', lt_min hδa hδb', fun δ hδ hlt => ?_⟩
    have h1 := hGC δ hδ (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 := (hE' δ hδ (lt_of_lt_of_le hlt (min_le_right _ _))).1
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hne, ite_false] at h1 ⊢
    calc c * c₁' * δ ^ coneMu' p = c * (c₁' * δ ^ coneMu' p) := by ring
      _ ≤ c * (P' (Edelta' B p δ)).toReal := mul_le_mul_of_nonneg_left h2 hc.le
      _ ≤ _ := h1

/-- `√(θ²δ/256) = θ√δ/16`. -/
lemma sqrt_delta' {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) : √(θ ^ 2 * δ / 256) = θ * √δ / 8 / 2 := by
  rw [show θ ^ 2 * δ / 256 = (θ / 16) ^ 2 * δ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

lemma rpow_delta' {θ δ μ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    (θ ^ 2 * δ / 256) ^ μ = (θ ^ 2 / 256) ^ μ * δ ^ μ := by
  rw [show θ ^ 2 * δ / 256 = (θ ^ 2 / 256) * δ by ring, Real.mul_rpow (by positivity) hδ.le]

/-- The common skeleton of the three block estimates: from a lower bound `E Φ(Z) ≥ 2 b δ^μ` and
an a.s. inclusion, `P(block) ≥ b δ^μ` eventually. -/
lemma block_of_limit (p : unitInterval) (hp : (p : ℝ) < 1 / 2)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    {Nf : PathT → ℝ} (hN : Continuous Nf) (e : Set.Icc (-1 : ℝ) 1) {η κ : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (S : ℕ → Set Seq) (hS : ∀ L, MeasurableSet (S L)) (a : ℕ → ℤ)
    (hincl : ∀ᶠ L in atTop, ∀ᵐ X ∂(mu p), 0 < Phi hN e η κ (ZnPath L X 1) →
      ¬ (η * √(L : ℝ) ≤ (cF (window X (a L) (a L + L - 1)) : ℝ)) → X ∈ S L)
    {v : ℝ} (hv : 0 < v) (hI : v ≤ ∫ ω, Phi hN e η κ (Zlimit B p 1 ω) ∂P') :
    ∀ᶠ L in atTop, v / 2 ≤ (mu p (S L)).toReal := by
  set I := ∫ ω, Phi hN e η κ (Zlimit B p 1 ω) ∂P'
  have hlim := burger_limit p 1 one_pos P' B hB hind (Phi hN e η κ)
  have h := eventually_lower (p := p) (Phi hN e η κ) (fun γ => (PhiF_mem _ _ _ _ _).1)
    (fun γ => (PhiF_mem _ _ _ _ _).2) S
    (fun L => {X | η * √(L : ℝ) ≤ (cF (window X (a L) (a L + L - 1)) : ℝ)}) hS
    (fun L => (depOn_window (a := a L) (b := a L + L - 1)
      (fun r => η * √(L : ℝ) ≤ (cF r : ℝ))).measurableSet)
    (hincl.mono fun L hL => hL.mono fun X hX h1 h2 => hX h1 h2)
    (tendsto_bad hp hη a) hlim (lt_of_lt_of_le hv hI)
  filter_upwards [h] with L hL
  linarith

/-- Unit point `t = 1`. -/
def tOne : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
/-- Point `t = −1`. -/
def tNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, le_rfl, by norm_num⟩

lemma pt_one {L : ℕ} (hL : 1 ≤ L) (h : |((L : ℤ))| ≤ L) :
    (⟨((L : ℤ) : ℝ) / L, mem_Icc_div hL h⟩ : Set.Icc (-1 : ℝ) 1) = tOne := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  apply Subtype.ext; simp [tOne, this.ne']

lemma pt_neg {L : ℕ} (hL : 1 ≤ L) (h : |(-(L : ℤ))| ≤ L) :
    (⟨((-(L : ℤ) : ℤ) : ℝ) / L, mem_Icc_div hL h⟩ : Set.Icc (-1 : ℝ) 1) = tNeg := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  apply Subtype.ext; simp [tNeg, this.ne']

lemma dB_zero (X : Seq) (b : Burger) : dB X b 0 = 0 := by simp [dB, walk]

end XA
end GMS
