import GMSConeTimes.Shimura
import SheffieldHamburger.Proofs.Generalization

/-!
# Shimura's Theorem 2 (imported) and the `G(C)` part of Lemma `prop-bm-cone-asymp`

**Imported result.** [Shi, Theorem 2] with [Shi, Eq. (3.2)]: the law of a standard planar Brownian
motion `W` on `[0,1]`, conditioned on `z + W[0,1] ⊂ K` (`K` a cone with vertex `0`), converges
weakly as `z → 0` (here `z = (0, 2δ^{1/2})`, `δ → 0`) to a probability measure `P̂` on paths
(Brownian meander in `K`). The time-1 marginal of `P̂` has the density (3.2), which is strictly
positive on the interior of `K`. It enters only as the hypothesis `Imported.Shimura2`, which
records:
* weak convergence, in the test-function form `E[F(W) | stay] → ∫ F dP̂` for every bounded
  continuous `F`, uniformly over all standard planar Brownian motions (see the
  uniformity note in `Shimura.lean`);
* positivity of the time-1 marginal of `P̂` on nonempty open subsets of the open cone (from (3.2)).

FAITHFULNESS NOTE. The path that is conditioned is `W` itself, not `z + W`. The two differ by
`|z| → 0` uniformly, so the weak limits coincide.

**Derived (proved, conditional on `Imported.Shimura2`).** The first proportionality in
`eqn-bm-cone-asymp`/`eqn-bm-cone-asymp'`: `P(E_δ ∩ G(C)) ≥ c P(E_δ)` (the upper bound is trivial),
for all `C ≥ C₀`.

**Finding (statement error, harmless).** The lemma claims this "for each `C > 1`". But `G(C) = ∅`
when `C⁴ < 2`: `U(1), V(1) ≥ 1/C` forces `|Z(1)|² ≥ 2/C² > C²`. So `P(E_δ ∩ G(C)) = 0` there
(`GZ_empty`). The statement holds for all sufficiently large `C`, which is all that the paper uses
(Lemma `prop-X-asymp` takes `C > 4`).
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable section

namespace GMS

/-- Continuous paths on `[0,1]`. -/
abbrev Path1 := C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)

/-- The time `1`. -/
def one1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

/-- The path `t ↦ (W₀(t), W₁(t))` on `[0,1]` (junk `0` on the null event of discontinuity). -/
def planarPath {Ω : Type*} (W₀ W₁ : ℝ≥0 → Ω → ℝ) (ω : Ω) : Path1 :=
  Sheffield.bmLimitPathPos ![W₀, W₁] 1 1 ω

/-- `{z + W[0,1] ⊂ K_s}`, `z = (0, 2δ^{1/2})`. -/
def stayEvent {Ω : Type*} (W₀ W₁ : ℝ≥0 → Ω → ℝ) (s δ : ℝ) : Set Ω :=
  {ω | ∀ u : ℝ≥0, u ≤ 1 → s * |W₀ u ω| ≤ W₁ u ω + 2 * √δ}

namespace Imported

/-- **[Shi, Theorem 2 and Eq. (3.2)]** (imported; see the module docstring). -/
def Shimura2 : Prop :=
  ∀ s : ℝ, ∃ Phat : Measure Path1, IsProbabilityMeasure Phat ∧
    (∀ O : Set (ℝ × ℝ), IsOpen O → O.Nonempty → O ⊆ {z | s * |z.1| < z.2} →
      0 < Phat {γ | γ one1 ∈ O}) ∧
    ∀ F : Path1 →ᵇ ℝ, ∀ ε > 0, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W₀ W₁ : ℝ≥0 → Ω → ℝ), IsStdPlanarBM W₀ W₁ P → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          |(∫ ω in stayEvent W₀ W₁ s δ, F (planarPath W₀ W₁ ω) ∂P) /
              (P (stayEvent W₀ W₁ s δ)).toReal - ∫ γ, F γ ∂Phat| < ε

end Imported

/-! ### The path map -/

section PathMap

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₀ W₁ : ℝ≥0 → Ω → ℝ}

lemma isBrownian_vec (hW : IsStdPlanarBM W₀ W₁ P) : ∀ i, IsBrownianReal (![W₀, W₁] i) P := by
  intro i; fin_cases i
  · simpa using hW.bm₀
  · simpa using hW.bm₁

lemma planarPath_ae (hW : IsStdPlanarBM W₀ W₁ P) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) 1,
      planarPath W₀ W₁ ω t = (W₀ (t : ℝ).toNNReal ω, W₁ (t : ℝ).toNNReal ω) := by
  filter_upwards [Sheffield.Proved.Gen.ae_bmRaw0_continuous P _ (isBrownian_vec hW) 1 1]
    with ω hω t
  rw [planarPath, Sheffield.Proved.Gen.bmLimitPathPos_eq _ 1 1 ω hω t]
  simp [Sheffield.Proved.Gen.bmRaw0]

lemma aemeasurable_planarPath (hW : IsStdPlanarBM W₀ W₁ P) :
    AEMeasurable (planarPath W₀ W₁) P :=
  Sheffield.Proved.Gen.aemeasurable_bmLimitPathPos P _ (isBrownian_vec hW) 1 1

/-- The path-space version of `stayEvent`. -/
def Kpath (s δ : ℝ) : Set Path1 := {γ | ∀ t, s * |(γ t).1| ≤ (γ t).2 + 2 * √δ}

lemma isClosed_Kpath (s δ : ℝ) : IsClosed (Kpath s δ) := by
  simp only [Kpath, Set.setOf_forall]
  refine isClosed_iInter fun t => isClosed_le ?_ ?_
  · exact continuous_const.mul
      (continuous_abs.comp (continuous_fst.comp (continuous_eval_const t)))
  · exact (continuous_snd.comp (continuous_eval_const t)).add continuous_const

lemma stayEvent_ae (hW : IsStdPlanarBM W₀ W₁ P) (s δ : ℝ) :
    stayEvent W₀ W₁ s δ =ᵐ[P] planarPath W₀ W₁ ⁻¹' Kpath s δ := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [planarPath_ae hW] with ω hω
  simp only [stayEvent, Kpath, Set.mem_preimage, Set.mem_ofPred_eq, hω]
  constructor
  · intro h t
    refine h _ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ t.2.1, NNReal.coe_one]; exact t.2.2
  · intro h u hu
    have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    simpa using h ⟨u, u.coe_nonneg, hu'⟩

end PathMap

/-! ### Test functions -/

/-- `clamp₀₁(x) = max 0 (min 1 x)`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma pos_of_clamp01_pos {x : ℝ} (h : 0 < clamp01 x) : 0 < x := by
  by_contra hx
  push Not at hx
  have : clamp01 x = 0 := by
    unfold clamp01; exact max_eq_left (le_trans (min_le_right _ _) hx)
  linarith

lemma clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_right zero_le_one]

lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

/-- `U = (y + a x)/2`, `V = (y − a x)/2` in terms of `W = (x, y)` (`a = √α`). -/
def Uf (a : ℝ) (z : ℝ × ℝ) : ℝ := (z.2 + a * z.1) / 2
def Vf (a : ℝ) (z : ℝ × ℝ) : ℝ := (z.2 - a * z.1) / 2

lemma abs_Uf_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : ℝ × ℝ) : |Uf a z| ≤ ‖z‖ ∧ |Vf a z| ≤ ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := by simpa using norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := by simpa using norm_snd_le z
  have h3 : |a * z.1| ≤ ‖z‖ := by
    rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg z.1]
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  unfold Uf Vf
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Path-space version of `G(C)`. -/
def Gpath (a C : ℝ) : Set Path1 :=
  {γ | (∀ t, Uf a (γ t) ^ 2 + Vf a (γ t) ^ 2 ≤ C ^ 2) ∧
    1 / C ≤ Uf a (γ one1) ∧ 1 / C ≤ Vf a (γ one1)}

lemma continuous_Uf (a : ℝ) : Continuous (Uf a) := by unfold Uf; fun_prop
lemma continuous_Vf (a : ℝ) : Continuous (Vf a) := by unfold Vf; fun_prop

lemma isClosed_Gpath (a C : ℝ) : IsClosed (Gpath a C) := by
  have he : ∀ t, Continuous fun γ : Path1 => γ t := fun t => continuous_eval_const t
  simp only [Gpath, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_le
      ((((continuous_Uf a).comp (he t)).pow 2).add (((continuous_Vf a).comp (he t)).pow 2))
      continuous_const
  · exact isClosed_le continuous_const ((continuous_Uf a).comp (he one1))
  · exact isClosed_le continuous_const ((continuous_Vf a).comp (he one1))

lemma Gpath_mono {a C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') : Gpath a C ⊆ Gpath a C' := by
  rintro γ ⟨h1, h2, h3⟩
  have hdiv : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC hCC
  refine ⟨fun t => (h1 t).trans ?_, hdiv.trans h2, hdiv.trans h3⟩
  exact pow_le_pow_left₀ hC.le hCC 2

/-- The test function `F_C(γ) = clamp(C/2 − ‖γ‖) · clamp(C · min(U(1), V(1)) − 1)`. -/
def testFun (a C : ℝ) (γ : Path1) : ℝ :=
  clamp01 (C / 2 - ‖γ‖) * clamp01 (C * min (Uf a (γ one1)) (Vf a (γ one1)) - 1)

lemma continuous_testFun (a C : ℝ) : Continuous (testFun a C) := by
  have he : Continuous fun γ : Path1 => γ one1 := continuous_eval_const one1
  unfold testFun
  refine (continuous_clamp01.comp (continuous_const.sub continuous_norm)).mul
    (continuous_clamp01.comp ((continuous_const.mul ?_).sub continuous_const))
  exact ((continuous_Uf a).comp he).min ((continuous_Vf a).comp he)

lemma testFun_mem (a C : ℝ) (γ : Path1) : 0 ≤ testFun a C γ ∧ testFun a C γ ≤ 1 := by
  unfold testFun
  refine ⟨mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _), ?_⟩
  calc _ ≤ 1 * 1 := mul_le_mul (clamp01_le_one _) (clamp01_le_one _) (clamp01_nonneg _) zero_le_one
    _ = 1 := one_mul 1

def testF (a C : ℝ) : Path1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨testFun a C, continuous_testFun a C⟩ 1 (fun x y => by
    obtain ⟨h1, h2⟩ := testFun_mem a C x
    obtain ⟨h3, h4⟩ := testFun_mem a C y
    rw [Real.dist_eq, abs_le]
    exact ⟨by simp only [ContinuousMap.coe_mk]; linarith, by simp only [ContinuousMap.coe_mk]; linarith⟩)

lemma testF_apply (a C : ℝ) (γ : Path1) : testF a C γ = testFun a C γ := rfl

/-- `F_C(γ) > 0 ⇒ γ ∈ G(C)`. -/
lemma mem_Gpath_of_testFun_pos {a C : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hC : 0 < C) {γ : Path1}
    (h : 0 < testFun a C γ) : γ ∈ Gpath a C := by
  unfold testFun at h
  have hA : 0 < clamp01 (C / 2 - ‖γ‖) := by
    refine lt_of_le_of_ne (clamp01_nonneg _) (fun h0 => ?_)
    rw [← h0, zero_mul] at h; exact lt_irrefl _ h
  have hB : 0 < clamp01 (C * min (Uf a (γ one1)) (Vf a (γ one1)) - 1) := by
    refine lt_of_le_of_ne (clamp01_nonneg _) (fun h0 => ?_)
    rw [← h0, mul_zero] at h; exact lt_irrefl _ h
  have hn : ‖γ‖ < C / 2 := by linarith [pos_of_clamp01_pos hA]
  have hm : 1 / C < min (Uf a (γ one1)) (Vf a (γ one1)) := by
    rw [div_lt_iff₀ hC]; linarith [pos_of_clamp01_pos hB]
  refine ⟨fun t => ?_, (hm.trans_le (min_le_left _ _)).le, (hm.trans_le (min_le_right _ _)).le⟩
  obtain ⟨hU, hV⟩ := abs_Uf_le ha0 ha1 (γ t)
  have hγ : ‖γ t‖ ≤ ‖γ‖ := ContinuousMap.norm_coe_le_norm γ t
  have h0 : 0 ≤ ‖γ t‖ := norm_nonneg _
  have hU2 : Uf a (γ t) ^ 2 ≤ ‖γ t‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hU 2
  have hV2 : Vf a (γ t) ^ 2 ≤ ‖γ t‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV 2
  nlinarith

/-- The sets on which `F_n = 1`. -/
def Aset (a : ℝ) (n : ℕ) : Set Path1 :=
  {γ | ‖γ‖ ≤ (n : ℝ) / 2 - 1 ∧ 2 / (n : ℝ) ≤ min (Uf a (γ one1)) (Vf a (γ one1))}

lemma isClosed_Aset (a : ℝ) (n : ℕ) : IsClosed (Aset a n) := by
  have he : Continuous fun γ : Path1 => γ one1 := continuous_eval_const one1
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (((continuous_Uf a).comp he).min ((continuous_Vf a).comp he)))

lemma testFun_of_mem_Aset {a : ℝ} {n : ℕ} {γ : Path1} (h : γ ∈ Aset a n) :
    testFun a n γ = 1 := by
  obtain ⟨h1, h2⟩ := h
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at h1; linarith [norm_nonneg γ]
    · exact_mod_cast h0
  unfold testFun
  rw [clamp01_of_one_le (by linarith), clamp01_of_one_le, one_mul]
  rw [div_le_iff₀ hn] at h2; linarith

/-- Some `F_n` has positive `P̂`-integral. -/
lemma exists_testF_pos {a s : ℝ} (hs : s ≤ a) (Phat : Measure Path1) [IsProbabilityMeasure Phat]
    (hpos : ∀ O : Set (ℝ × ℝ), IsOpen O → O.Nonempty → O ⊆ {z | s * |z.1| < z.2} →
      0 < Phat {γ | γ one1 ∈ O}) :
    ∃ n : ℕ, 0 < n ∧ 0 < ∫ γ, testF a n γ ∂Phat := by
  set O : Set (ℝ × ℝ) := {z | 0 < min (Uf a z) (Vf a z)}
  have hO : IsOpen O := isOpen_lt continuous_const ((continuous_Uf a).min (continuous_Vf a))
  have hOne : O.Nonempty := ⟨(0, 1), by simp [O, Uf, Vf]⟩
  have hOsub : O ⊆ {z | s * |z.1| < z.2} := by
    intro z hz
    simp only [O, Set.mem_ofPred_eq, lt_min_iff, Uf, Vf] at hz
    show s * |z.1| < z.2
    have : a * |z.1| < z.2 := by
      rcases abs_cases z.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    nlinarith [abs_nonneg z.1]
  have hP := hpos O hO hOne hOsub
  -- `{γ(1) ∈ O} ⊆ ⋃ₙ Aₙ`
  have hcov : {γ : Path1 | γ one1 ∈ O} ⊆ ⋃ n : ℕ, Aset a n := by
    intro γ hγ
    have hm : 0 < min (Uf a (γ one1)) (Vf a (γ one1)) := hγ
    obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * ‖γ‖ + 2) (2 / min (Uf a (γ one1)) (Vf a (γ one1))))
    have hn1 := (le_max_left _ _).trans_lt hn
    have hn2 := (le_max_right _ _).trans_lt hn
    have hnpos : (0 : ℝ) < n := by linarith [norm_nonneg γ]
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · linarith
    · rw [div_le_iff₀ hnpos]
      rw [div_lt_iff₀ hm] at hn2; linarith
  obtain ⟨n, hn⟩ : ∃ n, Phat (Aset a n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := measure_mono_null hcov (measure_iUnion_null hcon)
    exact hP.ne' this
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; apply hn
      have : Aset a 0 = ∅ := by
        ext γ; simp only [Aset, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h; linarith [norm_nonneg γ]
      rw [h0, this, measure_empty]
    · exact h0
  refine ⟨n, hnpos, ?_⟩
  have hA := (isClosed_Aset a n).measurableSet
  have hle : ∫ γ, (Aset a n).indicator (1 : Path1 → ℝ) γ ∂Phat ≤ ∫ γ, testF a n γ ∂Phat := by
    refine integral_mono ((integrable_const (μ := Phat) (1 : ℝ)).indicator hA) ((testF a n).integrable Phat) ?_
    intro γ
    by_cases h : γ ∈ Aset a n
    · rw [Set.indicator_of_mem h, testF_apply, testFun_of_mem_Aset h, Pi.one_apply]
    · rw [Set.indicator_of_notMem h, testF_apply]; exact (testFun_mem a n γ).1
  rw [integral_indicator_one hA] at hle
  refine lt_of_lt_of_le ?_ hle
  exact ENNReal.toReal_pos hn (measure_ne_top _ _)

/-- The ratio step on path space. -/
lemma ratio_lower {a C : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hC : 0 < C) (ν : Measure Path1)
    [IsFiniteMeasure ν] (K : Set Path1) (hK : MeasurableSet K) {I : ℝ} (hI : 0 < I)
    (h : |(∫ γ in K, testF a C γ ∂ν) / ν.real K - I| < I / 2) :
    I / 2 * ν.real K ≤ ν.real (K ∩ Gpath a C) := by
  have hG := (isClosed_Gpath a C).measurableSet
  have hKpos : 0 < ν.real K := by
    rcases (measureReal_nonneg : 0 ≤ ν.real K).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', div_zero, zero_sub, abs_neg, abs_of_pos hI] at h; linarith
  have h1 : I / 2 * ν.real K < ∫ γ in K, testF a C γ ∂ν := by
    have := (abs_lt.mp h).1
    have h2 : I / 2 < (∫ γ in K, testF a C γ ∂ν) / ν.real K := by linarith
    rwa [lt_div_iff₀ hKpos] at h2
  have h3 : ∫ γ in K, testF a C γ ∂ν ≤ ∫ γ in K, (Gpath a C).indicator (1 : Path1 → ℝ) γ ∂ν := by
    refine setIntegral_mono ((testF a C).integrable ν).integrableOn
      ((integrable_const (μ := ν) (1 : ℝ)).indicator hG).integrableOn (fun γ => ?_)
    by_cases hγ : γ ∈ Gpath a C
    · rw [Set.indicator_of_mem hγ, testF_apply, Pi.one_apply]; exact (testFun_mem a C γ).2
    · rw [Set.indicator_of_notMem hγ, testF_apply]
      by_contra hc; push Not at hc
      exact hγ (mem_Gpath_of_testFun_pos ha0 ha1 hC hc)
  rw [integral_indicator_one hG, measureReal_restrict_apply hG, Set.inter_comm] at h3
  linarith

/-! ### Back to `Z` -/

variable {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- `G(C)` of Lemma `prop-bm-cone-asymp` (forward time, `|Z|` Euclidean). -/
def GZ (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (C : ℝ) : Set Ω' :=
  {ω | (∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
      (Zlimit B p 1 ω t).1 ^ 2 + (Zlimit B p 1 ω t).2 ^ 2 ≤ C ^ 2) ∧
    1 / C ≤ (Zlimit B p 1 ω ⟨1, by norm_num, le_rfl⟩).1 ∧
    1 / C ≤ (Zlimit B p 1 ω ⟨1, by norm_num, le_rfl⟩).2}

/-- **Finding**: `G(C) = ∅` when `C⁴ < 2`, so "for each `C > 1`" in Lemma `prop-bm-cone-asymp`
fails for `C ∈ (1, 2^{1/4})`. -/
theorem GZ_empty (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) {C : ℝ} (hC : 0 < C)
    (hC4 : C ^ 4 < 2) : GZ B p C = ∅ := by
  ext ω
  simp only [GZ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 hU hV
  set U := (Zlimit B p 1 ω ⟨1, by norm_num, le_rfl⟩).1
  set V := (Zlimit B p 1 ω ⟨1, by norm_num, le_rfl⟩).2
  have hsum := h1 ⟨1, by norm_num, le_rfl⟩ (by norm_num)
  have hc : 0 < 1 / C := by positivity
  have hU2 : (1 / C) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hc.le hU 2
  have hV2 : (1 / C) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hc.le hV 2
  have : 2 * (1 / C) ^ 2 ≤ C ^ 2 := by linarith
  have h' : 2 ≤ C ^ 4 := by
    have hC2 : 0 < C ^ 2 := by positivity
    rw [div_pow, one_pow] at this
    have := mul_le_mul_of_nonneg_right this hC2.le
    rw [mul_assoc, div_mul_cancel₀ _ hC2.ne'] at this
    nlinarith
  linarith

lemma GZ_ae (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (p : unitInterval) (hp : (p : ℝ) < 1 / 2)
    (C : ℝ) :
    GZ B p C =ᵐ[P] planarPath (W0 B p) (B 1) ⁻¹' Gpath (slopeP p) C := by
  have hW := isStdPlanarBM_W B hB hind hp
  have hae := Sheffield.Proved.BM.ae_bmRaw_continuous P B hB (Sheffield.alpha p) 1
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hae, planarPath_ae hW] with ω hω hpath
  have hZ : ∀ t : Set.Icc (-1 : ℝ) 1, ∀ ht : 0 ≤ (t : ℝ),
      Zlimit B p 1 ω t = (Uf (slopeP p) (planarPath (W0 B p) (B 1) ω ⟨t, ht, t.2.2⟩),
        Vf (slopeP p) (planarPath (W0 B p) (B 1) ω ⟨t, ht, t.2.2⟩)) := by
    intro t ht
    rw [Zlimit_fwd B p hp ω hω t ht, hpath]
    rfl
  simp only [GZ, Gpath, Set.mem_preimage, Set.mem_ofPred_eq]
  have h1 := hZ ⟨1, by norm_num, le_rfl⟩ (by norm_num)
  rw [h1]
  have hone : (⟨((⟨1, by norm_num, le_rfl⟩ : Set.Icc (-1 : ℝ) 1) : ℝ), by norm_num, le_rfl⟩ :
      Set.Icc (0 : ℝ) 1) = one1 := rfl
  rw [hone]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h t
    have := h ⟨t, by linarith [t.2.1], t.2.2⟩ t.2.1
    rw [hZ _ t.2.1] at this
    exact this
  · intro h t ht
    rw [hZ t ht]
    exact h _

/-- **Lemma `prop-bm-cone-asymp`, first proportionalities** (conditional on [Shi, Thm 2]):
for `σ = 1` (the event `E_δ`) and `σ = −1` (the event `E'_δ`), there is `C₀` such that for every
`C ≥ C₀`, `P(E ∩ G(C)) ≥ c · P(E)` for all small `δ > 0`. -/
theorem bm_cone_asymp_G (Shi2 : Imported.Shimura2) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (p : unitInterval) (hp : (p : ℝ) < 1 / 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        c * (P (if σ = 1 then Edelta B p δ else Edelta' B p δ)).toReal ≤
          (P ((if σ = 1 then Edelta B p δ else Edelta' B p δ) ∩ GZ B p C)).toReal := by
  set a := slopeP p
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by
    have : 1 - 2 * (p : ℝ) ≤ 1 := by linarith [p.2.1]
    calc a = √(1 - 2 * (p : ℝ)) := rfl
      _ ≤ √1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  set s := σ * a
  have hs : s ≤ a := by rcases hσ with rfl | rfl <;> simp [s] <;> linarith
  have hW := isStdPlanarBM_W B hB hind hp
  obtain ⟨Phat, hPprob, hpos, hconv⟩ := Shi2 s
  obtain ⟨n, hn, hI⟩ := exists_testF_pos hs Phat hpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hnR, fun C hC => ?_⟩
  set I := ∫ γ, testF a n γ ∂Phat
  obtain ⟨δ₀, hδ₀, h⟩ := hconv (testF a n) (I / 2) (by linarith)
  refine ⟨I / 2, by linarith, δ₀, hδ₀, fun δ hδ hlt => ?_⟩
  have key := h Ω' P (W0 B p) (B 1) hW δ hδ hlt
  set path := planarPath (W0 B p) (B 1)
  have hpm : AEMeasurable path P := aemeasurable_planarPath hW
  set ν : Measure Path1 := P.map path
  have hK := (isClosed_Kpath s δ).measurableSet
  have hGn := (isClosed_Gpath a n).measurableSet
  have hGC := (isClosed_Gpath a C).measurableSet
  have hstay := stayEvent_ae hW s δ
  -- transfer `key` to the law `ν` of the path
  have hint : ∫ ω in stayEvent (W0 B p) (B 1) s δ, testF a n (path ω) ∂P =
      ∫ γ in Kpath s δ, testF a n γ ∂ν := by
    rw [Measure.restrict_congr_set hstay,
      setIntegral_map hK (testF a n).continuous.aestronglyMeasurable hpm]
  have hmeas : (P (stayEvent (W0 B p) (B 1) s δ)).toReal = ν.real (Kpath s δ) := by
    rw [measure_congr hstay, measureReal_def, Measure.map_apply_of_aemeasurable hpm hK]
  rw [hint, hmeas] at key
  have hratio := ratio_lower ha0 ha1 hnR ν (Kpath s δ) hK hI key
  -- back to `Z`
  have hE : (if σ = 1 then Edelta B p δ else Edelta' B p δ) =ᵐ[P] path ⁻¹' Kpath s δ :=
    (Edelta_ae_eq B hB p hp δ σ hσ).trans hstay
  have hEG : ((if σ = 1 then Edelta B p δ else Edelta' B p δ) ∩ GZ B p C) =ᵐ[P]
      path ⁻¹' (Kpath s δ ∩ Gpath a C) := hE.inter (GZ_ae B hB hind p hp C)
  rw [measure_congr hE, measure_congr hEG,
    ← Measure.map_apply_of_aemeasurable hpm hK,
    ← Measure.map_apply_of_aemeasurable hpm (hK.inter hGC)]
  change I / 2 * ν.real (Kpath s δ) ≤ ν.real (Kpath s δ ∩ Gpath a C)
  refine hratio.trans (measureReal_mono ?_)
  exact Set.inter_subset_inter_right _ (Gpath_mono hnR hC)

end GMS
