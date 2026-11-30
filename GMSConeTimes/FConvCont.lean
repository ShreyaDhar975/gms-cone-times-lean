import GMSConeTimes.LateFOrders

/-!
# §6.2: continuum lemmas for the proof of Lemma `prop-F-conv`

* `Mf b r f t = max_{u ∈ [0,1]} (f_b(t) − f_b(t − ru))`: `coneR f r t ↔ ∀ b, Mf ≤ 0`, and the
  strict approximate condition `↔ ∀ b, Mf < δ`. For paths in `C([−T,T], ℝ²)` (extended by
  clamping, `ext`), `Mf` is jointly continuous (`IsCompact.continuous_sSup`).
* Closed sets of paths used to choose deterministic constants: `Etau` (a cone time with long
  excursion in `[a, b']`), `EZb` (observation 3 of the paper's proof: every approximate cone time
  in `[a,b]` is `ζ`-close to a true one), `Eeq` (a modulus of continuity).
* `zbar_exists`: the compactness argument of observation 3.
* `exists_good`: continuity of the measure along an increasing family of null-measurable events
  whose union has full measure.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### The functional `Mf` -/

/-- `max_{u ∈ [0,1]} (f_b(t) − f_b(t − ru))`. -/
def Mf (b : Burger) (r : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u : ℝ => crd b (f t) - crd b (f (t - r * u))) '' Icc 0 1)

lemma Mf_bdd {f : ℝ → ℝ × ℝ} (hf : Continuous f) (b : Burger) (r t : ℝ) :
    BddAbove ((fun u : ℝ => crd b (f t) - crd b (f (t - r * u))) '' Icc 0 1) :=
  (isCompact_Icc.image (continuous_const.sub ((crdC b).continuous.comp
    (hf.comp (continuous_const.sub (continuous_const.mul continuous_id)))))).bddAbove

lemma Mf_nonempty (b : Burger) (r : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) :
    ((fun u : ℝ => crd b (f t) - crd b (f (t - r * u))) '' Icc 0 1).Nonempty :=
  ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩

lemma coneR_iff_Mf {f : ℝ → ℝ × ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    coneR f r t ↔ ∀ b, Mf b r f t ≤ 0 := by
  constructor
  · intro h b
    refine csSup_le (Mf_nonempty b r f t) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hs := h (t - r * u) ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    simp only [InCone] at hs
    cases b
    · show (f t).2 - (f (t - r * u)).2 ≤ 0; linarith [hs.2]
    · show (f t).1 - (f (t - r * u)).1 ≤ 0; linarith [hs.1]
  · intro h s hs
    have key : ∀ b, crd b (f t) ≤ crd b (f s) := by
      intro b
      rcases eq_or_lt_of_le hr with hr0 | hr0
      · have : s = t := le_antisymm hs.2 (by rw [← hr0] at hs; linarith [hs.1])
        rw [this]
      · have hu : (t - s) / r ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs.2]) hr0.le, (div_le_one hr0).2 (by linarith [hs.1])⟩
        have h1 := le_csSup (Mf_bdd hf b r t) ⟨_, hu, rfl⟩
        have e : t - r * ((t - s) / r) = s := by field_simp; ring
        simp only [e] at h1
        have := h b
        unfold Mf at this
        linarith
    exact ⟨key .H, key .C⟩

lemma condS_iff_Mf {f : ℝ → ℝ × ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (t δ : ℝ) :
    (∀ s ∈ Icc (t - r) t, ∀ b, crd b (f t) < crd b (f s) + δ) ↔ ∀ b, Mf b r f t < δ := by
  constructor
  · intro h b
    have hc : IsCompact ((fun u : ℝ => crd b (f t) - crd b (f (t - r * u))) '' Icc 0 1) :=
      isCompact_Icc.image (continuous_const.sub ((crdC b).continuous.comp
        (hf.comp (continuous_const.sub (continuous_const.mul continuous_id)))))
    obtain ⟨u, hu, hmax⟩ := hc.sSup_mem (Mf_nonempty b r f t)
    unfold Mf
    rw [← hmax]
    have := h (t - r * u) ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩ b
    show crd b (f t) - crd b (f (t - r * u)) < δ
    linarith
  · intro h s hs b
    rcases eq_or_lt_of_le hr with hr0 | hr0
    · have : s = t := le_antisymm hs.2 (by rw [← hr0] at hs; linarith [hs.1])
      rw [this]
      have := le_csSup (Mf_bdd hf b r t) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have := h b
      simp only [mul_zero, sub_zero, sub_self] at *
      unfold Mf at *
      linarith
    · have hu : (t - s) / r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.2]) hr0.le, (div_le_one hr0).2 (by linarith [hs.1])⟩
      have h1 := le_csSup (Mf_bdd hf b r t) ⟨_, hu, rfl⟩
      have e : t - r * ((t - s) / r) = s := by field_simp; ring
      simp only [e] at h1
      have := h b
      unfold Mf at this
      linarith

lemma continuous_Mf {f : ℝ → ℝ × ℝ} (hf : Continuous f) (b : Burger) (r : ℝ) :
    Continuous (Mf b r f) := by
  unfold Mf
  refine isCompact_Icc.continuous_sSup (f := fun t u => crd b (f t) - crd b (f (t - r * u))) ?_
  exact ((crdC b).continuous.comp (hf.comp continuous_fst)).sub ((crdC b).continuous.comp
    (hf.comp (continuous_fst.sub (continuous_const.mul continuous_snd))))

/-! ### Paths on `[−T, T]` -/

variable {T : ℝ} (hT : -T ≤ T)

/-- Extension of a path on `[−T,T]` to `ℝ` by clamping. -/
def ext (γ : C(Icc (-T) T, ℝ × ℝ)) (t : ℝ) : ℝ × ℝ := γ (Set.projIcc (-T) T hT t)

lemma continuous_ext_joint :
    Continuous fun q : C(Icc (-T) T, ℝ × ℝ) × ℝ => ext hT q.1 q.2 :=
  continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := hT)).comp continuous_snd))

lemma continuous_ext (γ : C(Icc (-T) T, ℝ × ℝ)) : Continuous (ext hT γ) :=
  γ.continuous.comp continuous_projIcc

lemma continuous_Mf_joint (b : Burger) (r : ℝ) :
    Continuous fun q : C(Icc (-T) T, ℝ × ℝ) × ℝ => Mf b r (ext hT q.1) q.2 := by
  unfold Mf
  refine isCompact_Icc.continuous_sSup
    (f := fun (q : C(Icc (-T) T, ℝ × ℝ) × ℝ) u => crd b (ext hT q.1 q.2) -
      crd b (ext hT q.1 (q.2 - r * u))) ?_
  have h1 := continuous_ext_joint hT
  refine ((crdC b).continuous.comp (h1.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_fst)))).sub
    ((crdC b).continuous.comp (h1.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub (continuous_const.mul continuous_snd)))))

/-- A cone time with excursion `≥ r` in `[a, b']`. -/
def Etau (a b' r : ℝ) : Set C(Icc (-T) T, ℝ × ℝ) :=
  {γ | ∃ t ∈ Icc a b', ∀ b, Mf b r (ext hT γ) t ≤ 0}

lemma isClosed_Etau (a b' r : ℝ) : IsClosed (Etau hT a b' r) := by
  have : Etau hT a b' r = Prod.fst '' {q : C(Icc (-T) T, ℝ × ℝ) × Icc a b' |
      ∀ b, Mf b r (ext hT q.1) q.2 ≤ 0} := by
    ext γ
    simp only [Etau, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, Subtype.exists, exists_prop]
  rw [this]
  refine isClosedMap_fst_of_compactSpace _ ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun b => isClosed_le ?_ continuous_const
  exact (continuous_Mf_joint hT b r).comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd))

/-- Observation 3: every strict `δ₂`-approximate cone time in `[a,b]` is `ζ`-close to a true one. -/
def ZbarProp (a b r δ2 ζ : ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc a b, (∀ c, Mf c r f t < δ2) → ∃ s ∈ Icc a b, |s - t| ≤ ζ ∧ ∀ c, Mf c r f s ≤ 0

def EZb (a b r δ2 ζ : ℝ) : Set C(Icc (-T) T, ℝ × ℝ) := {γ | ZbarProp a b r δ2 ζ (ext hT γ)}

lemma isClosed_EZb (a b r δ2 ζ : ℝ) : IsClosed (EZb hT a b r δ2 ζ) := by
  set W : Set (C(Icc (-T) T, ℝ × ℝ) × Icc a b) := Prod.fst '' {q :
      (C(Icc (-T) T, ℝ × ℝ) × Icc a b) × Icc a b |
      |(q.2 : ℝ) - q.1.2| ≤ ζ ∧ ∀ c, Mf c r (ext hT q.1.1) q.2 ≤ 0}
  have hW : IsClosed W := by
    have hc1 : Continuous fun q : (C(Icc (-T) T, ℝ × ℝ) × Icc a b) × Icc a b =>
        |(q.2 : ℝ) - q.1.2| :=
      continuous_abs.comp ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    have hc2 : ∀ c, Continuous fun q : (C(Icc (-T) T, ℝ × ℝ) × Icc a b) × Icc a b =>
        Mf c r (ext hT q.1.1) q.2 := fun c =>
      (continuous_Mf_joint hT c r).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    refine isClosedMap_fst_of_compactSpace _ ?_
    have e : {q : (C(Icc (-T) T, ℝ × ℝ) × Icc a b) × Icc a b |
        |(q.2 : ℝ) - q.1.2| ≤ ζ ∧ ∀ c, Mf c r (ext hT q.1.1) q.2 ≤ 0} =
        {q | |(q.2 : ℝ) - q.1.2| ≤ ζ} ∩ ⋂ c, {q | Mf c r (ext hT q.1.1) q.2 ≤ 0} := by
      ext q; simp
    rw [e]
    exact (isClosed_le hc1 continuous_const).inter
      (isClosed_iInter fun c => isClosed_le (hc2 c) continuous_const)
  set O : Set (C(Icc (-T) T, ℝ × ℝ) × Icc a b) :=
    {q | ∀ c, Mf c r (ext hT q.1) q.2 < δ2} ∩ Wᶜ
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ hW.isOpen_compl
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun c => isOpen_lt ?_ continuous_const
    exact (continuous_Mf_joint hT c r).comp (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))
  have : (EZb hT a b r δ2 ζ)ᶜ = Prod.fst '' O := by
    ext γ
    constructor
    · intro hγ
      have hγ' : ¬ ZbarProp a b r δ2 ζ (ext hT γ) := hγ
      unfold ZbarProp at hγ'
      push Not at hγ'
      obtain ⟨t, ht, hlt, hno⟩ := hγ'
      refine ⟨(γ, ⟨t, ht⟩), ⟨hlt, ?_⟩, rfl⟩
      rintro ⟨⟨q, s⟩, ⟨hs1, hs2⟩, hq⟩
      have hq1 : q = (γ, ⟨t, ht⟩) := hq
      subst hq1
      obtain ⟨c, hc⟩ := hno s.1 s.2 hs1
      exact absurd (hs2 c) (not_le.2 hc)
    · rintro ⟨q, ⟨hlt, hnW⟩, rfl⟩ hz
      obtain ⟨s, hs, hst, hc⟩ := hz q.2.1 q.2.2 hlt
      exact hnW ⟨(q, ⟨s, hs⟩), ⟨hst, hc⟩, rfl⟩
  rw [← isOpen_compl_iff, this]
  exact isOpenMap_fst _ hO

/-- A modulus of continuity on `[c, d]`. -/
def Eeq (c d w ζ : ℝ) : Set C(Icc (-T) T, ℝ × ℝ) :=
  {γ | ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, |t - s| ≤ ζ → ‖ext hT γ t - ext hT γ s‖ ≤ w}

lemma isClosed_Eeq (c d w ζ : ℝ) : IsClosed (Eeq hT c d w ζ) := by
  simp only [Eeq, Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun s =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact continuous_norm.comp ((continuous_eval_const _).sub (continuous_eval_const _))

/-! ### The compactness argument (observation 3) -/

lemma zbar_exists {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a b r : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ k : ℕ, ZbarProp a b r (1 / ((k : ℝ) + 1)) ζ f := by
  by_contra hcon
  push Not at hcon
  simp only [ZbarProp, not_forall, not_exists, not_and] at hcon
  choose t ht hlt hno using hcon
  obtain ⟨t0, ht0, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have hM : ∀ c, Mf c r f t0 ≤ 0 := by
    intro c
    have h1 : Tendsto (fun k => Mf c r f (t (φ k))) atTop (𝓝 (Mf c r f t0)) :=
      ((continuous_Mf hf c r).tendsto t0).comp hlim
    have h2 : Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => (hlt (φ k) c).le)
  have hclose : ∀ᶠ k in atTop, |t0 - t (φ k)| ≤ ζ := by
    have := (hlim.sub_const t0).abs
    simp only [sub_self, abs_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hζ)] with k hk
    rw [abs_sub_comm]; exact hk.le
  obtain ⟨k, hk⟩ := hclose.exists
  obtain ⟨c, hc⟩ := hno (φ k) t0 ht0 hk
  exact hc (hM c)

/-! ### Choosing deterministic constants -/

lemma exists_good_param {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℕ → Set Ω} (hmono : Monotone F) (hm : ∀ k, NullMeasurableSet (F k) P)
    (hfull : ∀ᵐ ω ∂P, ∃ k, ω ∈ F k) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, P (F k)ᶜ < ENNReal.ofReal ε := by
  have hanti : Antitone fun k => (F k)ᶜ := fun i j hij => Set.compl_subset_compl.2 (hmono hij)
  have h := tendsto_measure_iInter_atTop (μ := P) (fun k => (hm k).compl) hanti
    ⟨0, measure_ne_top _ _⟩
  have h0 : P (⋂ k, (F k)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hfull)
    simp only [Set.mem_iInter, Set.mem_compl_iff] at hω
    simp only [Set.mem_ofPred_eq, not_exists]
    exact hω
  rw [h0] at h
  exact (h.eventually (gt_mem_nhds (by simp [hε]))).exists

end PS
end GMS
