import GMSConeTimes.RVBasic

/-!
# §6.1: cells, past/future independence and the endpoint (for `prop-J-reg-var`)

Conventions as in §5.4: the past is `X(1−n, 0)` (the event `J'_n = Jp n`), the future is the
word `X(1−n−L, −n)`, which is `wL (tr (−n) X) L`.

* `cidx`: the cell index `min K ⌊x/h⌋₊`; `integral_cells`, `sum_cells`.
* `meas_inter_fut`: independence of past and future.
* `lower_cell`, `upper_cell`: the two inclusions for `J'_{n+L}` given a cell of pasts.
* `endpoint_bounds`: `cO_b ≤ √n · Zⁿ_b(−1) ≤ cO_b + cF` on `J'_n` (no `F` in `Y`).
* `tail_bound`: `P(∃ b, A√L < #b-burgers of X(1−L,0)) ≤ C₁ e^{−C₂ A}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

variable {p : unitInterval}

/-! ### Cells -/

/-- The cell index of `x ≥ 0`: `min K ⌊x/h⌋₊`. -/
def cidx (K : ℕ) (h x : ℝ) : ℕ := min K ⌊x / h⌋₊

lemma cidx_le (K : ℕ) (h x : ℝ) : cidx K h x ≤ K := min_le_left _ _

lemma cidx_low {K : ℕ} {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : (cidx K h x : ℝ) * h ≤ x := by
  have h1 : (cidx K h x : ℝ) ≤ ⌊x / h⌋₊ := by exact_mod_cast min_le_right _ _
  have h2 : (⌊x / h⌋₊ : ℝ) ≤ x / h := Nat.floor_le (div_nonneg hx hh.le)
  have := (le_div_iff₀ hh).1 (h1.trans h2)
  linarith

lemma cidx_high {K : ℕ} {h x : ℝ} (hh : 0 < h) (hi : cidx K h x < K) :
    x < ((cidx K h x : ℝ) + 1) * h := by
  have he : cidx K h x = ⌊x / h⌋₊ := by
    unfold cidx at hi ⊢
    rcases le_total K ⌊x / h⌋₊ with h' | h'
    · rw [min_eq_left h'] at hi; omega
    · exact min_eq_right h'
  rw [he]
  have := Nat.lt_floor_add_one (x / h)
  rw [div_lt_iff₀ hh] at this
  linarith

/-- The point with coordinates `f b`. -/
def vecB (f : Burger → ℝ) : ℝ × ℝ := (f .H, f .C)

lemma crd_vecB (f : Burger → ℝ) (b : Burger) : crd b (vecB f) = f b := by cases b <;> rfl

/-- Coordinates of a cell index pair. -/
def sel (c : ℕ × ℕ) : Burger → ℕ
  | .H => c.1
  | .C => c.2

lemma integral_cells {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [DecidableEq ι] (s : Finset ι) (idx : α → ι) {S : Set α} (hS : MeasurableSet S)
    (hidx : ∀ c, MeasurableSet (idx ⁻¹' {c})) (hcov : ∀ x ∈ S, idx x ∈ s) (φ : ι → ℝ) :
    ∫ x in S, φ (idx x) ∂μ = ∑ c ∈ s, φ c * (μ (S ∩ idx ⁻¹' {c})).toReal := by
  have hU : S = ⋃ c ∈ s, S ∩ idx ⁻¹' {c} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    exact ⟨fun hx => ⟨idx x, hcov x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : Set.PairwiseDisjoint (↑s) (fun c => S ∩ idx ⁻¹' {c}) := by
    intro c _ c' _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    have h1 : idx x = c := hx.2
    have h2 : idx x = c' := hx'.2
    rw [← h1, ← h2]
  have hpiece : ∀ c, ∫ x in S ∩ idx ⁻¹' {c}, φ (idx x) ∂μ = φ c * (μ (S ∩ idx ⁻¹' {c})).toReal :=
    fun c => by
      rw [setIntegral_congr_fun (hS.inter (hidx c)) (g := fun _ => φ c) (fun x hx => by
        simp only; rw [show idx x = c from hx.2])]
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have hint : ∀ c ∈ s, IntegrableOn (fun x => φ (idx x)) (S ∩ idx ⁻¹' {c}) μ := fun c _ => by
    refine (integrableOn_const (C := φ c) (measure_ne_top _ _)).congr_fun
      (fun x hx => ?_) (hS.inter (hidx c))
    simp only; rw [show idx x = c from hx.2]
  conv_lhs => rw [hU]
  rw [integral_biUnion_finset s (fun c _ => hS.inter (hidx c)) hd hint]
  exact Finset.sum_congr rfl fun c _ => hpiece c

lemma sum_cells {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [DecidableEq ι] (s : Finset ι) (idx : α → ι) {S : Set α} (hS : MeasurableSet S)
    (hidx : ∀ c, MeasurableSet (idx ⁻¹' {c})) (hcov : ∀ x ∈ S, idx x ∈ s) {T : Set α}
    (hT : MeasurableSet T) :
    (μ (S ∩ T)).toReal = ∑ c ∈ s, (μ (S ∩ idx ⁻¹' {c} ∩ T)).toReal := by
  have hU : S ∩ T = ⋃ c ∈ s, S ∩ idx ⁻¹' {c} ∩ T := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    exact ⟨fun ⟨hx, hxT⟩ => ⟨idx x, hcov x hx, ⟨hx, rfl⟩, hxT⟩, fun ⟨_, _, ⟨hx, _⟩, hxT⟩ =>
      ⟨hx, hxT⟩⟩
  have hd : Set.PairwiseDisjoint (↑s) (fun c => S ∩ idx ⁻¹' {c} ∩ T) := by
    intro c _ c' _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    have h1 : idx x = c := hx.1.2
    have h2 : idx x = c' := hx'.1.2
    rw [← h1, ← h2]
  rw [hU, measure_biUnion_finset hd (fun c _ => (hS.inter (hidx c)).inter hT),
    ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]

lemma measurable_window_fun {β : Type*} [MeasurableSpace β] (φ : Reduced → β) (a b : ℤ) :
    Measurable fun X : Seq => φ (window X a b) :=
  fun S _ => (depOn_window (a := a) (b := b) (fun r => φ r ∈ S)).measurableSet

lemma depOn_window_fun {β : Type*} (φ : Reduced → β) (n : ℕ) (S : Set β) :
    DepOn (Finset.Icc (1 - (n : ℤ)) 0) {X : Seq | φ (window X (1 - n) 0) ∈ S} :=
  depOn_window (fun r => φ r ∈ S)

/-! ### Past and future -/

lemma fut_eq (X : Seq) (n L : ℕ) :
    wL (tr (-(n : ℤ)) X) L = window X (1 - ((n + L : ℕ) : ℤ)) (-(n : ℤ)) := by
  show window (tr (-(n : ℤ)) X) (1 - (L : ℤ)) 0 = _
  rw [window_tr]
  congr 1 <;> push_cast <;> ring

lemma meas_inter_fut {n L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 - (n : ℤ)) 0) C)
    (Q : Reduced → Prop) :
    mu p (C ∩ {X | Q (wL (tr (-(n : ℤ)) X) L)}) = mu p C * mu p {X | Q (wL X L)} := by
  have e : {X : Seq | Q (wL (tr (-(n : ℤ)) X) L)} =
      {X | Q (window X (1 - ((n + L : ℕ) : ℤ)) (-(n : ℤ)))} := by
    ext X; simp only [Set.mem_ofPred_eq, fut_eq]
  rw [e, indep_inter p ?_ hC (depOn_window Q)]
  · congr 1
    have := measure_window_shift (p := p) Q (1 - (L : ℤ)) 0 (-(n : ℤ))
    rw [show (1 - (L : ℤ)) + -(n : ℤ) = 1 - ((n + L : ℕ) : ℤ) by push_cast; ring,
      show (0 : ℤ) + -(n : ℤ) = -(n : ℤ) by ring] at this
    exact this
  · refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Icc] at hx hy
    omega

lemma Jp_split (X : Seq) (n L : ℕ) :
    wL X (n + L) = reduce (segment X (1 - ((n + L : ℕ) : ℤ)) (-(n : ℤ)) ++ segment X (1 - n) 0) :=
  window_split' X (by omega)

lemma fut_reduce (X : Seq) (n L : ℕ) :
    reduce (segment X (1 - ((n + L : ℕ) : ℤ)) (-(n : ℤ))) = wL (tr (-(n : ℤ)) X) L := by
  rw [fut_eq]; rfl

lemma Jp_mono {n N : ℕ} (h : n ≤ N) : Jp N ⊆ Jp n := by
  intro X hX
  have hX' : tr 1 X ∈ Jn N := by rw [Jp_eq] at hX; exact hX
  have : tr 1 X ∈ Jn n := Jn_sub_Jm h hX'
  rw [Jp_eq]; exact this

/-- Lower inclusion for one cell. -/
lemma lower_cell {n L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 - (n : ℤ)) 0) C)
    (hCJ : C ⊆ Jp n) {g : ℝ × ℝ}
    (hg : ∀ X ∈ C, ∀ b, crd b g * √(L : ℝ) ≤ cO (window X (1 - n) 0) b) :
    (mu p C).toReal * (mu p (UpW L g)).toReal ≤ (mu p (C ∩ Jp (n + L))).toReal := by
  have e : UpW L g = {X | (fun w => ∀ b, (cB w b : ℝ) ≤ crd b g * √(L : ℝ)) (wL X L)} := rfl
  rw [e, ← ENNReal.toReal_mul, ← meas_inter_fut hC (fun w => ∀ b, (cB w b : ℝ) ≤ crd b g * √(L : ℝ))]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X ⟨hXC, hU⟩ => ⟨hXC, ?_⟩)
  have h0 := hCJ hXC
  have hmn : n ≤ n + L := by omega
  have := J_of_future (X := X) hmn (a := g) h0 (by rw [Nat.add_sub_cancel_left]; exact hg X hXC)
    (by rw [Nat.add_sub_cancel_left]; exact hU)
  exact this

/-- The tail event for the future. -/
def TailE (L : ℕ) (A : ℝ) : Set Seq := {X | ∃ b, A * √(L : ℝ) < cB (wL X L) b}

/-- Upper inclusion for one cell. -/
lemma upper_cell {n L : ℕ} {C : Set Seq} (hC : DepOn (Finset.Icc (1 - (n : ℤ)) 0) C)
    {u : ℝ × ℝ} {A : ℝ}
    (hu : ∀ X ∈ C, ∀ b, ((cO (window X (1 - n) 0) b : ℝ) + cF (window X (1 - n) 0) ≤
      crd b u * √(L : ℝ)) ∨ A ≤ crd b u) :
    (mu p (C ∩ Jp (n + L))).toReal ≤
      (mu p C).toReal * ((mu p (UpW L u)).toReal + (mu p (TailE L A)).toReal) := by
  set Q : Reduced → Prop := fun w => (∀ b, (cB w b : ℝ) ≤ crd b u * √(L : ℝ)) ∨
    ∃ b, A * √(L : ℝ) < cB w b
  have hQ : mu p {X | Q (wL X L)} ≤ mu p (UpW L u) + mu p (TailE L A) :=
    (measure_mono (show {X | Q (wL X L)} ⊆ UpW L u ∪ TailE L A from fun X hX => hX)).trans
      (measure_union_le _ _)
  have h1 : mu p (C ∩ Jp (n + L)) ≤ mu p (C ∩ {X | Q (wL (tr (-(n : ℤ)) X) L)}) := by
    refine measure_mono fun X ⟨hXC, hJ⟩ => ⟨hXC, ?_⟩
    have hJ' : (wL X (n + L)).burgers = [] := hJ
    rw [Jp_split] at hJ'
    have hb := fun b => noBurger_imp _ _ hJ' b
    simp only [fut_reduce] at hb
    simp only [Set.mem_ofPred_eq, Q]
    by_cases ht : ∃ b, A * √(L : ℝ) < cB (wL (tr (-(n : ℤ)) X) L) b
    · exact Or.inr ht
    · push Not at ht
      refine Or.inl fun b => ?_
      have hb' : (cB (wL (tr (-(n : ℤ)) X) L) b : ℝ) ≤
          cO (window X (1 - n) 0) b + cF (window X (1 - n) 0) := by exact_mod_cast hb b
      rcases hu X hXC b with h | h
      · exact hb'.trans h
      · exact (ht b).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  rw [meas_inter_fut hC Q] at h1
  have h2 := h1.trans (mul_le_mul_right hQ _)
  have h3 := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3

/-! ### The endpoint -/

lemma negHalf_tNeg (γ : PathT) : negHalf γ tNeg = γ tNeg := by
  rw [negHalf_apply]
  congr 1

lemma endpoint_bounds {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (h0 : (window X (1 - n) 0).burgers = []) (b : Burger) :
    (cO (window X (1 - n) 0) b : ℝ) ≤ √(n : ℝ) * crd b (ZnPath n X 1 tNeg) ∧
      √(n : ℝ) * crd b (ZnPath n X 1 tNeg) ≤
        cO (window X (1 - n) 0) b + cF (window X (1 - n) 0) := by
  have hm : |(-(n : ℤ))| ≤ n := by simp
  have e := dB_Zn hn hX hm b
  have ht : (⟨((-(n : ℤ) : ℤ) : ℝ) / n, mem_Icc_div hn hm⟩ : Set.Icc (-1 : ℝ) 1) = tNeg := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    apply Subtype.ext
    simp [tNeg, this.ne']
  rw [ht] at e
  rw [← e]
  exact Dm_bounds hX b n h0

/-! ### Tails of the future -/

lemma tail_bound : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ A : ℝ, 0 < A → ∀ L : ℕ, 1 ≤ L →
    (mu p (TailE L A)).toReal ≤ C₁ * Real.exp (-C₂ * A) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hwl⟩ := Sheffield.wordlength p
  refine ⟨C₁, C₂, hC₁, hC₂, fun A hA L hL => ?_⟩
  have hsub : TailE L A ⊆ {X | A * √(L : ℝ) < ((wL X L).length : ℝ)} := by
    rintro X ⟨b, hb⟩
    have h1 := cB_add_cO_add_cF_le (wL X L) b
    have h2 : (cB (wL X L) b : ℝ) ≤ (wL X L).length := by exact_mod_cast (by omega :
      cB (wL X L) b ≤ (wL X L).length)
    exact hb.trans_le h2
  have e := measure_window_shift (p := p) (fun r => A * √(L : ℝ) < (r.length : ℝ)) 1 L (-(L : ℤ))
  rw [show (1 : ℤ) + -(L : ℤ) = 1 - L by ring, show (L : ℤ) + -(L : ℤ) = 0 by ring] at e
  have h3 : mu p (TailE L A) ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * A)) := by
    refine (measure_mono hsub).trans ?_
    have : mu p {X | A * √(L : ℝ) < ((wL X L).length : ℝ)} =
        mu p {X | A * √(L : ℝ) < ((window X 1 L).length : ℝ)} := e
    rw [this]
    refine (measure_mono (show {X : Seq | A * √(L : ℝ) < ((window X 1 L).length : ℝ)} ⊆
      {X | ∃ i ∈ Finset.Icc 1 L, A * √(L : ℝ) < ((window X 1 i).length : ℝ)} from
        fun X hX => ⟨L, Finset.mem_Icc.2 ⟨hL, le_rfl⟩, hX⟩)).trans (hwl A hA L hL)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

end PS
end GMS
