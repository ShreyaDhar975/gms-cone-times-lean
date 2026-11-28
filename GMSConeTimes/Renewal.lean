import Mathlib

/-!
# Renewal processes (§3.3: Lemmas `prop-renewal-relation`, …)

Setting of Lemma `prop-few-renewal`: `(Y_j)` i.i.d. positive-integer-valued, `S_m = Σ_{j<m} Y_j`
(so `S_0 = 0`; the paper's `S_m = Σ_{j=1}^m Y_j`), `E_i = {i = S_m for some m}`.
-/

open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

namespace GMS.Renewal

/-- Partial sums `S_m = y_0 + ⋯ + y_{m-1}`. -/
def S (y : ℕ → ℕ) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, y j

/-- The shifted sequence `j ↦ y (m + j)`. -/
def shift (m : ℕ) (y : ℕ → ℕ) : ℕ → ℕ := fun j => y (m + j)

/-- The renewal event `{∃ m, S_m = i}` for a deterministic sequence. -/
def Hits (i : ℕ) : Set (ℕ → ℕ) := {y | ∃ m, S y m = i}

lemma S_add (y : ℕ → ℕ) (m k : ℕ) : S y (m + k) = S y m + S (shift m y) k := by
  unfold S shift
  rw [Finset.sum_range_add]

lemma S_strictMono {y : ℕ → ℕ} (hy : ∀ j, 1 ≤ y j) : StrictMono (S y) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  simp only [S, Finset.sum_range_succ]
  have := hy m
  omega

lemma measurable_S (m : ℕ) : Measurable fun y : ℕ → ℕ => S y m := by
  unfold S; fun_prop

lemma measurable_shift (m : ℕ) : Measurable (shift m) := by
  unfold shift; fun_prop

lemma measurableSet_hits (i : ℕ) : MeasurableSet (Hits i) := by
  have : Hits i = ⋃ m, (fun y => S y m) ⁻¹' {i} := by ext y; simp [Hits]
  rw [this]
  exact MeasurableSet.iUnion fun m => measurable_S m (measurableSet_singleton i)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℕ}

/-- The sequence `ω ↦ (Y_j ω)_j`. -/
def seq (Y : ℕ → Ω → ℕ) (ω : Ω) : ℕ → ℕ := fun j => Y j ω

lemma measurable_seq (hY : ∀ j, Measurable (Y j)) : Measurable (seq Y) :=
  measurable_pi_iff.mpr hY

/-- For an i.i.d. sequence, the shifted sequence has the same law. -/
lemma map_shift_seq (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (m : ℕ) :
    P.map (fun ω => shift m (seq Y ω)) = P.map (seq Y) := by
  have h1 := hind.map_fun_eq_infinitePi_map hY
  have hind' : iIndepFun (fun j => Y (m + j)) P :=
    hind.precomp (g := fun j => m + j) (fun a b h => by simpa using h)
  have h2 := hind'.map_fun_eq_infinitePi_map (fun j => hY (m + j))
  have : (fun ω => shift m (seq Y ω)) = fun ω j => Y (m + j) ω := rfl
  have hs : seq Y = fun ω j => Y j ω := rfl
  rw [this, h2, hs, h1]
  congr 1
  funext j
  rw [(hid (m + j)).map_eq, (hid j).map_eq]

/-- The first `m` variables are independent of the shifted sequence. -/
lemma indep_prefix_shift (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) (m : ℕ) :
    IndepFun (fun ω => S (seq Y ω) m) (fun ω => shift m (seq Y ω)) P := by
  have h := hind.indepFun_set {j | j < m} {j | m ≤ j}
    (Set.disjoint_left.mpr fun j h1 h2 => by simp at h1 h2; omega) hY
  have hf : Measurable fun x : ({j | j < m} : Set ℕ) → ℕ =>
      ∑ j ∈ (Finset.range m).attach, x ⟨j.1, Finset.mem_range.mp j.2⟩ := by fun_prop
  have hg : Measurable fun x : ({j | m ≤ j} : Set ℕ) → ℕ =>
      fun j : ℕ => x ⟨m + j, by simp⟩ := by fun_prop
  have := h.comp hf hg
  convert this using 1
  · funext ω
    simp only [Function.comp_apply, S, seq]
    exact (Finset.sum_attach _ (fun j => Y j ω)).symm
  · rfl

/-- Key renewal identity: `P(∃ m, S_m = a and (Y_{m+j})_j ∈ G) = P(E_a) · P(Y ∈ G)`. -/
lemma measure_hit_shift (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) (a : ℕ)
    {G : Set (ℕ → ℕ)} (hG : MeasurableSet G) :
    P {ω | ∃ m, S (seq Y ω) m = a ∧ shift m (seq Y ω) ∈ G} =
      P (seq Y ⁻¹' Hits a) * P (seq Y ⁻¹' G) := by
  have hmS : ∀ m, Measurable fun ω => S (seq Y ω) m := fun m =>
    (measurable_S m).comp (measurable_seq hY)
  have hmsh : ∀ m, Measurable fun ω => shift m (seq Y ω) := fun m =>
    (measurable_shift m).comp (measurable_seq hY)
  have hdisj : ∀ (A : ℕ → Set Ω), (∀ m, A m ⊆ {ω | S (seq Y ω) m = a}) →
      Pairwise (Function.onFun Disjoint A) := by
    intro A hA m m' hmm'
    refine Set.disjoint_left.mpr fun ω h1 h2 => hmm' ?_
    have e1 := hA m h1
    have e2 := hA m' h2
    exact (S_strictMono (fun j => hpos j ω)).injective (e1.trans e2.symm)
  have hU : {ω | ∃ m, S (seq Y ω) m = a ∧ shift m (seq Y ω) ∈ G} =
      ⋃ m, ({ω | S (seq Y ω) m = a} ∩ (fun ω => shift m (seq Y ω)) ⁻¹' G) := by
    ext ω; simp
  have hE : seq Y ⁻¹' Hits a = ⋃ m, {ω | S (seq Y ω) m = a} := by
    ext ω; simp [Hits]
  have hmeasA : ∀ m, MeasurableSet {ω | S (seq Y ω) m = a} := fun m =>
    hmS m (measurableSet_singleton a)
  rw [hU, hE, measure_iUnion (hdisj _ fun m => inter_subset_left)
      (fun m => (hmeasA m).inter (hmsh m hG)),
    measure_iUnion (hdisj _ fun m => subset_rfl) hmeasA, ← ENNReal.tsum_mul_right]
  congr 1
  funext m
  have hind_m := indep_prefix_shift hY hind m
  rw [show {ω | S (seq Y ω) m = a} = (fun ω => S (seq Y ω) m) ⁻¹' {a} from rfl,
    hind_m.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a) hG]
  congr 1
  have := map_shift_seq hY hind hid m
  rw [← Measure.map_apply (hmsh m) hG, this, Measure.map_apply (measurable_seq hY) hG]

/-- On `{S_m = a}`, hitting `b > a` is the same as the shifted sequence hitting `b − a`. -/
lemma hits_iff_shift {y : ℕ → ℕ} (hy : ∀ j, 1 ≤ y j) {m a b : ℕ} (hm : S y m = a)
    (hab : a ≤ b) : y ∈ Hits b ↔ shift m y ∈ Hits (b - a) := by
  constructor
  · rintro ⟨m', hm'⟩
    have hle : m ≤ m' := by
      by_contra h
      have := (S_strictMono hy) (not_le.mp h)
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨k, by rw [S_add] at hm'; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨m + k, by rw [S_add]; omega⟩

/-- **Lemma `prop-renewal-relation`**: for `0 = i_0 < i_1 < ⋯ < i_n`,
`P(⋂_k E_{i_k}) = ∏_k P(E_{i_k − i_{k−1}})`. The increasing sequence is given as a list of
positive gaps `d_k = i_k − i_{k−1}`, so `i_k = d_1 + ⋯ + d_k`.

FAITHFULNESS NOTE: the paper requires `Y_j` positive-integer-valued; we assume `1 ≤ Y_j`
everywhere (equivalent up to a null set). -/
theorem renewal_relation (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hpos : ∀ j ω, 1 ≤ Y j ω) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, 1 ≤ d) →
      P (seq Y ⁻¹' {y | ∀ k < ds.length, y ∈ Hits (ds.take (k + 1)).sum}) =
        (ds.map fun d => P (seq Y ⁻¹' Hits d)).prod
  | [], _ => by simp
  | d :: ds, hds => by
    have hd : 1 ≤ d := hds d (by simp)
    have ih := renewal_relation hY hind hid hpos ds (fun x hx => hds x (by simp [hx]))
    set G : Set (ℕ → ℕ) := {y | ∀ k < ds.length, y ∈ Hits (ds.take (k + 1)).sum}
    have hG : MeasurableSet G := by
      have : G = ⋂ k ∈ Finset.range ds.length, Hits (ds.take (k + 1)).sum := by
        ext y; simp [G]
      rw [this]
      exact Finset.measurableSet_biInter _ fun k _ => measurableSet_hits _
    have hset : seq Y ⁻¹' {y | ∀ k < (d :: ds).length, y ∈ Hits ((d :: ds).take (k + 1)).sum} =
        {ω | ∃ m, S (seq Y ω) m = d ∧ shift m (seq Y ω) ∈ G} := by
      ext ω
      simp only [mem_preimage, Set.mem_ofPred_eq, List.length_cons]
      constructor
      · intro h
        obtain ⟨m, hm⟩ := h 0 (by omega)
        simp only [zero_add, List.take_succ_cons, List.take_zero, List.sum_cons,
          List.sum_nil, add_zero] at hm
        refine ⟨m, hm, fun k hk => ?_⟩
        have := h (k + 1) (by omega)
        simp only [List.take_succ_cons, List.sum_cons] at this
        rw [hits_iff_shift (y := seq Y ω) (fun j => hpos j ω) hm (by omega)] at this
        simpa using this
      · rintro ⟨m, hm, hG'⟩ k hk
        rcases k with _ | k
        · exact ⟨m, by simpa using hm⟩
        · simp only [List.take_succ_cons, List.sum_cons]
          rw [hits_iff_shift (y := seq Y ω) (fun j => hpos j ω) hm (by omega)]
          simpa using hG' k (by omega)
    rw [hset, measure_hit_shift hY hind hid hpos d hG, List.map_cons, List.prod_cons]
    congr 1

end GMS.Renewal
