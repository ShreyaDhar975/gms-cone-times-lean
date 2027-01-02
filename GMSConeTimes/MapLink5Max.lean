import GMSConeTimes.MapLink3Lit
import SheffieldHamburger.Proofs.Subexp

/-!
# Is `prop-max-cycle` vacuous for the random word? (No.)

* `gmsl_max_necessary`: necessary condition. If `∂P(i)` is a maximal simple cycle, then no
  same-type `F`-time `o ≠ i` has `P(i) ⊆ P(o)` and `φ_*(i) ≤ φ(o)`. Otherwise `∂P(o)` would be
  a competitor: it shares an edge with `∂P(i)` by `gmsl_L_nest`.
* `gmsl_unit_bubble_max`: sufficient condition. If `X_k` is a burger and `X_{k+1} = F`, the
  one-edge bubble `P(k+1) = {k}` has a maximal boundary. The cut component of `k` with respect
  to any cycle through `k` is `{k}`, so a competitor must have inside `{k}`.
* **`gmsl_ae_max_exists`**: for `p > 0`, `μ_p`-a.s. there are infinitely many `F`-times `i` with
  `∂P(i)` a maximal simple cycle (second Borel–Cantelli on the pattern `C F` at `(2j, 2j+1)`).
  So `prop-max-cycle` (`gmsl_max_cycle`) is not vacuous for the random infinite map.
-/

open Sheffield Sheffield.Proved Set MeasureTheory ProbabilityTheory Filter

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical
open PS XA LP FK

variable {X : Seq}

local notation "WM" => wordMap X
local notation "WT" => wT X

/-- **Necessary condition for maximality of `∂P(i)`.** -/
theorem gmsl_max_necessary (hA : AllM X) {i : ℤ} (hi : IsFT X i)
    (hmax : IsMaxSimpleCycle WM WT Set.Finite (btype X (mOf X i))
      (bdrySet WM (Icc (mOf X i) (i - 1)))) :
    ∀ o, IsFT X o → X (mOf X o) = X (mOf X i) →
      Icc (mOf X i) (i - 1) ⊆ Icc (mOf X o) (o - 1) → phiStar X i ≤ mOf X o → o = i := by
  intro o ho hXo hsub hphi
  obtain ⟨-, -, hIn, -⟩ := gmsl_cone_loops_discrete hA hi
  obtain ⟨hsc', hty', hIn', -⟩ := gmsl_cone_loops_discrete hA ho
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.match
  have hbt : btype X (mOf X o) = btype X (mOf X i) := by
    rw [btype_eq hb, btype_eq (hXo.trans hb)]
  rw [hbt] at hty'
  have heq := hmax.2.2 _ hsc' hty' ((gmsl_L_nest hA hi ho hsub).2 hphi)
    (by rw [hIn, hIn']; exact hsub)
  have hI : Icc (mOf X o) (o - 1) = Icc (mOf X i) (i - 1) := by
    rw [← hIn, ← hIn', heq]
  have h1 := hi.lt; have h2 := ho.lt
  rw [Set.Icc_eq_Icc_iff (by omega)] at hI
  omega

lemma gmsl_unit_match {k : ℤ} {c : Burger} (hk : X k = .burger c) (hk1 : X (k + 1) = .flex) :
    IsMatch X k (k + 1) := by
  refine ⟨by omega, c, hk, ?_, fun n' h1 h2 => by omega⟩
  have : window X k (k + 1) = Reduced.empty := by
    unfold window
    rw [segment_eq_range, show (k + 1 - k + 1).toNat = 2 by omega]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append,
      List.map_cons, List.map_nil, Nat.cast_zero, add_zero, Nat.cast_one]
    rw [hk, hk1]
    cases c <;> rfl
  rw [this]; simp [Reduced.empty]

/-- **Sufficient condition: one-edge bubbles have maximal boundary.** -/
theorem gmsl_unit_bubble_max (hA : AllM X) {k : ℤ} {c : Burger} (hk : X k = .burger c)
    (hk1 : X (k + 1) = .flex) :
    IsFT X (k + 1) ∧ mOf X (k + 1) = k ∧
      IsMaxSimpleCycle WM WT Set.Finite (btype X (mOf X (k + 1)))
        (bdrySet WM (Icc (mOf X (k + 1)) (k + 1 - 1))) := by
  have hm := gmsl_unit_match hk hk1
  have hi : IsFT X (k + 1) := ⟨hk1, k, hm⟩
  have hmk : mOf X (k + 1) = k := mOf_eq hm
  refine ⟨hi, hmk, ?_⟩
  obtain ⟨hsc, hty, hIn, -⟩ := gmsl_cone_loops_discrete hA hi
  refine ⟨hsc, hty, fun C' hsc' hty' hne hsub => ?_⟩
  have hlk : loopNext X k = k := by
    have := loopNext_o hm hk1; rwa [add_sub_cancel_right] at this
  have hpk1 : FK.partner X (k - 1) = k := by
    unfold FK.partner; rw [sub_add_cancel, (mate_of_match hm).1]; ring
  have hpk : FK.partner X k = k - 1 := by
    have := partner_partner hA (k - 1); rwa [hpk1] at this
  have hαC' : ∀ d ∈ C', FK.partner X d ∈ C' := by
    intro d hd; have := hsc'.2.1 d hd; rwa [gmsl_word_alpha hA] at this
  -- `k ∈ C'`
  obtain ⟨d, hdC, hdC'⟩ := hne
  rw [gmsl_mem_bdry hA, hmk, add_sub_cancel_right, Icc_self, mem_singleton_iff,
    mem_singleton_iff] at hdC
  have hkC' : k ∈ C' := by
    by_cases hd : d = k
    · rwa [← hd]
    · have : FK.partner X d = k := by tauto
      rw [← this]; exact hαC' d hdC'
  have hk1C' : k - 1 ∈ C' := by rw [← hpk]; exact hαC' k hkC'
  -- the cut component of `k` is `{k}`
  have inv : ∀ a b, Relation.EqvGen (cutAdj WM WT C') a b → (a = k ↔ b = k) := by
    intro a b h
    induction h with
    | rel a b hab =>
      rcases (gmsl_cutAdj_iff hA C' a b).1 hab with rfl | ⟨rfl, haC⟩
      · constructor
        · rintro rfl; exact hlk
        · intro h; rw [← hlk] at h; exact loopNext_injective hA h
      · constructor
        · rintro rfl; exact absurd hkC' haC
        · intro h
          have : a = k - 1 := by rw [← hpk, ← h, partner_partner hA]
          exact absurd (this ▸ hk1C') haC
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hkIn : k ∈ cInside WM WT Set.Finite C' := by
    apply hsub; rw [hIn, hmk, add_sub_cancel_right]; simp
  have hIn' : cInside WM WT Set.Finite C' = cInside WM WT Set.Finite
      (bdrySet WM (Icc (mOf X (k + 1)) (k + 1 - 1))) := by
    apply le_antisymm _ hsub
    intro x hx
    have hx' := (inv _ _ (hsc'.2.2.2.2.1 k hkIn x hx)).1 rfl
    rw [hIn, hmk, add_sub_cancel_right, hx']; simp
  rw [← gmsl_bdry_eq_of_simple hsc', hIn', gmsl_bdry_eq_of_simple hsc]

/-! ### Almost-sure existence -/

/-- The pattern `X_{2j} = C`, `X_{2j+1} = F`. -/
def gmslPat (j : ℕ) : Set Seq :=
  Set.pi (({2 * (j : ℤ), 2 * (j : ℤ) + 1} : Finset ℤ) : Set ℤ)
    (fun k => if k % 2 = 0 then {Sym.burger .C} else {Sym.flex})

lemma gmslPat_meas (j : ℕ) : MeasurableSet (gmslPat j) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSet.of_discrete)

lemma gmslPat_pi (p : unitInterval) (s : Finset ℤ) :
    mu p (Set.pi (s : Set ℤ) (fun k => if k % 2 = 0 then {Sym.burger .C} else {Sym.flex})) =
      ∏ k ∈ s, symLaw p (if k % 2 = 0 then {Sym.burger .C} else {Sym.flex}) :=
  Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := s)
    (t := fun k => if k % 2 = 0 then {Sym.burger .C} else {Sym.flex})
    (fun _ _ => MeasurableSet.of_discrete)

lemma gmslPat_mu (p : unitInterval) (j : ℕ) :
    mu p (gmslPat j) = symLaw p {Sym.burger .C} * symLaw p {Sym.flex} := by
  rw [gmslPat, gmslPat_pi, Finset.prod_pair (by omega), if_pos (by omega), if_neg (by omega)]

lemma gmslPat_indep (p : unitInterval) : iIndepSet gmslPat (mu p) := by
  rw [iIndepSet_iff_meas_biInter gmslPat_meas]
  intro S
  set B : ℕ → Finset ℤ := fun j => {2 * (j : ℤ), 2 * (j : ℤ) + 1} with hB
  have hI : (⋂ j ∈ S, gmslPat j) = Set.pi ((S.biUnion B : Finset ℤ) : Set ℤ)
      (fun k => if k % 2 = 0 then {Sym.burger .C} else {Sym.flex}) := by
    ext x
    simp only [gmslPat, Set.mem_iInter, Set.mem_pi, Finset.mem_coe, Finset.mem_biUnion, hB]
    constructor
    · rintro h k ⟨j, hj, hk⟩; exact h j hj k hk
    · intro h j hj k hk; exact h k ⟨j, hj, hk⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) B := by
    intro j _ j' _ hjj'
    simp only [Function.onFun, hB]
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    apply hjj'; omega
  rw [hI, gmslPat_pi, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gmslPat_mu, hB, Finset.prod_pair (by omega), if_pos (by omega), if_neg (by omega)]

lemma gmslPat_prob (p : unitInterval) (hp : 0 < (p : ℝ)) (j : ℕ) : mu p (gmslPat j) ≠ 0 := by
  rw [gmslPat_mu, SE.symLaw_singleton, SE.symLaw_singleton]
  simp only [symWeight]
  apply mul_ne_zero <;> rw [Ne, ENNReal.ofReal_eq_zero, not_le] <;> [norm_num; linarith]

lemma gmsl_ae_pat (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∀ᵐ X ∂(mu p), ∀ N : ℕ, ∃ j ≥ N, X ∈ gmslPat j := by
  obtain ⟨c, hc0, hc⟩ : ∃ c, c ≠ 0 ∧ ∀ j, mu p (gmslPat j) = c :=
    ⟨mu p (gmslPat 0), gmslPat_prob p hp 0, fun j => by rw [gmslPat_mu, gmslPat_mu]⟩
  have hsum : (∑' j, mu p (gmslPat j)) = ⊤ := by
    simp only [hc]; exact ENNReal.tsum_const_eq_top_of_ne_zero hc0
  have h1 := measure_limsup_eq_one gmslPat_meas (gmslPat_indep p) hsum
  have hmeas : MeasurableSet (limsup gmslPat atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => gmslPat_meas _
  have h0 : mu p (limsup gmslPat atTop)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), h1, measure_univ, tsub_self]
  rw [ae_iff]
  refine measure_mono_null (fun X hX => ?_) h0
  simp only [mem_setOf_eq, not_forall, not_exists, not_and] at hX
  obtain ⟨N, hN⟩ := hX
  intro hX'
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hX'
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hX'
  obtain ⟨j, hj, hXj⟩ := hX' N
  exact hN j hj hXj

/-- **`prop-max-cycle` is not vacuous for the random map.** For `p > 0`, `μ_p`-a.s., for every
`N` there is an `F`-time `i > N` such that `∂P(i)` is a maximal simple cycle (of type `C`) of
the infinite word map. -/
theorem gmsl_ae_max_exists (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∀ᵐ X ∂(mu p), ∀ N : ℤ, ∃ i > N, IsFT X i ∧
      IsMaxSimpleCycle (wordMap X) (wT X) Set.Finite (btype X (mOf X i))
        (bdrySet (wordMap X) (Icc (mOf X i) (i - 1))) := by
  filter_upwards [gmsl_ae_pat p hp, ae_allM p] with X hX hA
  intro N
  obtain ⟨j, hj, hXj⟩ := hX N.toNat
  have h0 := hXj (2 * (j : ℤ)) (by simp)
  have h1 := hXj (2 * (j : ℤ) + 1) (by simp)
  simp only [] at h0 h1
  rw [if_pos (by omega), mem_singleton_iff] at h0
  rw [if_neg (by omega), mem_singleton_iff] at h1
  obtain ⟨hi, -, hmax⟩ := gmsl_unit_bubble_max hA h0 h1
  exact ⟨2 * (j : ℤ) + 1, by omega, hi, hmax⟩

end MapLink
end GMS
