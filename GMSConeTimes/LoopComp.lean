import GMSConeTimes.LoopArea

/-!
# §2.4: the components `U_{j,k}` (`eqn-component-conv`)

* `kthD_eq`, `kthC_eq`: the `k`-th element is characterized by its rank.
* `Good.level_finite`: finitely many maximal cone times in `(v(σ), σ)` have length `≥ ζ > 0`.
* `Good.rank_exists`: if `Σⱼ` has more than `k` elements, it has an element with exactly `k`
  elements of larger length. So `s_{j,k}` is well defined.
* **`Good.comp_eq`**: eventually the `k`-th bounded complementary component of `ℓ_{Jⁿ}` (by
  decreasing area) is encoded by the approximant of `s_{j,k}`. Hence
  `n⁻¹ Area(U_{Jⁿ,k}) → s_{j,k} − v(s_{j,k})` and
  `n^{−1/2} Len(∂U_{Jⁿ,k}) → |Z(v(s_{j,k})) − Z(s_{j,k})|`.

FAITHFULNESS: `k` is counted from `0`, and the statement is made for `k < #Σⱼ`. The paper indexes
from `1` and implicitly assumes that `Σⱼ` is infinite.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-! ### Ranks -/

lemma kthD_eq {A : Finset ℤ} {f : ℤ → ℤ} {k : ℕ} {i : ℤ} (hi : i ∈ A)
    (hk : (A.filter (fun i' => toLex (f i, i) < toLex (f i', i'))).card = k) : kthD A f k = i := by
  classical
  have hex : ∃ i ∈ A, (A.filter (fun i' => toLex (f i, i) < toLex (f i', i'))).card = k :=
    ⟨i, hi, hk⟩
  unfold kthD
  rw [dif_pos hex]
  obtain ⟨hi', hk'⟩ := hex.choose_spec
  set i' := hex.choose
  by_contra hne
  have key : ∀ a b : ℤ, a ∈ A → b ∈ A → toLex (f a, a) < toLex (f b, b) →
      (A.filter (fun i' => toLex (f b, b) < toLex (f i', i'))).card <
        (A.filter (fun i' => toLex (f a, a) < toLex (f i', i'))).card := by
    intro a b ha hb hab
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hab.trans hx.2⟩
    · have := hsub (Finset.mem_filter.2 ⟨hb, hab⟩)
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this
  rcases lt_trichotomy (toLex (f i', i')) (toLex (f i, i)) with h | h | h
  · have := key _ _ hi' hi h; omega
  · exact hne (by have := congrArg Prod.snd (toLex.injective h); exact this)
  · have := key _ _ hi hi' h; omega

/-- The length of a cone time. -/
def lenC (Z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := t - vZ Z t

lemma kthC_eq {A : Set ℝ} {k : ℕ} {t : ℝ} (hinj : Set.InjOn (lenC Z) A) (ht : t ∈ A)
    (hfin : {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.Finite)
    (hk : {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.ncard = k) : kthC Z A k = t := by
  classical
  have hex : ∃ t ∈ A, {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.Finite ∧
      {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.ncard = k := ⟨t, ht, hfin, hk⟩
  unfold kthC
  rw [dif_pos hex]
  obtain ⟨ht', hfin', hk'⟩ := hex.choose_spec
  set t' := hex.choose
  by_contra hne
  have key : ∀ a b : ℝ, a ∈ A → b ∈ A → a - vZ Z a < b - vZ Z b →
      {x ∈ A | a - vZ Z a < x - vZ Z x}.Finite →
      {x ∈ A | b - vZ Z b < x - vZ Z x}.ncard < {x ∈ A | a - vZ Z a < x - vZ Z x}.ncard := by
    intro a b ha hb hab hfa
    refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hab.trans hx.2⟩, fun hsub => ?_⟩ hfa
    have := (hsub ⟨hb, hab⟩).2
    exact lt_irrefl _ this
  rcases lt_trichotomy (t' - vZ Z t') (t - vZ Z t) with h | h | h
  · have := key _ _ ht' ht h hfin'; omega
  · exact hne (hinj ht' ht h)
  · have := key _ _ ht ht' h hfin; omega

/-! ### Finiteness and existence of ranks -/

lemma Good.level_finite (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ζ : ℝ} (hζ : 0 < ζ) :
    {t | t ∈ MaxC Z σ ∧ ζ ≤ t - vZ Z t}.Finite := by
  have h := (G.hasSum_maxC hs).summable.tendsto_cofinite_zero
  have h2 := h.eventually (Metric.ball_mem_nhds 0 hζ)
  rw [Filter.eventually_cofinite] at h2
  refine h2.subset fun t ht => ?_
  simp only [mem_setOf_eq, Metric.mem_ball, Real.dist_eq, sub_zero, Set.indicator_of_mem ht.1]
  rw [abs_of_nonneg (by linarith [ht.2])]
  exact not_lt.2 ht.2

lemma Good.exists_max (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {S : Set ℝ}
    (hS : S ⊆ MaxC Z σ) (hne : S.Nonempty) : ∃ t ∈ S, ∀ t' ∈ S, t' - vZ Z t' ≤ t - vZ Z t := by
  obtain ⟨s0, hs0⟩ := hne
  have hpos : 0 < s0 - vZ Z s0 := sub_pos.2 (vZ_lt' G.reg (hS hs0).1)
  set B := {t ∈ S | s0 - vZ Z s0 ≤ t - vZ Z t}
  have hB : B.Finite := (G.level_finite hs hpos).subset fun t ht => ⟨hS ht.1, ht.2⟩
  obtain ⟨t, ht, hmax⟩ := hB.toFinset.exists_max_image (fun t => t - vZ Z t)
    ⟨s0, hB.mem_toFinset.2 ⟨hs0, le_rfl⟩⟩
  rw [hB.mem_toFinset] at ht
  refine ⟨t, ht.1, fun t' ht' => ?_⟩
  by_cases h : s0 - vZ Z s0 ≤ t' - vZ Z t'
  · exact hmax t' (hB.mem_toFinset.2 ⟨ht', h⟩)
  · push Not at h; linarith [ht.2]

theorem Good.rank_exists (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {A : Set ℝ}
    (hA : A ⊆ MaxC Z σ) (hinj : Set.InjOn (lenC Z) A) :
    ∀ k : ℕ, (k : ℕ∞) < A.encard → ∃ t ∈ A, {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.Finite ∧
      {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.ncard = k := by
  have hfin : ∀ t ∈ A, {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.Finite := fun t ht =>
    (G.level_finite hs (sub_pos.2 (vZ_lt' G.reg (hA ht).1))).subset fun t' ht' =>
      ⟨hA ht'.1, ht'.2.le⟩
  intro k
  induction k with
  | zero =>
    intro hk
    have hne : A.Nonempty := Set.encard_pos.1 (by simpa using hk)
    obtain ⟨t, ht, hmax⟩ := G.exists_max hs hA hne
    refine ⟨t, ht, hfin t ht, ?_⟩
    rw [Set.ncard_eq_zero (hfin t ht)]
    ext t'; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun h => hmax t' h
  | succ k ih =>
    intro hk
    obtain ⟨t, ht, -, hcard⟩ := ih (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ k) hk)
    set U := {t' ∈ A | t - vZ Z t < t' - vZ Z t'}
    -- the elements below `t`
    set D := {t' ∈ A | t' - vZ Z t' < t - vZ Z t}
    have hD : D.Nonempty := by
      by_contra hD
      rw [Set.not_nonempty_iff_eq_empty] at hD
      have hsub : A ⊆ insert t U := by
        intro x hx
        rcases lt_trichotomy (x - vZ Z x) (t - vZ Z t) with h | h | h
        · exact absurd (show x ∈ D from ⟨hx, h⟩) (by rw [hD]; exact id)
        · exact Or.inl (hinj hx ht h)
        · exact Or.inr ⟨hx, h⟩
      have h1 := Set.encard_le_encard hsub
      have h2 : (insert t U).encard ≤ U.encard + 1 := Set.encard_insert_le _ _
      have h3 : U.encard = k := by
        rw [← (hfin t ht).cast_ncard_eq, hcard]
      rw [h3] at h2
      have : A.encard ≤ (k + 1 : ℕ) := by push_cast; exact h1.trans h2
      exact absurd hk (not_lt.2 this)
    obtain ⟨t', ht', hmax⟩ := G.exists_max hs (S := D) (fun x hx => hA hx.1) hD
    refine ⟨t', ht'.1, hfin t' ht'.1, ?_⟩
    have heq : {x ∈ A | t' - vZ Z t' < x - vZ Z x} = insert t U := by
      ext x
      simp only [mem_setOf_eq, mem_insert_iff]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases lt_trichotomy (x - vZ Z x) (t - vZ Z t) with h | h | h
        · exact absurd (hmax x ⟨hx, h⟩) (not_le.2 hlt)
        · exact Or.inl (hinj hx ht h)
        · exact Or.inr ⟨hx, h⟩
      · rintro (rfl | ⟨hx, h⟩)
        · exact ⟨ht, ht'.2⟩
        · exact ⟨hx, ht'.2.trans h⟩
    rw [heq, Set.ncard_insert_of_notMem (show t ∉ U from fun h => lt_irrefl _ h.2) (hfin t ht), hcard]

/-! ### The `k`-th component -/

lemma mem_thetaSet {X : Seq} {j : ℤ} {θ : ℕ → ℤ} {n : ℕ} (hX : Xs n = X)
    (hθ : θ n = thetaD X j) {i : ℤ} :
    i ∈ ThetaSet X j ↔ i ∈ maxS Xs θ n ∧ ¬ InI (Xs n) (θ n) i := by
  classical
  unfold ThetaSet
  rw [Finset.mem_sdiff, maxSet_eq X j Xs θ n hX hθ, iset_eq X j Xs θ n hX hθ, Finset.mem_filter]
  tauto

lemma Good.lengths_inj (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {A : Set ℝ}
    (hA : A ⊆ MaxC Z σ) : Set.InjOn (lenC Z) A := fun t ht t' ht' e => by
  by_contra hne
  exact G.lengths σ hs t t' (hA ht) (hA ht') hne e

set_option maxHeartbeats 4000000 in
theorem Good.comp_eq (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) (J : ℕ → ℤ)
    (S : SwitchApprox Z Xs (predC Z σ) σ (fun n => iotaD (Xs n) (J n))
      (fun n => thetaD (Xs n) (J n))) (It : ℝ → ℕ → ℤ)
    (hIt : ∀ t ∈ MaxC Z σ, MaxApprox Z Xs (fun n => thetaD (Xs n) (J n)) t (It t)) {k : ℕ}
    (hk : (k : ℕ∞) < (SigmaC Z σ).encard) :
    ∀ᶠ n in atTop, compD (Xs n) (J n) k = It (kthC Z (SigmaC Z σ) k) n ∧
      It (kthC Z (SigmaC Z σ) k) n ∈ ThetaSet (Xs n) (J n) ∧
      ((ThetaSet (Xs n) (J n)).filter (fun i' => toLex (areaD (Xs n)
        (It (kthC Z (SigmaC Z σ) k) n), It (kthC Z (SigmaC Z σ) k) n) <
          toLex (areaD (Xs n) i', i'))).card = k := by
  classical
  set θ : ℕ → ℤ := fun n => thetaD (Xs n) (J n)
  have hSigM : SigmaC Z σ ⊆ MaxC Z σ := fun t ht => ht.1
  have hinj := G.lengths_inj hs hSigM
  obtain ⟨s, hsSig, hsfin, hscard⟩ := G.rank_exists hs hSigM hinj k hk
  rw [kthC_eq hinj hsSig hsfin hscard]
  have hsM := hSigM hsSig
  set ls := s - vZ Z s
  have hls : 0 < ls := sub_pos.2 (vZ_lt' G.reg hsM.1)
  -- a level `ζ ∈ (ls/2, ls)` that is not a length
  have hLfin : ((fun t => t - vZ Z t) '' {t | t ∈ MaxC Z σ ∧ ls / 2 ≤ t - vZ Z t}).Finite :=
    (G.level_finite hs (by linarith)).image _
  obtain ⟨ζ, hζ1, hζ2⟩ := ((Set.Ioo_infinite (show ls / 2 < ls by linarith)).sdiff hLfin).nonempty
  have hζ0 : 0 < ζ := by linarith [hζ1.1]
  have hζl : ∀ t ∈ MaxC Z σ, t - vZ Z t ≠ ζ := fun t ht e =>
    hζ2 ⟨t, ⟨ht, by rw [e]; exact hζ1.1.le⟩, e⟩
  have hFfin : {t | t ∈ MaxC Z σ ∧ ζ < t - vZ Z t}.Finite :=
    (G.level_finite hs hζ0).subset fun t ht => ⟨ht.1, ht.2.le⟩
  set F := hFfin.toFinset
  have hmemF : ∀ {t}, t ∈ F ↔ t ∈ MaxC Z σ ∧ ζ < t - vZ Z t := fun {t} => hFfin.mem_toFinset
  have hsF : s ∈ F := hmemF.2 ⟨hsM, hζ1.2⟩
  set B := hsfin.toFinset
  have hmemB : ∀ {t}, t ∈ B ↔ t ∈ SigmaC Z σ ∧ s - vZ Z s < t - vZ Z t :=
    fun {t} => hsfin.mem_toFinset
  have hBF : ∀ t ∈ B, t ∈ F := fun t ht =>
    hmemF.2 ⟨hSigM (hmemB.1 ht).1, hζ1.2.trans (hmemB.1 ht).2⟩
  have hBcard : B.card = k := by rw [← hscard, Set.ncard_eq_toFinset_card _ hsfin]
  have hMs := hIt s hsM
  have hareas := area_tendsto hMs.lim hMs.limm
  -- eventual facts
  have hev1 : ∀ᶠ n in atTop, ∀ t ∈ F, It t n ∈ maxS Xs θ n ∧
      (InI (Xs n) (θ n) (It t n) ↔ uZ Z t < vZ Z σ) ∧
      (s - vZ Z s < t - vZ Z t → areaD (Xs n) (It s n) < areaD (Xs n) (It t n)) ∧
      (t - vZ Z t < s - vZ Z s → areaD (Xs n) (It t n) < areaD (Xs n) (It s n)) := by
    rw [Filter.eventually_all_finset]
    intro t ht
    have htM := (hmemF.1 ht).1
    have Mt := hIt t htM
    have hareat := area_tendsto Mt.lim Mt.limm
    have hcmp : ∀ {a b : ℝ} {ua ub : ℕ → ℤ},
        Tendsto (fun n => ((ua n : ℤ) : ℝ) / n) atTop (𝓝 a) →
        Tendsto (fun n => ((ub n : ℤ) : ℝ) / n) atTop (𝓝 b) → a < b →
        ∀ᶠ n in atTop, ua n < ub n := by
      intro a b ua ub ha hb hab
      filter_upwards [(hb.sub ha).eventually (lt_mem_nhds (sub_pos.2 hab)),
        eventually_ge_atTop 1] with n hn hn1
      have hn0 := nat_pos_of_ge hn1
      have : ((ua n : ℤ) : ℝ) / n < ((ub n : ℤ) : ℝ) / n := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn0).1 this
    filter_upwards [Mt.ev, G.class_I hs S htM Mt,
      (show ∀ᶠ n in atTop, s - vZ Z s < t - vZ Z t →
          areaD (Xs n) (It s n) < areaD (Xs n) (It t n) by
        by_cases h : s - vZ Z s < t - vZ Z t
        · filter_upwards [hcmp hareas hareat h] with n hn _; exact hn
        · exact Eventually.of_forall fun n h' => absurd h' h),
      (show ∀ᶠ n in atTop, t - vZ Z t < s - vZ Z s →
          areaD (Xs n) (It t n) < areaD (Xs n) (It s n) by
        by_cases h : t - vZ Z t < s - vZ Z s
        · filter_upwards [hcmp hareat hareas h] with n hn _; exact hn
        · exact Eventually.of_forall fun n h' => absurd h' h)] with n h1 h2 h3 h4
    exact ⟨mem_maxS.2 h1, h2, h3, h4⟩
  have hev2 : ∀ᶠ n in atTop, ∀ p ∈ F ×ˢ F, p.1 ≠ p.2 → It p.1 n ≠ It p.2 n := by
    rw [Filter.eventually_all_finset]
    intro p hp
    by_cases hne : p.1 = p.2
    · exact Eventually.of_forall fun n h => absurd hne h
    · have M1 := hIt p.1 (hmemF.1 (Finset.mem_product.1 hp).1).1
      have M2 := hIt p.2 (hmemF.1 (Finset.mem_product.1 hp).2).1
      have := (M1.lim.sub M2.lim).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hne))
      filter_upwards [this] with n hn _ e'
      apply hn; simp only [e', sub_self]
  have hev3 : ∀ᶠ n in atTop, ζ * n ≤ (areaD (Xs n) (It s n) : ℝ) := by
    filter_upwards [hareas.eventually (lt_mem_nhds hζ1.2), eventually_ge_atTop 1] with n hn hn1
    have hn0 := nat_pos_of_ge hn1
    rw [lt_div_iff₀ hn0] at hn
    simp only [areaD]; linarith
  filter_upwards [hev1, hev2, hev3, G.max_cover hs S hζ0 hζl It hIt] with n h1 h2 h3 h4
  have hXn : Xs n = Xs n := rfl
  have hθn : θ n = thetaD (Xs n) (J n) := rfl
  have hΘ : ∀ t ∈ F, (It t n ∈ ThetaSet (Xs n) (J n) ↔ t ∈ SigmaC Z σ) := by
    intro t ht
    rw [mem_thetaSet hXn hθn, (h1 t ht).2.1]
    simp only [SigmaC, not_lt]
    exact ⟨fun h => ⟨(hmemF.1 ht).1, h.2⟩, fun h => ⟨(h1 t ht).1, h.2⟩⟩
  have hsΘ : It s n ∈ ThetaSet (Xs n) (J n) := (hΘ s hsF).2 hsSig
  have hinjF : Set.InjOn (fun t => It t n) (B : Set ℝ) := fun t ht t' ht' e => by
    by_contra hne
    exact h2 (t, t') (Finset.mem_product.2 ⟨hBF t ht, hBF t' ht'⟩) hne e
  have hset : (ThetaSet (Xs n) (J n)).filter (fun i' =>
      toLex (areaD (Xs n) (It s n), It s n) < toLex (areaD (Xs n) i', i')) =
      B.image (fun t => It t n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hiΘ, hlt⟩
      have hge : areaD (Xs n) (It s n) ≤ areaD (Xs n) i := by
        rcases Prod.Lex.lt_iff.1 hlt with h | ⟨h, -⟩
        · exact h.le
        · exact h.le
      have hiM := ((mem_thetaSet hXn hθn).1 hiΘ).1
      obtain ⟨t, htM, htζ, rfl⟩ := h4 i (mem_maxS.1 hiM) (by
        have : (areaD (Xs n) (It s n) : ℝ) ≤ areaD (Xs n) i := by exact_mod_cast hge
        simp only [areaD] at this h3 ⊢; push_cast at this h3 ⊢; linarith)
      have htF : t ∈ F := hmemF.2 ⟨htM, htζ⟩
      have htSig := (hΘ t htF).1 hiΘ
      have hts : t ≠ s := by rintro rfl; exact lt_irrefl _ hlt
      refine ⟨t, hmemB.2 ⟨htSig, ?_⟩, rfl⟩
      rcases lt_trichotomy (t - vZ Z t) (s - vZ Z s) with h | h | h
      · exact absurd ((h1 t htF).2.2.2 h) (not_lt.2 hge)
      · exact absurd (hinj htSig hsSig h) hts
      · exact h
    · rintro ⟨t, htB, rfl⟩
      have htF := hBF t htB
      refine ⟨(hΘ t htF).2 (hmemB.1 htB).1, ?_⟩
      exact Prod.Lex.lt_iff.2 (Or.inl ((h1 t htF).2.2.1 (hmemB.1 htB).2))
  have hrank : ((ThetaSet (Xs n) (J n)).filter (fun i' =>
      toLex (areaD (Xs n) (It s n), It s n) < toLex (areaD (Xs n) i', i'))).card = k := by
    rw [hset, Finset.card_image_of_injOn hinjF, hBcard]
  exact ⟨kthD_eq hsΘ hrank, hsΘ, hrank⟩

end LP
end GMS
