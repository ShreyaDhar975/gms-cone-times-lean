import GMSConeTimes.LoopWord

/-!
# §2: one realization of the coupling, and three limit lemmas

`Good Z Xs` bundles everything §2.4 uses about one realization `ω` of a coupling as in
Theorem `thm-cone-limit`:
* items (1)–(4) of the theorem;
* the a.s. path properties of `Z` (`Imported.ConeRegular`, the last two parts of
  `Imported.MaximalRegular`, `Imported.LoopRegular`);
* P2 (every symbol is matched), and every `F` resolved, for each `Xⁿ`.

For `F`-times `i_k` of `X^{n_k}` with `i_k/n_k → t` and `(i_k − φ(i_k))/n_k ≥ δ > 0` eventually:
* `dir_eventually`: eventually the matched burger has type `C` iff `t` is a left cone time;
* `phiStar_tendsto`: `φ_*(i_k)/n_k → u_Z(t)` (the last limit in `eqn-component-conv-t`);
* `len_tendsto`: `n_k^{−1/2} |X(φ(i_k), i_k)| → |Z(v_Z(t)) − Z(t)|`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

/-- Item (2) of Theorem `thm-cone-limit` with `𝒬 = ℚ`. -/
def Item2 (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ α a β : ℚ, α < a → a < β → ∀ t, IsMaximalConeTime Z (Ioo (α : ℝ) β) t →
    (a : ℝ) ∈ Icc (vZ Z t) t → Tendsto (fun n => tMax n (Xs n) α β a) atTop (𝓝 t)

/-- Item (3) of Theorem `thm-cone-limit`. -/
def Item3 (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop, tauClose n (Xs n) a r (tauZ Z a r) ε

/-- Item (4) of Theorem `thm-cone-limit`. -/
def Item4 (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
    (∀ k, Xs (nk k) (ik k) = .flex) → (∀ k, IsMatch (Xs (nk k)) (mk k) (ik k)) →
    Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
    (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
    IsConeTime Z t ∧
    Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ Z t)) ∧
    (IsLeftConeTime Z t → ∀ᶠ k in atTop,
      IsLeftConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    (IsRightConeTime Z t → ∀ᶠ k in atTop,
      IsRightConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    Tendsto (fun k => uZ (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k))
      atTop (𝓝 (uZ Z t))

/-- Everything §2.4 uses about one realization. -/
structure Good (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop where
  cont : Continuous Z
  reg : ConeReg Z
  rat : ∀ s, IsConeTime Z s → ∀ q : ℚ, s ≠ q ∧ vZ Z s ≠ q
  dv : DistinctV Z
  runs : ∀ s t, RootC Z s → RootC Z t → s < t →
    (IsLeftConeTime Z s ↔ ¬ IsLeftConeTime Z t) → ∃ σ, IsStart Z σ ∧ s < σ ∧ σ ≤ t
  cover : ∀ σ, IsStart Z σ → ∀ᵐ x ∂(volume.restrict (Ioo (vZ Z σ) σ)),
    ∃ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ x ∈ Ioo (vZ Z t) t
  lengths : ∀ σ, IsStart Z σ → ∀ t t', IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t →
    IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t' → t ≠ t' → t - vZ Z t ≠ t' - vZ Z t'
  uv : ∀ σ, IsStart Z σ → ∀ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t → uZ Z t ≠ vZ Z σ
  noflex : ∀ n k, Y (Xs n) k ≠ .flex
  allm : ∀ n, AllM (Xs n)
  conv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop
  h2 : Item2 Z Xs
  h3 : Item3 Z Xs
  h4 : Item4 Z Xs

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

lemma Good.nz (G : Good Z Xs) : NotZero Z := fun s hs => by
  have := G.rat s hs 0; simpa using this

/-! ### Convergence along subsequences -/

lemma Good.zconv (G : Good Z Xs) {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) {s : ℕ → ℝ}
    {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun k => Zfull (nk k) (Xs (nk k)) (s k)) atTop (𝓝 (Z x)) :=
  (tendstoLocallyUniformly_comp G.conv hnk).tendsto_comp G.cont.continuousAt hs

lemma Good.crdconv (G : Good Z Xs) {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) {s : ℕ → ℝ}
    {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) (c : Burger) :
    Tendsto (fun k => crd c (Zfull (nk k) (Xs (nk k)) (s k))) atTop (𝓝 (crd c (Z x))) := by
  have h := G.zconv hnk hs
  cases c
  · exact (continuous_snd.tendsto _).comp h
  · exact (continuous_fst.tendsto _).comp h

lemma tendsto_sub_one_div {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) {ik : ℕ → ℤ} {t : ℝ}
    (h : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t)) :
    Tendsto (fun k => ((ik k - 1 : ℤ) : ℝ) / nk k) atTop (𝓝 t) := by
  have h1 : Tendsto (fun k => (1 : ℝ) / nk k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hnk
  have := h.sub h1
  rw [sub_zero] at this
  refine this.congr fun k => ?_
  push_cast; ring

lemma eventually_pos {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) : ∀ᶠ k in atTop, 1 ≤ nk k :=
  hnk.eventually (eventually_ge_atTop 1)

/-- The macroscopic hypotheses give `i_k − φ(i_k) ≥ 2` eventually. -/
lemma eventually_two {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) {ik mk : ℕ → ℤ} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) :
    ∀ᶠ k in atTop, mk k + 2 ≤ ik k := by
  filter_upwards [h, hnk.eventually (eventually_ge_atTop (⌈3 / δ⌉₊ + 1))] with k hk hn
  have hn0 : (0 : ℝ) < nk k := by
    have : (1 : ℝ) ≤ nk k := by exact_mod_cast (le_of_add_le_right hn)
    linarith
  rw [le_div_iff₀ hn0] at hk
  have h3 : 3 / δ ≤ nk k := (Nat.le_ceil _).trans (by exact_mod_cast le_of_add_le_left hn)
  rw [div_le_iff₀ hδ] at h3
  have : (2 : ℝ) < ((ik k - mk k : ℤ) : ℝ) := by nlinarith
  have : (2 : ℤ) < ik k - mk k := by exact_mod_cast this
  omega

/-- The standing hypotheses of the three limit lemmas. -/
structure Macro (Xs : ℕ → Seq) (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ) : Prop where
  mono : StrictMono nk
  flex : ∀ k, Xs (nk k) (ik k) = .flex
  mat : ∀ k, IsMatch (Xs (nk k)) (mk k) (ik k)
  lim : Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t)
  pos : 0 < δ
  big : ∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k

lemma Macro.tendsto {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ} (M : Macro Xs nk ik mk t δ) :
    Tendsto nk atTop atTop := M.mono.tendsto_atTop

lemma Good.item4 (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) :
    IsConeTime Z t ∧
    Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ Z t)) ∧
    (IsLeftConeTime Z t → ∀ᶠ k in atTop,
      IsLeftConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    (IsRightConeTime Z t → ∀ᶠ k in atTop,
      IsRightConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    Tendsto (fun k => uZ (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k))
      atTop (𝓝 (uZ Z t)) :=
  G.h4 nk ik mk t δ M.mono M.flex M.mat M.lim M.pos M.big

/-- Eventually the two endpoints of the discrete cone interval are at distinct points. -/
lemma Good.ne_endpoints (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) :
    ∀ᶠ k in atTop, Zfull (nk k) (Xs (nk k)) (((ik k - 1 : ℤ) : ℝ) / nk k) ≠
      Zfull (nk k) (Xs (nk k)) ((mk k : ℝ) / nk k) := by
  obtain ⟨htc, hv, -⟩ := G.item4 M
  have h1 := G.zconv M.tendsto (tendsto_sub_one_div M.tendsto M.lim)
  have h2 := G.zconv M.tendsto hv
  have hne : Z t ≠ Z (vZ Z t) := fun e => G.reg.2.1 t htc e.symm
  have := (h1.sub h2).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hne))
  filter_upwards [this] with k hk e
  exact hk (sub_eq_zero.2 e)

/-- **Directions.** Eventually the burger matched to `i_k` has type `C` iff `t` is a left cone
time. -/
lemma Good.dir_eventually (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) :
    ∀ᶠ k in atTop, (btype (Xs (nk k)) (mk k) = .C ↔ IsLeftConeTime Z t) := by
  obtain ⟨htc, hv, hL, hR, -⟩ := G.item4 M
  have hdisc : ∀ᶠ k in atTop, 1 ≤ nk k ∧ mk k + 2 ≤ ik k :=
    (eventually_pos M.tendsto).and (eventually_two M.tendsto M.pos M.big)
  by_cases hl : IsLeftConeTime Z t
  · filter_upwards [hL hl, hdisc, G.ne_endpoints M] with k hk ⟨hn, h2⟩ hne
    obtain ⟨b, hb⟩ := burger_of_isMatch (M.mat k)
    have hcd := cone_discrete hn (G.noflex _) (M.mat k) (M.flex k) hb h2
    rw [btype_eq hb]
    simp only [hl, iff_true]
    by_contra hbC
    have hbH : b = .H := by cases b <;> simp_all
    subst hbH
    apply hne
    refine Prod.ext hcd.2.2 ?_
    have := hk.2; rw [hcd.2.1] at this; exact this
  · have hr : IsRightConeTime Z t := (left_or_right G.cont G.reg htc).resolve_left hl
    filter_upwards [hR hr, hdisc, G.ne_endpoints M] with k hk ⟨hn, h2⟩ hne
    obtain ⟨b, hb⟩ := burger_of_isMatch (M.mat k)
    have hcd := cone_discrete hn (G.noflex _) (M.mat k) (M.flex k) hb h2
    rw [btype_eq hb]
    simp only [hl, iff_false]
    intro hbC
    subst hbC
    apply hne
    refine Prod.ext ?_ hcd.2.2
    have := hk.2; rw [hcd.2.1] at this; exact this

open scoped Classical in
/-- The type of the boundary coordinate of a cone time. -/
def bdir (Z : ℝ → ℝ × ℝ) (t : ℝ) : Burger := if IsLeftConeTime Z t then .C else .H

lemma Good.btype_eventually (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) : ∀ᶠ k in atTop, btype (Xs (nk k)) (mk k) = bdir Z t := by
  filter_upwards [G.dir_eventually M] with k hk
  unfold bdir
  by_cases hl : IsLeftConeTime Z t
  · rw [if_pos hl]; exact hk.2 hl
  · rw [if_neg hl]
    cases h : btype (Xs (nk k)) (mk k)
    · exact absurd (hk.1 h) hl
    · rfl

/-! ### The non-boundary coordinate and `u_Z` -/

/-- The times before `t` at which the `c`-coordinate is strictly below its value at `t`. -/
def belowC (Z : ℝ → ℝ × ℝ) (c : Burger) (t : ℝ) : Set ℝ := {s | s < t ∧ crd c (Z s) < crd c (Z t)}

lemma reg_dip (hreg : ConeReg Z) (c : Burger) (M x : ℝ) : ∃ s ≤ x, crd c (Z s) < M := by
  cases c
  · exact hreg.2.2.2.1 M x
  · exact hreg.2.2.1 M x

lemma reg_H4 (hreg : ConeReg Z) (c : Burger) {s t : ℝ} (ht : IsConeTime Z t) (hst : s < t)
    (he : crd c (Z s) = crd c (Z t)) (hge : ∀ r ∈ Icc s t, crd c (Z t) ≤ crd c (Z r)) {ε : ℝ}
    (hε : 0 < ε) : ∃ r ∈ Ioo (s - ε) s, crd c (Z r) < crd c (Z t) := by
  cases c
  · exact hreg.2.2.2.2.2 t ht s hst he hge ε hε
  · exact hreg.2.2.2.2.1 t ht s hst he hge ε hε

lemma belowC_nonempty (hreg : ConeReg Z) (c : Burger) (t : ℝ) : (belowC Z c t).Nonempty := by
  obtain ⟨s, hs, hlt⟩ := reg_dip hreg c (crd c (Z t)) t
  exact ⟨s, lt_of_le_of_ne hs (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt), hlt⟩

lemma belowC_bdd (c : Burger) (t : ℝ) : BddAbove (belowC Z c t) := ⟨t, fun _ h => h.1.le⟩

lemma bdir_eq (hZ : Continuous Z) (hreg : ConeReg Z) {t : ℝ} (ht : IsConeTime Z t) :
    crd (bdir Z t) (Z (vZ Z t)) = crd (bdir Z t) (Z t) := by
  unfold bdir
  by_cases hl : IsLeftConeTime Z t
  · rw [if_pos hl]; exact hl.2.symm
  · rw [if_neg hl]; exact ((left_or_right hZ hreg ht).resolve_left hl).2.symm

/-- `u_Z(t)` is the supremum of the times before `t` at which the non-boundary coordinate is
below its value at `t`. -/
lemma uZ_eq_belowC (hZ : Continuous Z) (hreg : ConeReg Z) {t : ℝ} (ht : IsConeTime Z t) :
    uZ Z t = sSup (belowC Z (bdir Z t).swap t) := by
  have hb := bdd_coneSet hreg t
  have hin := inCone_Icc_vZ hZ ht hb (vZ Z t) ⟨le_rfl, (vZ_lt ht hb).le⟩
  have hne : Z (vZ Z t) ≠ Z t := hreg.2.1 t ht
  unfold bdir
  by_cases hl : IsLeftConeTime Z t
  · rw [if_pos hl]
    have hU : (Z t).1 < (Z (vZ Z t)).1 :=
      lt_of_le_of_ne hin.1 (fun e => hne (Prod.ext e.symm hl.2.symm))
    exact uZ_eq_sSup_belowU hZ ht hb hU (belowC_nonempty hreg .H t)
  · rw [if_neg hl]
    have hr := (left_or_right hZ hreg ht).resolve_left hl
    set Z' : ℝ → ℝ × ℝ := fun s => (Z s).swap
    have hZ' : Continuous Z' := continuous_swap.comp hZ
    have ht' : IsConeTime Z' t := (isConeTime_swap t).2 ht
    have hb' : BddBelow (coneSet Z' t) := by rw [coneSet_swap]; exact hb
    have hU : (Z' t).1 < (Z' (vZ Z' t)).1 := by
      simp only [Z', vZ_swap, Prod.fst_swap]
      exact lt_of_le_of_ne hin.2 (fun e => hne (Prod.ext hr.2.symm e.symm))
    have hne' : (belowU Z' t).Nonempty := belowC_nonempty hreg .C t
    rw [← uZ_swap, uZ_eq_sSup_belowU hZ' ht' hb' hU hne']
    rfl

/-! ### `φ_*` -/

/-- Eventually `X(φ(i_k), i_k)` has an order, i.e. `φ_*(i_k)` is not the junk value. -/
lemma Good.outer_nonempty (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) : ∀ᶠ k in atTop, (outerOrders (Xs (nk k)) (ik k)).Nonempty := by
  filter_upwards [G.ne_endpoints M, eventually_pos M.tendsto, eventually_two M.tendsto M.pos M.big]
    with k hne hn h2
  set X := Xs (nk k)
  obtain ⟨b, hb⟩ := burger_of_isMatch (M.mat k)
  have hm : mOf X (ik k) = mk k := mOf_eq (M.mat k)
  by_contra hemp
  apply hne
  have hcd := cone_discrete hn (G.noflex _) (M.mat k) (M.flex k) hb h2
  -- the window has no orders
  have hO : (window X (mk k) (ik k)).orders = [] := by
    rw [orders_window_succ_flex (M.mat k) (M.flex k) hb]
    by_contra hO
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hO
    have hmem : d.toSym ∈ (window X (mk k) (ik k - 1)).toWord := by
      simp only [Reduced.toWord, List.mem_append, List.mem_map]
      exact Or.inl ⟨d, hd, rfl⟩
    obtain ⟨q, hq1, hq2, hq, hu⟩ := mem_window.1 hmem
    have hnb : ∀ b', X q ≠ .burger b' := fun b' e => by
      rw [hq] at e; cases d <;> simp [Demand.toSym] at e
    obtain ⟨l, hl⟩ := order_matched (G.allm _) hnb
    have hqm : mk k ≠ q := fun e => by rw [← e] at hnb; exact hnb b hb
    have hlm : l < mk k := by
      by_contra h; push Not at h
      exact hu ⟨l, h, by have := hl.1; omega, Or.inr hl⟩
    exact hemp ⟨q, by rw [hm]; omega, by omega, ⟨l, hl⟩, by rw [mOf_eq hl, hm]; exact hlm⟩
  have hlen := len_eq (G.noflex _) (M.mat k) (M.flex k) hb
  rw [hO, List.length_nil, Nat.cast_zero] at hlen
  have hlen0 : dB X b.swap (ik k - 1) = dB X b.swap (mk k) := by linarith
  have hc := Zfull_grid hn (G.noflex (nk k)) b.swap (ik k - 1)
  have hc' := Zfull_grid hn (G.noflex (nk k)) b.swap (mk k)
  have e2 : crd b.swap (Zfull (nk k) X (((ik k - 1 : ℤ) : ℝ) / nk k)) =
      crd b.swap (Zfull (nk k) X ((mk k : ℝ) / nk k)) := by
    rw [hc, hc', hlen0]
  cases b
  · exact Prod.ext e2 hcd.2.2
  · exact Prod.ext hcd.2.2 e2

set_option maxHeartbeats 1000000 in
/-- **`φ_*(i_k)/n_k → u_Z(t)`.** -/
theorem Good.phiStar_tendsto (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) :
    Tendsto (fun k => (phiStar (Xs (nk k)) (ik k) : ℝ) / nk k) atTop (𝓝 (uZ Z t)) := by
  obtain ⟨htc, hv, -⟩ := G.item4 M
  set b0 := bdir Z t
  set c := b0.swap
  set w := uZ Z t
  have hw : w = sSup (belowC Z c t) := uZ_eq_belowC G.cont G.reg htc
  have hnk := M.tendsto
  have hit := tendsto_sub_one_div hnk M.lim
  set pk : ℕ → ℤ := fun k => phiStar (Xs (nk k)) (ik k)
  -- the discrete facts, eventually
  have hF : ∀ᶠ k in atTop, 1 ≤ nk k ∧ pk k < mk k ∧
      crd c (Zfull (nk k) (Xs (nk k)) (((pk k - 1 : ℤ) : ℝ) / nk k)) =
        crd c (Zfull (nk k) (Xs (nk k)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
      ∀ s ∈ Icc (((pk k - 1 : ℤ) : ℝ) / nk k) (((ik k - 1 : ℤ) : ℝ) / nk k),
        crd c (Zfull (nk k) (Xs (nk k)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ≤
          crd c (Zfull (nk k) (Xs (nk k)) s) := by
    filter_upwards [eventually_pos hnk, G.btype_eventually M, G.outer_nonempty M] with k hn hbt hne
    set X := Xs (nk k)
    have hm : mOf X (ik k) = mk k := mOf_eq (M.mat k)
    obtain ⟨b, hb⟩ := burger_of_isMatch (M.mat k)
    have hbb : b = b0 := by rw [← btype_eq hb]; exact hbt
    have hFT : IsFT X (ik k) := ⟨M.flex k, mk k, M.mat k⟩
    have hb' : X (mOf X (ik k)) = .burger b := by rw [hm]; exact hb
    obtain ⟨h1, h2, h3⟩ := phiStar_walk (G.noflex _) (G.allm _) hFT hb' hne
    rw [hbb] at h2 h3
    refine ⟨hn, by rw [← hm]; exact h1, ?_, fun s hs => ?_⟩
    · rw [Zfull_grid hn (G.noflex _), Zfull_grid hn (G.noflex _), h2]
    · rw [Zfull_grid hn (G.noflex _)]
      exact crd_ge_of_walk hn (G.noflex _) c (fun r hr1 hr2 => h3 r hr1 hr2) hs.1 hs.2
  have hp1 : Tendsto (fun k => (1 : ℝ) / nk k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hnk
  -- it suffices to treat `(p_k − 1)/n_k`
  suffices hsuff : Tendsto (fun k => ((pk k - 1 : ℤ) : ℝ) / nk k) atTop (𝓝 w) by
    have := hsuff.add hp1
    rw [add_zero] at this
    refine this.congr fun k => ?_
    simp only [pk]; push_cast; ring
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro a ha
    obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup (belowC_nonempty G.reg c t) (hw ▸ ha)
    have hc1 := G.crdconv hnk (tendsto_const_nhds (x := s)) c
    have hc2 := G.crdconv hnk hit c
    have hlt := (hc1.sub hc2).eventually (gt_mem_nhds (sub_neg.2 hs.2))
    filter_upwards [hF, hlt, hit.eventually (lt_mem_nhds hs.1)] with k hk hk2 hk3
    by_contra hle
    push Not at hle
    have := hk.2.2.2 s ⟨by linarith, hk3.le⟩
    linarith
  · -- upper bound
    intro a ha
    by_contra hfr
    rw [not_eventually] at hfr
    have hfr' := (hfr.and_eventually hF)
    obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hfr'
    -- the subsequence is bounded
    have hmb := hv.comp hψ.tendsto_atTop
    obtain ⟨Mb, hMb⟩ := (hmb.bddAbove_range)
    set q : ℕ → ℝ := fun j => ((pk (ψ j) - 1 : ℤ) : ℝ) / nk (ψ j)
    have hqm : ∀ j, q j ≤ (mk (ψ j) : ℝ) / nk (ψ j) := by
      intro j
      obtain ⟨-, hn, hpm, -⟩ := hP j
      have hn0 : (0 : ℝ) < nk (ψ j) := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right (by push_cast; exact_mod_cast (show pk (ψ j) - 1 ≤ mk (ψ j)
        by omega)) hn0.le
    have hqs : ∀ j, q j ∈ Icc a Mb := fun j =>
      ⟨not_lt.1 (hP j).1, (hqm j).trans (hMb ⟨j, rfl⟩)⟩
    obtain ⟨x, hx, ψ2, hψ2, hq⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc a Mb) hqs
    rw [closure_Icc] at hx
    set ν := ψ ∘ ψ2
    have hν : StrictMono ν := hψ.comp hψ2
    have hnν : Tendsto (fun j => nk (ν j)) atTop atTop := hnk.comp hν.tendsto_atTop
    have hq' : Tendsto (fun j => ((pk (ν j) - 1 : ℤ) : ℝ) / nk (ν j)) atTop (𝓝 x) := hq
    have hxv : x ≤ vZ Z t := le_of_tendsto_of_tendsto' hq' (hv.comp hν.tendsto_atTop)
      (fun j => hqm (ψ2 j))
    have hvt := vZ_lt' G.reg htc
    have hxt : x < t := hxv.trans_lt hvt
    have hit' : Tendsto (fun j => ((ik (ν j) - 1 : ℤ) : ℝ) / nk (ν j)) atTop (𝓝 t) :=
      hit.comp hν.tendsto_atTop
    have hct := (Tendsto.comp (G.crdconv hnk hit c) hν.tendsto_atTop)
    -- the equality at `x`
    have heq : crd c (Z x) = crd c (Z t) := by
      have h1 : Tendsto (fun j => crd c (Zfull (nk (ν j)) (Xs (nk (ν j)))
          (((pk (ν j) - 1 : ℤ) : ℝ) / nk (ν j)))) atTop (𝓝 (crd c (Z x))) :=
        G.crdconv (nk := fun j => nk (ν j)) hnν hq' c
      refine tendsto_nhds_unique h1 (hct.congr fun j => ?_)
      exact ((hP (ψ2 j)).2.2.2.1).symm
    -- the inequality on `[x, t]`
    have hge : ∀ r ∈ Icc x t, crd c (Z t) ≤ crd c (Z r) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with e | hxr
      · rw [← e, heq]
      rcases eq_or_lt_of_le hr.2 with e | hrt
      · rw [e]
      have h1 : Tendsto (fun j => crd c (Zfull (nk (ν j)) (Xs (nk (ν j))) r)) atTop
          (𝓝 (crd c (Z r))) := G.crdconv hnν tendsto_const_nhds c
      refine le_of_tendsto_of_tendsto hct h1 ?_
      filter_upwards [hq'.eventually (gt_mem_nhds hxr), hit'.eventually (lt_mem_nhds hrt)]
        with j hj1 hj2
      exact (hP (ψ2 j)).2.2.2.2 r ⟨hj1.le, hj2.le⟩
    obtain ⟨r, hr, hrlt⟩ := reg_H4 G.reg c htc hxt heq hge (show 0 < (x - a) / 2 + (a - w) / 2 by
      linarith [hx.1])
    have hrb : r ∈ belowC Z c t := ⟨by linarith [hr.2], hrlt⟩
    have := le_csSup (belowC_bdd c t) hrb
    rw [← hw] at this
    linarith [hr.1, hx.1]

/-- `|Z(v) − Z(t)|`, the Euclidean distance. -/
def edist2 (z z' : ℝ × ℝ) : ℝ := √((z.1 - z'.1) ^ 2 + (z.2 - z'.2) ^ 2)

/-- **Boundary lengths.** `n_k^{−1/2} (|X(φ(i_k), i_k)| + 1) → |Z(v_Z(t)) − Z(t)|`. -/
theorem Good.len_tendsto (G : Good Z Xs) {nk : ℕ → ℕ} {ik mk : ℕ → ℤ} {t δ : ℝ}
    (M : Macro Xs nk ik mk t δ) :
    Tendsto (fun k => (lenD (Xs (nk k)) (ik k) : ℝ) / √(nk k : ℝ)) atTop
      (𝓝 (edist2 (Z (vZ Z t)) (Z t))) := by
  obtain ⟨htc, hv, -⟩ := G.item4 M
  have hnk := M.tendsto
  set b0 := bdir Z t
  set c := b0.swap
  have hit := tendsto_sub_one_div hnk M.lim
  have h1 := G.crdconv hnk hv c
  have h2 := G.crdconv hnk hit c
  have hsq : Tendsto (fun k => (1 : ℝ) / √(nk k : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun k => √(nk k : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hnk)
    refine this.inv_tendsto_atTop.congr fun k => ?_
    simp [one_div]
  have hlim := (h1.sub h2).add hsq
  rw [add_zero] at hlim
  -- the target
  have hb := bdd_coneSet G.reg t
  have hin := inCone_Icc_vZ G.cont htc hb (vZ Z t) ⟨le_rfl, (vZ_lt htc hb).le⟩
  have hbd := bdir_eq G.cont G.reg htc
  have htar : edist2 (Z (vZ Z t)) (Z t) = crd c (Z (vZ Z t)) - crd c (Z t) := by
    unfold edist2
    simp only [c, b0] at hbd ⊢
    cases hbt : bdir Z t
    · rw [hbt] at hbd
      simp only [crd, Burger.swap] at hbd ⊢
      rw [hbd, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith [hin.1])]
    · rw [hbt] at hbd
      simp only [crd, Burger.swap] at hbd ⊢
      rw [hbd, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith [hin.2])]
  rw [htar]
  refine hlim.congr' ?_
  filter_upwards [eventually_pos hnk, G.btype_eventually M] with k hn hbt
  obtain ⟨b, hb'⟩ := burger_of_isMatch (M.mat k)
  have hbb : b = b0 := by rw [← btype_eq hb']; exact hbt
  have hlen := len_eq (G.noflex _) (M.mat k) (M.flex k) hb'
  rw [hbb] at hlen
  have hm : mOf (Xs (nk k)) (ik k) = mk k := mOf_eq (M.mat k)
  simp only [lenD, hm]
  rw [Zfull_grid hn (G.noflex _), Zfull_grid hn (G.noflex _)]
  have : ((window (Xs (nk k)) (mk k) (ik k)).orders.length : ℝ) =
      (dB (Xs (nk k)) c (mk k) : ℝ) - dB (Xs (nk k)) c (ik k - 1) := by exact_mod_cast hlen
  push_cast
  rw [this]
  ring

end LP
end GMS
