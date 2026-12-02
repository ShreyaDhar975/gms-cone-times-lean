import GMSConeTimes.LoopShift

/-!
# §2.4: Lemma `prop-all-bubble-conv`

Fix a run start `σ`, `τ = predC Z σ`, and discrete times `ιⁿ`, `θⁿ` approximating them
(`SwitchApprox`, as produced by `Good.inner_outer`). Let `θ̃ⁿ = φ(θⁿ)`, and let `MaxC σ` be the set
of maximal cone times in `(v(σ), σ)`.

* `Good.max_approx`: every `t ∈ MaxC σ` is approximated by a maximal `F`-time `Iₜⁿ` in
  `(θ̃ⁿ, θⁿ)`. That is:
  - eventually `Iₜⁿ` is maximal in `(θ̃ⁿ, θⁿ)`;
  - `Iₜⁿ/n → t`, `φ(Iₜⁿ)/n → v(t)`, `φ_*(Iₜⁿ)/n → u(t)`;
  - the boundary lengths converge.

  `Iₜⁿ` is the maximal `F`-time of item (2) in a rational interval `(α, β)` around `[v(t), t]`.
  It is maximal in `(θ̃ⁿ, θⁿ)` because a larger excursion would converge to `[v(σ), σ]`, hence
  lie in the root chain below `θⁿ`, hence be at most `ιⁿ`. But `ιⁿ/n → τ < σ`.
* `Good.max_cover`: for `ζ > 0` that is not the length of an element of `MaxC σ`, eventually
  every maximal `F`-time in `(θ̃ⁿ, θⁿ)` of area `≥ ζn` is `Iₜⁿ` for some `t ∈ MaxC σ` of length
  `> ζ` (it uses `Imported.LoopRegular.cover`).
* `maxD_disjoint`: two maximal `F`-times in the same window have disjoint excursions.
* `iset_dir`: an element of `maxSet` with `φ_*(i) < θ̃` has the direction of `θ`. So the
  direction condition in `Iset` is automatic, as the paper's proof uses.
* `maxC_disjoint`, `maxC_finite`: the elements of `MaxC σ` have disjoint cone intervals, and
  finitely many of them have length `> ζ`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-- The maximal cone times in `(v(σ), σ)`. -/
def MaxC (Z : ℝ → ℝ × ℝ) (σ : ℝ) : Set ℝ := {t | IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t}

/-! ### Discrete maximal times -/

lemma maxD_disjoint {X : Seq} {a b i i' : ℤ} (h : IsMaxD X a b i) (h' : IsMaxD X a b i')
    (hne : i ≠ i') : i < mOf X i' ∨ i' < mOf X i := by
  rcases excursion_laminar h.1.match h.1.1 h'.1.match h'.1.1 with hd | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd
  · exfalso
    rcases eq_or_lt_of_le h1 with e | e
    · have h1m := h.1.match
      rw [e] at h1m
      exact hne (Sheffield.isMatch_unique X h1m h'.1.match)
    · rcases eq_or_lt_of_le h2 with e2 | e2
      · exact hne e2.symm
      · exact h'.2.2.2 ⟨i, h.1, h.2.1, h.2.2.1, e, e2⟩
  · exfalso
    rcases eq_or_lt_of_le h1 with e | e
    · have h1m := h'.1.match
      rw [e] at h1m
      exact hne (Sheffield.isMatch_unique X h.1.match h1m)
    · rcases eq_or_lt_of_le h2 with e2 | e2
      · exact hne e2
      · exact h.2.2.2 ⟨i', h'.1, h'.2.1, h'.2.2.1, e, e2⟩

/-- The rightmost outer order is a `c`-order matched to `φ_*`. -/
lemma phiStar_spec {X : Seq} {i : ℤ} (hi : IsFT X i) {b : Burger}
    (hb : X (mOf X i) = .burger b) (hne : (outerOrders X i).Nonempty) :
    sSup (outerOrders X i) ∈ outerOrders X i ∧ X (sSup (outerOrders X i)) = .order b.swap ∧
      phiStar X i = mOf X (sSup (outerOrders X i)) := by
  have hmi := hi.match
  obtain ⟨hw1, -, hw3⟩ := window_match_struct hmi hi.1 hb
  have hk := sSup_outer_mem hne
  refine ⟨hk, ?_, by simp only [phiStar, dif_pos hne]⟩
  obtain ⟨hk1, hk2, ⟨p0, hp0⟩, hkp⟩ := hk
  set k := sSup (outerOrders X i)
  have hmem : X k ∈ (window X (mOf X i) (i - 1)).toWord := by
    refine mem_window.2 ⟨k, hk1.le, by omega, rfl, ?_⟩
    rintro ⟨l, hl1, hl2, hl⟩
    have := matched_order (not_burger_of_isMatch hp0) hl
    have := Sheffield.Proved.AM.isMatch_inj X this hp0
    rw [mOf_eq hp0] at hkp
    omega
  simp only [Reduced.toWord, List.mem_append, List.mem_map, hw1] at hmem
  rcases hmem with ⟨d, hd, e⟩ | ⟨y, hy, e⟩
  · rw [← e, Sheffield.Proved.ord_ok d b (hw3 d hd)]
  · simp at hy; subst hy; exact absurd e.symm (not_burger_of_isMatch hp0 _)

/-- **The direction condition of `Iⱼ` is automatic.** -/
lemma iset_dir {X : Seq} {θ i : ℤ} (hθ : IsFT X θ) (hi : IsMaxD X (mOf X θ) θ i)
    (hlt : phiStar X i < mOf X θ) : fdir X i = fdir X θ := by
  obtain ⟨B, hB⟩ := burger_of_isMatch hθ.match
  obtain ⟨b, hb⟩ := burger_of_isMatch hi.1.match
  have hne : (outerOrders X i).Nonempty := by
    by_contra h
    simp only [phiStar, dif_neg h] at hlt
    linarith [hi.2.1]
  obtain ⟨hk, hXk, hp⟩ := phiStar_spec hi.1 hb hne
  set k := sSup (outerOrders X i)
  obtain ⟨hk1, hk2, ⟨p0, hp0⟩, -⟩ := hk
  rw [hp, mOf_eq hp0] at hlt
  -- `k` is unmatched in `X(θ̃, θ − 1)`
  obtain ⟨hw1, -, hw3⟩ := window_match_struct hθ.match hθ.1 hB
  have hmem : X k ∈ (window X (mOf X θ) (θ - 1)).toWord := by
    refine mem_window.2 ⟨k, by linarith [hi.2.1], by linarith [hi.2.2.1], rfl, ?_⟩
    rintro ⟨l, hl1, hl2, hl⟩
    have := matched_order (not_burger_of_isMatch hp0) hl
    have := Sheffield.Proved.AM.isMatch_inj X this hp0
    omega
  simp only [Reduced.toWord, List.mem_append, List.mem_map, hw1] at hmem
  have hbB : b.swap = B.swap := by
    rcases hmem with ⟨d, hd, e⟩ | ⟨y, hy, e⟩
    · rw [Sheffield.Proved.ord_ok d B (hw3 d hd), hXk] at e
      exact (Sym.order.inj e).symm
    · simp at hy; subst hy; rw [hXk] at e; simp at e
  have : b = B := by cases b <;> cases B <;> simp_all [Burger.swap]
  simp only [fdir, btype_eq hb, btype_eq hB, this]

/-! ### Continuum maximal times -/

lemma maxC_disjoint (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {σ t t' : ℝ}
    (ht : t ∈ MaxC Z σ) (ht' : t' ∈ MaxC Z σ) (hne : t ≠ t') :
    t ≤ vZ Z t' ∨ t' ≤ vZ Z t := by
  rcases cone_laminar hZ hreg ht.1 ht'.1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h2' : t < t' := lt_of_le_of_ne h2 hne
    have h1' : vZ Z t' < vZ Z t := lt_of_le_of_ne h1 (fun e => hne (hdv t t' ht.1 ht'.1 e.symm))
    exact ht.2.2 ⟨t', ht'.1, ht'.2.1, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · exfalso
    have h2' : t' < t := lt_of_le_of_ne h2 (Ne.symm hne)
    have h1' : vZ Z t < vZ Z t' := lt_of_le_of_ne h1 (fun e => hne (hdv t t' ht.1 ht'.1 e))
    exact ht'.2.2 ⟨t, ht.1, ht.2.1, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

lemma maxC_sub (hreg : ConeReg Z) {σ t : ℝ} (ht : t ∈ MaxC Z σ) :
    vZ Z σ < vZ Z t ∧ t < σ := by
  have hvt := (vZ_lt' hreg ht.1).le
  exact ⟨(ht.2.1 ⟨le_rfl, hvt⟩).1, (ht.2.1 ⟨hvt, le_rfl⟩).2⟩


/-! ### Approximation of a maximal cone time -/

/-- The output of `max_approx`. -/
structure MaxApprox (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) (θ : ℕ → ℤ) (t : ℝ) (It : ℕ → ℤ) : Prop where
  ev : ∀ᶠ n in atTop, IsMaxD (Xs n) (mOf (Xs n) (θ n)) (θ n) (It n)
  lim : Tendsto (fun n => (It n : ℝ) / n) atTop (𝓝 t)
  limm : Tendsto (fun n => (mOf (Xs n) (It n) : ℝ) / n) atTop (𝓝 (vZ Z t))
  limu : Tendsto (fun n => (phiStar (Xs n) (It n) : ℝ) / n) atTop (𝓝 (uZ Z t))
  liml : Tendsto (fun n => (lenD (Xs n) (It n) : ℝ) / √(n : ℝ)) atTop
    (𝓝 (edist2 (Z (vZ Z t)) (Z t)))
  dir : ∀ᶠ n in atTop, fdir (Xs n) (It n) = bdir Z t

lemma nat_pos_of_ge {n : ℕ} (h : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast h

/-- A sequence of `F`-times below `θⁿ` cannot converge to `[v(σ), σ]`: it would lie in the root
chain below `θⁿ`, hence be at most `ιⁿ`, while `ιⁿ/n → τ < σ`. -/
lemma Good.not_to_sigma (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ι θ : ℕ → ℤ}
    (S : SwitchApprox Z Xs (predC Z σ) σ ι θ) {ν : ℕ → ℕ} (hν : StrictMono ν) {w : ℕ → ℤ}
    (hw : ∀ i, IsFT (Xs (ν i)) (w i)) (hwθ : ∀ i, w i < θ (ν i))
    (hl : Tendsto (fun i => (w i : ℝ) / ν i) atTop (𝓝 σ))
    (hm : Tendsto (fun i => (mOf (Xs (ν i)) (w i) : ℝ) / ν i) atTop (𝓝 (vZ Z σ))) : False := by
  have hσR := hs.1
  have hτσ := hs.pred.1.2.1
  have hev := hν.tendsto_atTop.eventually (S.ev.and (eventually_ge_atTop 1))
  have hle : ∀ᶠ i in atTop, w i ≤ ι (ν i) := by
    filter_upwards [hev, hm.eventually (gt_mem_nhds hσR.2.1), hl.eventually (lt_mem_nhds hσR.2.2)]
      with i hi h1 h2
    have hn0 := nat_pos_of_ge hi.2
    have hR : w i ∈ RootD (Xs (ν i)) := by
      refine ⟨hw i, ?_, ?_⟩
      · have : (mOf (Xs (ν i)) (w i) : ℝ) < 0 := by
          by_contra h; push Not at h; linarith [div_nonneg h hn0.le]
        exact_mod_cast this.le
      · have : (0 : ℝ) < w i := by
          by_contra h; push Not at h; linarith [div_nonpos_of_nonpos_of_nonneg h hn0.le]
        exact_mod_cast this.le
    by_contra hlt
    push Not at hlt
    exact absurd (hi.1.2.1.2.2 (w i) hR hlt) (not_le.2 (hwθ i))
  have := le_of_tendsto_of_tendsto hl (S.limI.comp hν.tendsto_atTop) (by
    filter_upwards [hle, hν.tendsto_atTop.eventually (eventually_ge_atTop 1)] with i hi hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (nat_pos_of_ge hn).le)
  linarith

set_option maxHeartbeats 4000000 in
/-- **Every maximal cone time in `(v(σ), σ)` is approximated by a maximal `F`-time in
`(θ̃ⁿ, θⁿ)`.** -/
theorem Good.max_approx (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ι θ : ℕ → ℤ}
    (S : SwitchApprox Z Xs (predC Z σ) σ ι θ) {t : ℝ} (ht : t ∈ MaxC Z σ) :
    ∃ It : ℕ → ℤ, MaxApprox Z Xs θ t It := by
  classical
  obtain ⟨hvσt, htσ⟩ := maxC_sub G.reg ht
  have hvt := vZ_lt' G.reg ht.1
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn hvσt
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn htσ
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hvt
  have htmax : IsMaximalConeTime Z (Ioo (α : ℝ) β) t := by
    refine ⟨ht.1, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rintro ⟨t', ht', hsub, hin⟩
    exact ht.2.2 ⟨t', ht', fun x hx => by
      have := hsub hx; exact ⟨by linarith [this.1], by linarith [this.2]⟩, hin⟩
  have h2 := G.h2 α a β (by exact_mod_cast hα2.trans ha1) (by exact_mod_cast ha2.trans hβ1) t
    htmax ⟨ha1.le, ha2.le⟩
  have hex : ∀ᶠ n in atTop, ∃ q : ℤ × ℤ, IsMaxFT n (Xs n) α β q.1 q.2 ∧
      (q.1 : ℝ) ≤ (a : ℝ) * n ∧ (a : ℝ) * n ≤ q.2 := by
    filter_upwards [h2.eventually (lt_mem_nhds (show ((a : ℝ) + t) / 2 < t by linarith)),
      eventually_ge_atTop 1] with n hn hn1
    by_contra hno
    have e : tMax n (Xs n) α β a = (⌊(a : ℝ) * n⌋ : ℝ) / n := by unfold tMax; rw [dif_neg hno]
    rw [e] at hn
    have hn0 := nat_pos_of_ge hn1
    have : (⌊(a : ℝ) * n⌋ : ℝ) / n ≤ a := by
      rw [div_le_iff₀ hn0]; exact Int.floor_le _
    linarith
  set mt : ℕ → ℤ := fun n => (iMaxD n (Xs n) α β a).1
  set It : ℕ → ℤ := fun n => (iMaxD n (Xs n) α β a).2
  have hval : ∀ᶠ n in atTop, tMax n (Xs n) α β a = (It n : ℝ) / n := by
    filter_upwards [hex] with n hn
    simp only [It]; unfold tMax iMaxD; rw [dif_pos hn, dif_pos hn]
  have hIlim : Tendsto (fun n => (It n : ℝ) / n) atTop (𝓝 t) := h2.congr' hval
  have hspec : ∀ᶠ n in atTop, IsMaxFT n (Xs n) α β (mt n) (It n) ∧ (mt n : ℝ) ≤ a * n ∧
      (a : ℝ) * n ≤ It n := by
    filter_upwards [hex] with n hn
    have e : iMaxD n (Xs n) α β a = hn.choose := by unfold iMaxD; rw [dif_pos hn]
    simp only [mt, It, e]
    exact hn.choose_spec
  have hδ : 0 < (t - a) / 2 := by linarith
  have hFT : ∀ᶠ n in atTop, FT (Xs n) (mt n) (It n) ∧
      (t - a) / 2 ≤ ((It n - mt n : ℤ) : ℝ) / n := by
    filter_upwards [hspec, hIlim.eventually (lt_mem_nhds (show ((a : ℝ) + t) / 2 < t by linarith)),
      eventually_ge_atTop 1] with n hn h1 hn1
    have hn0 := nat_pos_of_ge hn1
    refine ⟨hn.1.1, ?_⟩
    have : (mt n : ℝ) / n ≤ a := by rw [div_le_iff₀ hn0]; exact hn.2.1
    have e : ((It n - mt n : ℤ) : ℝ) / n = (It n : ℝ) / n - (mt n : ℝ) / n := by push_cast; ring
    rw [e]; linarith
  obtain ⟨htc, hmv, hdir, hu, hlen⟩ := G.seqk strictMono_id hδ hFT hIlim
  have hmOf : ∀ᶠ n in atTop, mOf (Xs n) (It n) = mt n := by
    filter_upwards [hspec] with n hn; exact mOf_eq hn.1.1.2
  -- the window
  have hwin : ∀ᶠ n in atTop, mOf (Xs n) (θ n) < mt n ∧ It n < θ n := by
    filter_upwards [hspec, S.limQm.eventually (gt_mem_nhds hα1), S.limQ.eventually (lt_mem_nhds hβ2),
      eventually_ge_atTop 1] with n hn h1 h2 hn1
    have hn0 := nat_pos_of_ge hn1
    rw [div_lt_iff₀ hn0] at h1
    rw [lt_div_iff₀ hn0] at h2
    obtain ⟨-, ⟨hI1, hI2⟩, -⟩ := hn.1
    constructor
    · have : (mOf (Xs n) (θ n) : ℝ) < mt n := by linarith
      exact_mod_cast this
    · have : (It n : ℝ) < θ n := by linarith
      exact_mod_cast this
  -- maximality in the window
  have hmax : ∀ᶠ n in atTop, ¬ ∃ i', IsFT (Xs n) i' ∧ mOf (Xs n) (θ n) < mOf (Xs n) i' ∧
      i' < θ n ∧ mOf (Xs n) i' < mt n ∧ It n < i' := by
    by_contra hfr
    rw [not_eventually] at hfr
    obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop (hfr.and_eventually
      ((((hspec.and hFT).and hwin).and hmOf).and (eventually_ge_atTop 1)))
    have hP' : ∀ i, ∃ w, IsFT (Xs (ψ i)) w ∧ mOf (Xs (ψ i)) (θ (ψ i)) < mOf (Xs (ψ i)) w ∧
        w < θ (ψ i) ∧ mOf (Xs (ψ i)) w < mt (ψ i) ∧ It (ψ i) < w := fun i => by
      have := (hP i).1; push Not at this; exact this
    choose w hw1 hw2 hw3 hw4 hw5 using hP'
    have hn0 : ∀ i, (0 : ℝ) < ψ i := fun i => nat_pos_of_ge (hP i).2.2
    obtain ⟨B, hB⟩ := (S.limQ.comp hψ.tendsto_atTop).bddAbove_range
    have hbd : ∀ i, (w i : ℝ) / ψ i ∈ Icc (a : ℝ) B := by
      intro i
      refine ⟨?_, le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (hw3 i).le)
        (hn0 i).le) (hB ⟨i, rfl⟩)⟩
      rw [le_div_iff₀ (hn0 i)]
      have := (hP i).2.1.1.1.1.2.2
      have h5 : (It (ψ i) : ℝ) < w i := by exact_mod_cast hw5 i
      linarith
    obtain ⟨s, -, ψ2, hψ2, hsl⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hbd
    have hν : StrictMono (fun i => ψ (ψ2 i)) := hψ.comp hψ2
    have hsl' : Tendsto (fun i => (w (ψ2 i) : ℝ) / ψ (ψ2 i)) atTop (𝓝 s) := hsl
    have hFTw : ∀ᶠ i in atTop, FT (Xs (ψ (ψ2 i))) (mOf (Xs (ψ (ψ2 i))) (w (ψ2 i))) (w (ψ2 i)) ∧
        (t - a) / 2 ≤ ((w (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (w (ψ2 i)) : ℤ) : ℝ) / ψ (ψ2 i) := by
      refine Eventually.of_forall fun i => ⟨(hw1 (ψ2 i)).ft, le_trans (hP (ψ2 i)).2.1.1.1.2.2 ?_⟩
      refine div_le_div_of_nonneg_right ?_ (hn0 _).le
      have := hw4 (ψ2 i); have := hw5 (ψ2 i)
      exact_mod_cast (show It (ψ (ψ2 i)) - mt (ψ (ψ2 i)) ≤
        w (ψ2 i) - mOf (Xs (ψ (ψ2 i))) (w (ψ2 i)) by omega)
    obtain ⟨hsc, hsv, -⟩ := G.seqk hν hδ hFTw hsl'
    have hIν := hIlim.comp hν.tendsto_atTop
    have hmν := hmv.comp hν.tendsto_atTop
    have hts : t ≤ s := le_of_tendsto_of_tendsto' hIν hsl' fun i =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hw5 (ψ2 i)).le) (hn0 _).le
    have hvs : vZ Z s ≤ vZ Z t := le_of_tendsto_of_tendsto' hsv hmν fun i =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hw4 (ψ2 i)).le) (hn0 _).le
    have hsσ : s ≤ σ := le_of_tendsto_of_tendsto' hsl' (S.limQ.comp hν.tendsto_atTop) fun i =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hw3 (ψ2 i)).le) (hn0 _).le
    have hvσs : vZ Z σ ≤ vZ Z s := le_of_tendsto_of_tendsto' (S.limQm.comp hν.tendsto_atTop) hsv
      fun i => div_le_div_of_nonneg_right (by exact_mod_cast (hw2 (ψ2 i)).le) (hn0 _).le
    -- not inside `(α, β)`
    have hout : vZ Z s ≤ α ∨ (β : ℝ) ≤ s := by
      by_contra hno
      push Not at hno
      obtain ⟨i, hi1, hi2⟩ := ((hsv.eventually (lt_mem_nhds hno.1)).and
        (hsl'.eventually (gt_mem_nhds hno.2))).exists
      rw [lt_div_iff₀ (hn0 _)] at hi1
      rw [div_lt_iff₀ (hn0 _)] at hi2
      exact (hP (ψ2 i)).2.1.1.1.1.1.2.2 ⟨_, _, (hw1 (ψ2 i)).ft, ⟨hi1, hi2⟩, hw4 (ψ2 i),
        hw5 (ψ2 i)⟩
    have hsne : s ≠ t := by rintro rfl; rcases hout with h | h <;> linarith
    have hvsne : vZ Z s ≠ vZ Z t := fun e => hsne (G.dv s t hsc ht.1 e)
    have hts' : t < s := lt_of_le_of_ne hts (Ne.symm hsne)
    have hvs' : vZ Z s < vZ Z t := lt_of_le_of_ne hvs hvsne
    -- hence `s = σ`
    have hsσ' : s = σ := by
      by_contra hne
      have hsσ2 : s < σ := lt_of_le_of_ne hsσ hne
      have hvσ2 : vZ Z σ < vZ Z s := lt_of_le_of_ne hvσs (fun e => hne (G.dv s σ hsc hs.1.1 e.symm))
      exact ht.2.2 ⟨s, hsc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    rw [hsσ'] at hsl' hsv
    exact G.not_to_sigma hs S hν (fun i => hw1 (ψ2 i)) (fun i => hw3 (ψ2 i)) hsl' hsv
  refine ⟨It, ⟨?_, hIlim, ?_, hu, hlen, ?_⟩⟩
  · filter_upwards [hspec, hwin, hmax, hmOf] with n h1 h2 h3 h4
    refine ⟨⟨h1.1.1.1, mt n, h1.1.1.2⟩, by rw [h4]; exact h2.1, h2.2, ?_⟩
    rw [h4]; exact h3
  · refine hmv.congr' ?_
    filter_upwards [hmOf] with n h; rw [h]; rfl
  · filter_upwards [hdir, hmOf] with n h1 h2
    simp only [fdir, h2]; exact h1

/-! ### Every macroscopic discrete bubble is approximated -/

/-- A cone interval strictly inside `(v(σ), σ)` lies in a maximal one (by `cover`). -/
lemma Good.cover_exists (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {s : ℝ}
    (hsc : IsConeTime Z s) (h1 : vZ Z σ < vZ Z s) (h2 : s < σ) :
    ∃ t' ∈ MaxC Z σ, vZ Z t' ≤ vZ Z s ∧ s ≤ t' := by
  have hvs := vZ_lt' G.reg hsc
  have hsub : Ioo (vZ Z s) s ⊆ Ioo (vZ Z σ) σ := fun x hx => ⟨h1.trans hx.1, hx.2.trans h2⟩
  have hae2 := ae_restrict_of_ae_restrict_of_subset hsub (G.cover σ hs)
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (vZ Z s) s)), x ∈ Ioo (vZ Z s) s :=
    ae_restrict_mem measurableSet_Ioo
  haveI : (ae (volume.restrict (Ioo (vZ Z s) s))).NeBot := by
    rw [ae_neBot]
    intro h
    rw [Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h
    linarith
  obtain ⟨x, ⟨t', ht', hx⟩, hxs⟩ := (hae2.and hmem).exists
  rcases cone_laminar G.cont G.reg hsc ht'.1 with (h | h) | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · linarith [hx.1, hxs.2]
  · linarith [hx.2, hxs.1]
  · exact ⟨t', ht', h3, h4⟩
  · by_cases e : t' = s
    · subst e; exact ⟨t', ht', le_rfl, le_rfl⟩
    · exfalso
      have h4' : t' < s := lt_of_le_of_ne h4 e
      have h3' : vZ Z s < vZ Z t' := lt_of_le_of_ne h3 (fun e' => e (G.dv t' s ht'.1 hsc e'.symm))
      exact ht'.2.2 ⟨s, hsc, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Every maximal `F`-time in `(θ̃ⁿ, θⁿ)` of area `≥ ζn` is eventually one of the `Iₜⁿ`.** -/
theorem Good.max_cover (G : Good Z Xs) {σ : ℝ} (hs : IsStart Z σ) {ι θ : ℕ → ℤ}
    (S : SwitchApprox Z Xs (predC Z σ) σ ι θ) {ζ : ℝ} (hζ : 0 < ζ)
    (hζl : ∀ t ∈ MaxC Z σ, t - vZ Z t ≠ ζ) (It : ℝ → ℕ → ℤ)
    (hIt : ∀ t ∈ MaxC Z σ, MaxApprox Z Xs θ t (It t)) :
    ∀ᶠ n in atTop, ∀ i, IsMaxD (Xs n) (mOf (Xs n) (θ n)) (θ n) i →
      ζ * n ≤ ((i - mOf (Xs n) i : ℤ) : ℝ) → ∃ t ∈ MaxC Z σ, ζ < t - vZ Z t ∧ i = It t n := by
  classical
  by_contra hfr
  rw [not_eventually] at hfr
  obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop (hfr.and_eventually
    (eventually_ge_atTop 1))
  have hP' : ∀ k, ∃ w, IsMaxD (Xs (ψ k)) (mOf (Xs (ψ k)) (θ (ψ k))) (θ (ψ k)) w ∧
      ζ * ψ k ≤ ((w - mOf (Xs (ψ k)) w : ℤ) : ℝ) ∧
      ∀ t ∈ MaxC Z σ, ζ < t - vZ Z t → w ≠ It t (ψ k) := fun k => by
    have := (hP k).1
    push Not at this
    exact this
  choose w hw1 hw2 hw3 using hP'
  have hn0 : ∀ k, (0 : ℝ) < ψ k := fun k => nat_pos_of_ge (hP k).2
  obtain ⟨B, hB⟩ := (S.limQ.comp hψ.tendsto_atTop).bddAbove_range
  obtain ⟨A, hA⟩ := (S.limQm.comp hψ.tendsto_atTop).bddBelow_range
  have hbd : ∀ k, (w k : ℝ) / ψ k ∈ Icc A B := by
    intro k
    refine ⟨le_trans (hA ⟨k, rfl⟩) (div_le_div_of_nonneg_right ?_ (hn0 k).le),
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (hw1 k).2.2.1.le) (hn0 k).le)
        (hB ⟨k, rfl⟩)⟩
    have := (hw1 k).2.1; have := (hw1 k).1.lt
    exact_mod_cast (show mOf (Xs (ψ k)) (θ (ψ k)) ≤ w k by omega)
  obtain ⟨s, -, ψ2, hψ2, hsl⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hbd
  have hν : StrictMono (fun k => ψ (ψ2 k)) := hψ.comp hψ2
  have hsl' : Tendsto (fun k => (w (ψ2 k) : ℝ) / ψ (ψ2 k)) atTop (𝓝 s) := hsl
  have hFTw : ∀ᶠ k in atTop, FT (Xs (ψ (ψ2 k))) (mOf (Xs (ψ (ψ2 k))) (w (ψ2 k))) (w (ψ2 k)) ∧
      ζ ≤ ((w (ψ2 k) - mOf (Xs (ψ (ψ2 k))) (w (ψ2 k)) : ℤ) : ℝ) / ψ (ψ2 k) :=
    Eventually.of_forall fun k => ⟨(hw1 (ψ2 k)).1.ft, by
      rw [le_div_iff₀ (hn0 _)]; linarith [hw2 (ψ2 k)]⟩
  obtain ⟨hsc, hsv, -⟩ := G.seqk hν hζ hFTw hsl'
  have hsσ : s ≤ σ := le_of_tendsto_of_tendsto' hsl' (S.limQ.comp hν.tendsto_atTop) fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast (hw1 (ψ2 k)).2.2.1.le) (hn0 _).le
  have hvσs : vZ Z σ ≤ vZ Z s := le_of_tendsto_of_tendsto' (S.limQm.comp hν.tendsto_atTop) hsv
    fun k => div_le_div_of_nonneg_right (by exact_mod_cast (hw1 (ψ2 k)).2.1.le) (hn0 _).le
  have hlen : ζ ≤ s - vZ Z s := by
    refine ge_of_tendsto (area_tendsto hsl' hsv) (Eventually.of_forall fun k => ?_)
    rw [le_div_iff₀ (hn0 _)]; linarith [hw2 (ψ2 k)]
  have hsne : s ≠ σ := by
    rintro rfl
    exact G.not_to_sigma hs S hν (fun k => (hw1 (ψ2 k)).1) (fun k => (hw1 (ψ2 k)).2.2.1) hsl' hsv
  have hsσ' : s < σ := lt_of_le_of_ne hsσ hsne
  have hvσs' : vZ Z σ < vZ Z s := lt_of_le_of_ne hvσs (fun e => hsne (G.dv s σ hsc hs.1.1 e.symm))
  obtain ⟨t', ht', h3, h4⟩ := G.cover_exists hs hsc hvσs' hsσ'
  have hvs := vZ_lt' G.reg hsc
  have hlt' : ζ < t' - vZ Z t' := lt_of_le_of_ne (by linarith) (Ne.symm (hζl t' ht'))
  have M := hIt t' ht'
  have hdisj : ∀ᶠ k in atTop, w (ψ2 k) < mOf (Xs (ψ (ψ2 k))) (It t' (ψ (ψ2 k))) ∨
      It t' (ψ (ψ2 k)) < mOf (Xs (ψ (ψ2 k))) (w (ψ2 k)) := by
    filter_upwards [hν.tendsto_atTop.eventually M.ev] with k hk
    exact maxD_disjoint (hw1 (ψ2 k)) hk (hw3 (ψ2 k) t' ht' hlt')
  have hlim1 := M.lim.comp hν.tendsto_atTop
  have hlim2 := M.limm.comp hν.tendsto_atTop
  by_cases hc1 : s ≤ vZ Z t'
  · linarith
  · by_cases hc2 : t' ≤ vZ Z s
    · linarith
    · push Not at hc1 hc2
      obtain ⟨k, hk1, hk2, hk3⟩ := ((hsl'.sub hlim2).eventually (lt_mem_nhds (sub_pos.2 hc1))).and
        (((hlim1.sub hsv).eventually (lt_mem_nhds (sub_pos.2 hc2))).and hdisj) |>.exists
      simp only [Function.comp_apply] at hk1 hk2
      have hn := hn0 (ψ2 k)
      rcases hk3 with h | h
      · have : (w (ψ2 k) : ℝ) / ψ (ψ2 k) <
            (mOf (Xs (ψ (ψ2 k))) (It t' (ψ (ψ2 k))) : ℝ) / ψ (ψ2 k) :=
          div_lt_div_of_pos_right (by exact_mod_cast h) hn
        linarith
      · have : (It t' (ψ (ψ2 k)) : ℝ) / ψ (ψ2 k) <
            (mOf (Xs (ψ (ψ2 k))) (w (ψ2 k)) : ℝ) / ψ (ψ2 k) :=
          div_lt_div_of_pos_right (by exact_mod_cast h) hn
        linarith

end LP
end GMS
