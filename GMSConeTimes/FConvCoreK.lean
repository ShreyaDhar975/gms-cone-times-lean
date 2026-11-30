import GMSConeTimes.FConvCore

/-!
# The core of `prop-F-conv` with a margin `κ` (for the conditioned corollary)

`fconv_core_k`: `fconv_core` with the window `[a − r − κ, b + κ]` in place of `[a − r − 1, b + 1]`
(and `τ + κ ≤ b`), and the late-`F` event needed only at stopping indices `j ≤ ⌈τ n⌉`.
`fconv_lower`: every `i ∈ Iset` with `i/n ≤ b` is `ζ₁`-close to a time of `tauSet`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

set_option maxHeartbeats 1000000 in
theorem fconv_core_k {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hmatch : ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i)
    {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b r ε ζ1 δ1 δ2 δ ζ2 τ κ : ℝ} (hr : 0 < r)
    (hτ : τ ∈ tauSet Z a r) (hτmin : ∀ t ∈ tauSet Z a r, τ ≤ t) (hτb : τ + κ ≤ b)
    (hZb : ZbarProp a b r δ2 ζ1 Z)
    (hmod : ∀ t ∈ Icc (a - r - κ) (b + κ), ∀ s ∈ Icc (a - r - κ) (b + κ), |t - s| ≤ ζ2 →
      ‖Z t - Z s‖ ≤ δ / 4)
    (hclose : ∀ t ∈ Icc (a - r - κ) (b + κ), ‖Zfull n X t - Z t‖ ≤ δ / 4)
    (hδ0 : 0 < δ) (hδδ1 : δ ≤ δ1) (hδδ2 : 3 / 2 * δ < δ2) (hζ1 : ζ1 < ε) (hnζ2 : 1 / (n : ℝ) ≤ ζ2)
    (hnδ : 2 / √(n : ℝ) ≤ δ) (hnε : 1 / (n : ℝ) ≤ ε) (hnκ : 1 / (n : ℝ) ≤ κ)
    (hLF : ∀ j, j ≤ ⌈τ * n⌉ → Sj n X δ r a j → tr j X ∈ LFe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ))) :
    tauClose n X a r τ (2 * ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hn1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hnε
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hnκ
  have hτa : a ≤ τ := hτ.1
  have hcoτ : coneR Z r τ := hτ.2
  have hcrd : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c u ≤ crd c v + δ / 4 :=
    fun c u v h => by linarith [crd_sub_le_norm c u v]
  have hcrd' : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c v ≤ crd c u + δ / 4 :=
    fun c u v h => by rw [norm_sub_rev] at h; linarith [crd_sub_le_norm c v u]
  -- Step 1: `condD` holds at `j₀ = ⌈τn⌉`
  set j0 : ℤ := ⌈τ * n⌉
  have hj0a : ⌈a * n⌉ ≤ j0 := Int.ceil_le_ceil (by nlinarith)
  have hj0_1 : τ ≤ (j0 : ℝ) / n := by rw [le_div_iff₀ hn0]; exact Int.le_ceil _
  have hj0_2 : (j0 : ℝ) / n ≤ τ + 1 / n := by
    rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
    exact (Int.ceil_lt_add_one _).le
  have hcond0 : condD n X δ r j0 := by
    intro s hs c
    set t0 := (j0 : ℝ) / n
    set s' := max (τ - r) (min s τ)
    have hs'1 : τ - r ≤ s' := le_max_left _ _
    have hs'2 : s' ≤ τ := max_le (by linarith) (min_le_right _ _)
    have hss' : |s - s'| ≤ ζ2 := by
      rw [abs_le]
      constructor
      · have : s' ≤ max (τ - r) s := max_le_max le_rfl (min_le_left _ _)
        have : max (τ - r) s = s := max_eq_right (by linarith [hs.1])
        linarith
      · have : min s τ ≤ s' := le_max_right _ _
        rcases le_total s τ with h | h
        · rw [min_eq_left h] at this; linarith
        · rw [min_eq_right h] at this; linarith [hs.2]
    have hdom : ∀ x, a - r - κ ≤ x → x ≤ b + κ → x ∈ Icc (a - r - κ) (b + κ) := fun x h1 h2 => ⟨h1, h2⟩
    have hb1 : τ + 1 / n ≤ b + κ := by linarith
    have ht0d := hdom t0 (by linarith) (by linarith)
    have hτd := hdom τ (by linarith) (by linarith)
    have hsd := hdom s (by linarith [hs.1]) (by linarith [hs.2])
    have hs'd := hdom s' (by linarith) (by linarith)
    have e1 := hcrd c _ _ (hclose t0 ht0d)
    have e2 := hcrd c _ _ (hmod t0 ht0d τ hτd (by rw [abs_of_nonneg (by linarith)]; linarith))
    have e3 : crd c (Z τ) ≤ crd c (Z s') := by
      have := hcoτ s' ⟨hs'1, hs'2⟩
      cases c
      · exact this.2
      · exact this.1
    have e4 := hcrd c _ _ (hmod s' hs'd s hsd (by rw [abs_sub_comm]; exact hss'))
    have e5 := hcrd' c _ _ (hclose s hsd)
    linarith
  -- Step 2: the least such `j`
  obtain ⟨j, ⟨hjc, hja⟩, hjmin⟩ := Int.exists_least_of_bdd (P := fun j => condD n X δ r j ∧
    ⌈a * n⌉ ≤ j) ⟨⌈a * n⌉, fun z hz => hz.2⟩ ⟨j0, hcond0, hj0a⟩
  have hSj : Sj n X δ r a j := ⟨hjc, hja, fun j' h1 h2 hc => by
    have := hjmin j' ⟨hc, h1⟩; omega⟩
  have hjj0 : j ≤ j0 := hjmin j0 ⟨hcond0, hj0a⟩
  have hjn_up : (j : ℝ) / n ≤ τ + 1 / n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hjj0) hn0.le).trans hj0_2
  have hjn_a : a ≤ (j : ℝ) / n := by
    rw [le_div_iff₀ hn0]
    exact (Int.le_ceil (a * n)).trans (by exact_mod_cast hja)
  -- `τ − ζ₁ ≤ j/n`
  have hjn_low : τ - ζ1 ≤ (j : ℝ) / n := by
    have hMf : ∀ c, Mf c r Z ((j : ℝ) / n) < δ2 := by
      refine (condS_iff_Mf hZ hr.le _ _).1 fun s hs c => ?_
      have hb1 : τ + 1 / n ≤ b + κ := by linarith
      have htd : (j : ℝ) / n ∈ Icc (a - r - κ) (b + κ) := ⟨by linarith, by linarith⟩
      have hsd : s ∈ Icc (a - r - κ) (b + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have e1 := hcrd' c _ _ (hclose _ htd)
      have e2 := hjc s ⟨hs.1, hs.2⟩ c
      have e3 := hcrd c _ _ (hclose _ hsd)
      linarith
    have hjb : (j : ℝ) / n ∈ Icc a b := ⟨hjn_a, by linarith⟩
    obtain ⟨s, hs, hsj, hs0⟩ := hZb _ hjb hMf
    have hsτ : s ∈ tauSet Z a r := ⟨hs.1, (coneR_iff_Mf hZ hr.le s).2 hs0⟩
    have := hτmin s hsτ
    rw [abs_le] at hsj
    linarith
  -- Step 3: the late `F` after `j` gives an element of `Iset`
  obtain ⟨i', hi'1, hi'2, hi'0, hi'3, hi'4, hi'6⟩ := hLF j hjj0 hSj
  have hw1 : window (tr j X) 1 ((i' : ℤ) - 1) = window X (j + 1) (j + i' - 1) := by
    rw [window_tr]; congr 1 <;> ring
  have hXi : X (j + i') = .flex := by
    rw [add_comm]; exact hi'4
  obtain ⟨m, hm, hmi⟩ := hmatch _ hXi
  set i := j + (i' : ℤ)
  have hij : j < i := by simp only [i]; omega
  have hbf : (window X (j + 1) (i - 1)).burgers = [] := by
    rw [← hw1]; exact hi'3
  have hcount : ∀ c, cB (window X (j - ⌊r * n⌋₊ + 1) j) c ≤ cO (window X (j + 1) (i - 1)) c := by
    intro c
    have h1 := cB_of_cond hn hX hr.le hδ0.le hjc c
    have h2 := hi'6 c
    rw [hw1] at h2
    have : (cB (window X (j - ⌊r * n⌋₊ + 1) j) c : ℝ) ≤ cO (window X (j + 1) (i - 1)) c := by
      have := mul_le_mul_of_nonneg_right hδδ1 hsq.le
      linarith
    exact_mod_cast this
  have hmfar := match_far hmi hXi hij hbf hcount
  have hiI : i ∈ Iset n X a r := by
    refine ⟨?_, hXi, m, hm, ?_⟩
    · have : (j : ℝ) ≤ i := by exact_mod_cast hij.le
      have := Int.le_ceil (a * n)
      have : ((⌈a * n⌉ : ℤ) : ℝ) ≤ j := by exact_mod_cast hja
      linarith
    · have h1 : (⌊r * n⌋₊ : ℝ) + 1 ≤ ((i - m : ℤ) : ℝ) := by
        have : (⌊r * n⌋₊ : ℤ) + 1 ≤ i - m := by simp only [i] at hmfar ⊢; omega
        exact_mod_cast this
      have h2 := Nat.lt_floor_add_one (r * n)
      linarith
  -- Step 4: the least element of `Iset`
  obtain ⟨ι, hιI, hιmin⟩ := Int.exists_least_of_bdd (P := fun z => z ∈ Iset n X a r)
    ⟨⌈a * n⌉, fun z hz => Int.ceil_le.2 hz.1⟩ ⟨i, hiI⟩
  have hιi : ι ≤ i := hιmin i hiI
  have hιj : j ≤ ι := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m', hm', hmi'⟩ := hmatch ι hιI.2.1
    obtain ⟨m'', hm'', hri⟩ := hιI.2.2
    rw [hm'] at hm''
    cases hm''
    have hc := cond_of_Iset hn hX hnδ hmi' hιI.2.1 hri
    exact hSj.2.2 ι (Int.ceil_le.2 hιI.1) hlt hc
  refine ⟨ι, ⟨hιI, fun z hz => hιmin z hz⟩, ?_⟩
  have h1 : (j : ℝ) / n ≤ (ι : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hιj) hn0.le
  have h2 : (ι : ℝ) / n ≤ (j : ℝ) / n + ε := by
    have : (ι : ℝ) ≤ j + ε * n := by
      have h3 : (ι : ℝ) ≤ i := by exact_mod_cast hιi
      have h4 : ((i' : ℕ) : ℝ) ≤ ε * n := (Nat.cast_le.2 hi'2).trans (Nat.floor_le (by positivity))
      simp only [i] at h3; push_cast at h3; linarith
    rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']; linarith
  rw [abs_le]
  constructor <;> linarith

lemma fconv_lower {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hmatch : ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i)
    {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b r ζ1 δ2 δ κ : ℝ} (hr : 0 < r)
    (hZb : ZbarProp a b r δ2 ζ1 Z)
    (hclose : ∀ t ∈ Icc (a - r - κ) (b + κ), ‖Zfull n X t - Z t‖ ≤ δ / 4)
    (hκ : 0 ≤ κ) (hδ0 : 0 < δ) (hδδ2 : 3 / 2 * δ < δ2) (hnδ : 2 / √(n : ℝ) ≤ δ) {i : ℤ}
    (hi : i ∈ Iset n X a r) (hib : (i : ℝ) / n ≤ b) :
    ∃ s ∈ tauSet Z a r, s ≤ (i : ℝ) / n + ζ1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcrd : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c u ≤ crd c v + δ / 4 :=
    fun c u v h => by linarith [crd_sub_le_norm c u v]
  have hcrd' : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c v ≤ crd c u + δ / 4 :=
    fun c u v h => by rw [norm_sub_rev] at h; linarith [crd_sub_le_norm c v u]
  obtain ⟨m, hm, hmi⟩ := hmatch i hi.2.1
  obtain ⟨m'', hm'', hri⟩ := hi.2.2
  rw [hm] at hm''
  cases hm''
  have hc := cond_of_Iset hn hX hnδ hmi hi.2.1 hri
  have hia : a ≤ (i : ℝ) / n := by rw [le_div_iff₀ hn0]; exact hi.1
  have hMf : ∀ c, Mf c r Z ((i : ℝ) / n) < δ2 := by
    refine (condS_iff_Mf hZ hr.le _ _).1 fun s hs c => ?_
    have htd : (i : ℝ) / n ∈ Icc (a - r - κ) (b + κ) := ⟨by linarith, by linarith⟩
    have hsd : s ∈ Icc (a - r - κ) (b + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e1 := hcrd' c _ _ (hclose _ htd)
    have e2 := hc s ⟨hs.1, hs.2⟩ c
    have e3 := hcrd c _ _ (hclose _ hsd)
    linarith
  obtain ⟨s, hs, hsi, hs0⟩ := hZb _ ⟨hia, hib⟩ hMf
  refine ⟨s, ⟨hs.1, (coneR_iff_Mf hZ hr.le s).2 hs0⟩, ?_⟩
  rw [abs_le] at hsi
  linarith

end PS
end GMS
