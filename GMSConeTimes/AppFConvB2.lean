import GMSConeTimes.AppFConvB1

/-!
# Appendix A: the deterministic core of the forward `prop-F-conv`

`fconv_coreB`: the forward analogue of `fconv_core`. The continuum path enters reflected
(`Z'` plays the role of `reflZ Z`, so that the forward cone times `t ≤ a` of `Z` are the cone
times `−t ≥ −a` of `Z'` and the existing `Mf`/`ZbarProp` machinery applies). On the good event
(closeness of `Zⁿ(−·)` to `Z'`, a modulus of continuity, observation 3 for `Z'`, few `F`s in all
windows of the relevant range, and the late-burger event before the stopping index), the
greatest element `ῑₙ` of `IsetB` exists and `|ῑₙ/n − τ̄| ≤ 2ε`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

lemma window_prepend_burger {X : Seq} {c j : ℤ} (hcj : c ≤ j)
    (hb : (X c).isBurger = true) (h0 : (window X (c + 1) j).orders = []) :
    (window X c j).orders = [] := by
  have hseg : Sheffield.segment X c j = Sheffield.segment X c c ++ Sheffield.segment X (c + 1) j :=
    Sheffield.Proved.segment_append X c c j (by omega) hcj
  have e1 : Sheffield.segment X c c = [X c] := by simp [Sheffield.segment]
  unfold window at h0 ⊢
  rw [hseg, e1, orders_append_noOrd _ _ h0]
  rcases h : X c with b | b | _
  · exact reduce_burger_orders b
  · exact absurd hb (by simp [h, Sym.isBurger])
  · exact absurd hb (by simp [h, Sym.isBurger])

lemma cB_prepend_ge (X : Seq) {c j : ℤ} (hcj : c ≤ j) (b : Burger) :
    cB (window X (c + 1) j) b ≤ cB (window X c j) b := by
  have hseg : Sheffield.segment X c j = Sheffield.segment X c c ++ Sheffield.segment X (c + 1) j :=
    Sheffield.Proved.segment_append X c c j (by omega) hcj
  unfold window
  rw [hseg]
  exact burgers_suffix_count _ _ b

set_option maxHeartbeats 2000000 in
theorem fconv_coreB {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    {Z' : ℝ → ℝ × ℝ} (hZ : Continuous Z') {a b' r ε ζ1 δ1 δ2 δ ζ2 τ' φ : ℝ} (hr : 0 < r)
    (hτ : τ' ∈ tauSet Z' (-a) r) (hτmin : ∀ t ∈ tauSet Z' (-a) r, τ' ≤ t) (hτb : τ' ≤ b' - 1)
    (hZb : ZbarProp (-a) b' r δ2 ζ1 Z')
    (hmod : ∀ t ∈ Icc (-a - r - 1) (b' + 1), ∀ s ∈ Icc (-a - r - 1) (b' + 1), |t - s| ≤ ζ2 →
      ‖Z' t - Z' s‖ ≤ δ / 4)
    (hclose : ∀ t ∈ Icc (-a - r - 1) (b' + 1), ‖Zfull n X (-t) - Z' t‖ ≤ δ / 4)
    (hδ0 : 0 < δ) (hδδ1 : 2 * δ ≤ δ1) (hδδ2 : 2 * δ < δ2) (hζ1 : ζ1 < ε)
    (hnζ2 : 1 / (n : ℝ) ≤ ζ2) (hnδ : 2 ≤ δ * √(n : ℝ)) (hnε : 1 / (n : ℝ) ≤ ε)
    (hφ0 : 0 ≤ φ) (hφ : (φ + 3) / √(n : ℝ) ≤ δ / 4)
    (hfew : ∀ j k : ℤ, -((b' + 1) * n) ≤ (j : ℝ) → (k : ℝ) ≤ (a + r + 1) * n →
      (cF (window X (j + 1) k) : ℝ) ≤ φ)
    (hLB : ∀ j, SjB n X δ r a j → tr (j + 1) X ∈ LBe (⌈ζ1 * n⌉₊ + 1) ⌊ε * n⌋₊ (δ1 * √(n : ℝ))) :
    tauCloseB n X a r (-τ') (2 * ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hn1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
  have hτa : -a ≤ τ' := hτ.1
  have hcoτ : coneR Z' r τ' := hτ.2
  have hcrd : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c u ≤ crd c v + δ / 4 :=
    fun c u v h => by linarith [crd_sub_le_norm c u v]
  have hcrd' : ∀ (c : Burger) (u v : ℝ × ℝ), ‖u - v‖ ≤ δ / 4 → crd c v ≤ crd c u + δ / 4 :=
    fun c u v h => by rw [norm_sub_rev] at h; linarith [crd_sub_le_norm c v u]
  have hgrid : ∀ (c : Burger) (k : ℤ), crd c (Zfull n X ((k : ℝ) / n)) = (dB X c k : ℝ) / √(n : ℝ) :=
    fun c k => Zfull_grid hn hX c k
  have hφn : φ / √(n : ℝ) ≤ δ / 4 := by
    have : φ / √(n : ℝ) ≤ (φ + 3) / √(n : ℝ) := div_le_div_of_nonneg_right (by linarith) hsq.le
    linarith
  set τ := -τ'
  -- Step 1: `condW` at `j₀ = ⌊τ n⌋`
  set j0 : ℤ := ⌊τ * n⌋
  have hj0_1 : (j0 : ℝ) / n ≤ τ := by rw [div_le_iff₀ hn0]; exact Int.floor_le _
  have hj0_2 : τ - 1 / n ≤ (j0 : ℝ) / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
    linarith [Int.lt_floor_add_one (τ * n)]
  have hj0a : j0 ≤ ⌊a * n⌋ := Int.floor_le_floor (by nlinarith)
  have hcond0 : condW n X δ r j0 := by
    intro k hk hkr c
    have hkn : (k : ℝ) / n ≤ (j0 : ℝ) / n + r := by
      rw [div_add' _ _ _ hn0.ne', div_le_div_iff_of_pos_right hn0]
      push_cast at hkr; linarith
    have hk0n : (j0 : ℝ) / n ≤ (k : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk.le) hn0.le
    set t0 := (j0 : ℝ) / n
    set s := (k : ℝ) / n
    set s' := max s τ
    have hs'1 : τ ≤ s' := le_max_right _ _
    have hs'2 : s' ≤ τ + r := max_le (by linarith) (by linarith)
    have hss' : |s - s'| ≤ ζ2 := by
      rw [abs_le]; constructor
      · have : s' ≤ max s (t0 + 1 / n) := max_le_max le_rfl (by linarith)
        rcases le_total s (t0 + 1 / n) with h | h
        · rw [max_eq_right h] at this; linarith
        · rw [max_eq_left h] at this; linarith
      · linarith [le_max_left s τ]
    have hdom : ∀ x, -a - r - 1 ≤ x → x ≤ b' + 1 → x ∈ Icc (-a - r - 1) (b' + 1) :=
      fun x h1 h2 => ⟨h1, h2⟩
    have ht0d := hdom (-t0) (by linarith) (by linarith)
    have hτd := hdom τ' (by linarith) (by linarith)
    have hsd := hdom (-s) (by linarith) (by linarith)
    have hs'd := hdom (-s') (by linarith) (by linarith)
    have e1 := hcrd c _ _ (by have := hclose (-t0) ht0d; rwa [neg_neg] at this)
    have e2 := hcrd c _ _ (hmod (-t0) ht0d τ' hτd (by
      rw [show -t0 - τ' = τ - t0 by simp only [τ]; ring, abs_of_nonneg (by linarith)]; linarith))
    have e3 : crd c (Z' τ') ≤ crd c (Z' (-s')) := by
      have := hcoτ (-s') ⟨by simp only [τ] at hs'2 ⊢; linarith, by simp only [τ] at hs'1; linarith⟩
      cases c
      · exact this.2
      · exact this.1
    have e4 := hcrd c _ _ (hmod (-s') hs'd (-s) hsd (by
      rw [show -s' - -s = s - s' by ring]; exact hss'))
    have e5 := hcrd' c _ _ (by have := hclose (-s) hsd; rwa [neg_neg] at this)
    have hw : (dB X c k : ℝ) - dB X c j0 ≥ -(δ * √(n : ℝ)) := by
      have h1 : crd c (Zfull n X t0) ≤ crd c (Zfull n X s) + δ := by linarith
      rw [hgrid, hgrid, div_le_iff₀ hsq, add_mul, div_mul_cancel₀ _ hsq.ne'] at h1
      linarith
    have hnet := (walk_net hX c hk.le).2
    linarith
  -- Step 2: the greatest such `j`
  obtain ⟨j, ⟨hjc, hja⟩, hjmax⟩ := Int.exists_greatest_of_bdd (P := fun j => condW n X δ r j ∧
    j ≤ ⌊a * n⌋) ⟨⌊a * n⌋, fun z hz => hz.2⟩ ⟨j0, hcond0, hj0a⟩
  have hSj : SjB n X δ r a j := ⟨hjc, hja, fun j' h1 h2 hc => by
    have := hjmax j' ⟨hc, h2⟩; omega⟩
  have hj0j : j0 ≤ j := hjmax j0 ⟨hcond0, hj0a⟩
  have hjn_low : τ - 1 / n ≤ (j : ℝ) / n :=
    hj0_2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hj0j) hn0.le)
  have hjn_a : (j : ℝ) / n ≤ a := by
    rw [div_le_iff₀ hn0]
    exact (show (j : ℝ) ≤ ⌊a * n⌋ by exact_mod_cast hja).trans (Int.floor_le _)
  -- few `F`s on the windows after `j`
  have hfewj : ∀ k : ℤ, j < k → ((k - j : ℤ) : ℝ) ≤ r * n → (cF (window X (j + 1) k) : ℝ) ≤ φ := by
    intro k hk hkr
    refine hfew j k ?_ ?_
    · have : -((b' + 1) * n) ≤ (j : ℝ) := by
        have h1 : τ' ≤ b' - 1 := hτb
        have h2 := hjn_low
        rw [le_div_iff₀ hn0] at h2
        simp only [τ] at h2
        nlinarith
      exact this
    · have h1 : (j : ℝ) ≤ a * n := by rw [div_le_iff₀ hn0] at hjn_a; exact hjn_a
      push_cast at hkr
      nlinarith
  -- the walk after `j`
  have hwalk : ∀ k : ℤ, j ≤ k → ((k - j : ℤ) : ℝ) ≤ r * n → ∀ c,
      -(δ * √(n : ℝ)) - φ ≤ (dB X c k : ℝ) - dB X c j := by
    intro k hk hkr c
    rcases eq_or_lt_of_le hk with h | h
    · rw [← h]; simp only [sub_self]; linarith
    · have h1 := (walk_net hX c h.le).1
      have h2 := hjc k h hkr c
      have h3 := hfewj k h hkr
      linarith
  -- Step 3: `j/n ≤ τ + ζ₁`
  have hjn_up : (j : ℝ) / n ≤ τ + ζ1 := by
    have hMf : ∀ c, Mf c r Z' (-((j : ℝ) / n)) < δ2 := by
      refine (condS_iff_Mf hZ hr.le _ _).1 fun s hs c => ?_
      set s0 := -s
      have hs0 : (j : ℝ) / n ≤ s0 ∧ s0 ≤ (j : ℝ) / n + r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      -- a grid point `k/n` within `1/n` of `s0`
      set k : ℤ := min ⌊s0 * n⌋ (j + (⌊r * n⌋₊ : ℤ))
      have hkj : j ≤ k := le_min (Int.le_floor.2 (by
        have := hs0.1; rw [div_le_iff₀ hn0] at this; exact_mod_cast this)) (by omega)
      have hkr : ((k - j : ℤ) : ℝ) ≤ r * n := by
        have h1 : k - j ≤ (⌊r * n⌋₊ : ℤ) := by simp only [k]; omega
        have h2 : ((⌊r * n⌋₊ : ℤ) : ℝ) ≤ r * n := by
          push_cast; exact Nat.floor_le (by positivity)
        have : ((k - j : ℤ) : ℝ) ≤ ((⌊r * n⌋₊ : ℤ) : ℝ) := by exact_mod_cast h1
        linarith
      have hks : |s0 - (k : ℝ) / n| ≤ 1 / n := by
        rw [abs_le]; constructor
        · have : (k : ℝ) ≤ ⌊s0 * n⌋ := by exact_mod_cast min_le_left _ _
          have : (k : ℝ) / n ≤ s0 := by
            rw [div_le_iff₀ hn0]; linarith [Int.floor_le (s0 * n)]
          linarith [div_pos one_pos hn0]
        · rcases le_total ⌊s0 * n⌋ (j + (⌊r * n⌋₊ : ℤ)) with h | h
          · have hk' : k = ⌊s0 * n⌋ := min_eq_left h
            rw [hk']
            have := Int.lt_floor_add_one (s0 * n)
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]; linarith
          · have hk' : k = j + (⌊r * n⌋₊ : ℤ) := min_eq_right h
            rw [hk']
            have h1 : r * n < (⌊r * n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 := hs0.2
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
            push_cast
            rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0] at h2
            nlinarith
      have hlip := crd_lip hn hX c s0 ((k : ℝ) / n)
      have hlip' : √(n : ℝ) * |s0 - (k : ℝ) / n| ≤ 1 / √(n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hks hsq.le
        have e : √(n : ℝ) * (1 / n) = 1 / √(n : ℝ) := by
          rw [mul_one_div, div_eq_div_iff hn0.ne' hsq.ne', one_mul]
          exact Real.mul_self_sqrt hn0.le
        linarith
      have hwk := hwalk k hkj hkr c
      have hzk : crd c (Zfull n X ((j : ℝ) / n)) ≤ crd c (Zfull n X ((k : ℝ) / n)) + δ +
          φ / √(n : ℝ) := by
        rw [hgrid, hgrid]
        have h1 : (dB X c j : ℝ) ≤ dB X c k + δ * √(n : ℝ) + φ := by linarith
        have e : ((dB X c k : ℝ) + δ * √(n : ℝ) + φ) / √(n : ℝ) =
            (dB X c k : ℝ) / √(n : ℝ) + δ + φ / √(n : ℝ) := by field_simp
        calc (dB X c j : ℝ) / √(n : ℝ) ≤ ((dB X c k : ℝ) + δ * √(n : ℝ) + φ) / √(n : ℝ) :=
              div_le_div_of_nonneg_right h1 hsq.le
          _ = _ := e
      rw [abs_le] at hlip
      have hdom : ∀ x, -a - r - 1 ≤ x → x ≤ b' + 1 → x ∈ Icc (-a - r - 1) (b' + 1) :=
        fun x h1 h2 => ⟨h1, h2⟩
      have hjd := hdom (-((j : ℝ) / n)) (by linarith) (by linarith [hjn_low])
      have hsd := hdom s (by linarith [hs.1]) (by linarith [hs.2, hjn_low])
      have e1 := hcrd' c _ _ (by have := hclose _ hjd; rwa [neg_neg] at this)
      have e3 := hcrd c _ _ (by have := hclose _ hsd; exact this)
      have h1n : 1 / √(n : ℝ) ≤ δ / 4 := by
        have : 1 / √(n : ℝ) ≤ (φ + 3) / √(n : ℝ) := div_le_div_of_nonneg_right (by linarith) hsq.le
        linarith
      show crd c (Z' (-((j : ℝ) / n))) < crd c (Z' s) + δ2
      have : Zfull n X (-s) = Zfull n X s0 := rfl
      linarith
    have hjb : -((j : ℝ) / n) ∈ Icc (-a) b' := ⟨by linarith, by linarith [hjn_low]⟩
    obtain ⟨s, hs, hsj, hs0⟩ := hZb _ hjb hMf
    have hsτ : s ∈ tauSet Z' (-a) r := ⟨hs.1, (coneR_iff_Mf hZ hr.le s).2 hs0⟩
    have := hτmin s hsτ
    rw [abs_le] at hsj
    simp only [τ]
    linarith
  -- Step 4: the late burger before `j` gives an element of `IsetB`
  obtain ⟨i, hi1, hi2, hi0, hi3, hi4, hi6⟩ := hLB j hSj
  set i' := j - (i : ℤ) with hi'def
  have hw1 : window (tr (j + 1) X) (-((i : ℤ) - 1)) (-1) = window X (i' + 2) j := by
    rw [window_tr]; congr 1 <;> omega
  have hXi : (X (i' + 1)).isBurger = true := by
    have : tr (j + 1) X (-(i : ℤ)) = X (i' + 1) := by simp only [tr]; congr 1; omega
    rw [← this]; exact hi4
  have hi'j : i' < j := by simp only [i']; omega
  have h0 : (window X (i' + 1) j).orders = [] := by
    refine window_prepend_burger (by omega) hXi ?_
    rw [show i' + 1 + 1 = i' + 2 by ring, ← hw1]; exact hi3
  have hB : ∀ c, δ1 * √(n : ℝ) ≤ cB (window X (i' + 1) j) c := fun c => by
    have h1 := hi6 c
    rw [hw1] at h1
    have h2 := cB_prepend_ge X (c := i' + 1) (j := j) (by omega) c
    rw [show i' + 1 + 1 = i' + 2 by ring] at h2
    have : (cB (window X (i' + 2) j) c : ℝ) ≤ cB (window X (i' + 1) j) c := by exact_mod_cast h2
    linarith
  have hfar : ∀ k : ℤ, j < k → k ≤ j + (⌊r * n⌋₊ : ℤ) → ∀ c,
      (cO (window X (j + 1) k) c : ℝ) + cF (window X (j + 1) k) ≤ δ1 * √(n : ℝ) := by
    intro k hk hk2 c
    have hkr : ((k - j : ℤ) : ℝ) ≤ r * n := by
      have h1 : k - j ≤ (⌊r * n⌋₊ : ℤ) := by omega
      have h2 : ((⌊r * n⌋₊ : ℤ) : ℝ) ≤ r * n := by push_cast; exact Nat.floor_le (by positivity)
      have : ((k - j : ℤ) : ℝ) ≤ ((⌊r * n⌋₊ : ℤ) : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨L, hL⟩ : ∃ L : ℕ, k = j + L := ⟨(k - j).toNat, by omega⟩
    have hO := cO_le_of_walk_shift hX c j L (δ * √(n : ℝ) + φ) (by positivity) (fun l hl1 hl2 => by
      have hlr : ((l - j : ℤ) : ℝ) ≤ r * n := by
        have : ((l - j : ℤ) : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast (by omega : l - j ≤ k - j)
        linarith
      have := hwalk l hl1 hlr c
      linarith)
    rw [← hL] at hO
    have hF := hfewj k hk hkr
    have : φ ≤ δ * √(n : ℝ) / 2 := by
      have h1 : φ / √(n : ℝ) ≤ δ / 4 := hφn
      rw [div_le_iff₀ hsq] at h1; linarith
    have : δ * √(n : ℝ) ≤ δ1 * √(n : ℝ) / 2 := by nlinarith
    linarith
  have hexc := excursion_ext (K := ⌊r * n⌋₊) hi'j h0 hB hfar
  have hiI : i' ∈ IsetB n X a r := by
    refine ⟨?_, hXi, fun k hk1 hk2 => hexc k hk1 ?_⟩
    · have : (i' : ℝ) ≤ j := by exact_mod_cast hi'j.le
      have : (j : ℝ) ≤ a * n := by rw [div_le_iff₀ hn0] at hjn_a; exact hjn_a
      linarith
    · have h1 : (k : ℝ) < i' + r * n - 1 := by push_cast at hk2; linarith
      have h2 : (i' : ℝ) ≤ j - 1 := by exact_mod_cast (by omega : i' ≤ j - 1)
      have h3 : r * n < (⌊r * n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (k : ℝ) < j + (⌊r * n⌋₊ : ℝ) := by linarith
      have : k < j + (⌊r * n⌋₊ : ℤ) := by exact_mod_cast this
      omega
  -- Step 5: the greatest element of `IsetB`
  obtain ⟨ι, hιI, hιmax⟩ := Int.exists_greatest_of_bdd (P := fun z => z ∈ IsetB n X a r)
    ⟨⌊a * n⌋, fun z hz => Int.le_floor.2 hz.1⟩ ⟨i', hiI⟩
  have hιi : i' ≤ ι := hιmax i' hiI
  have hιj : ι ≤ j := by
    by_contra hlt
    push Not at hlt
    have hc := condW_of_IsetB hX hnδ hιI
    exact hSj.2.2 ι hlt (Int.le_floor.2 hιI.1) hc
  refine ⟨ι, ⟨hιI, fun z hz => hιmax z hz⟩, ?_⟩
  have h1 : (ι : ℝ) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hιj) hn0.le
  have h2 : (j : ℝ) / n - ε ≤ (ι : ℝ) / n := by
    have : (j : ℝ) - ε * n ≤ ι := by
      have h3 : ((j - (i : ℤ) : ℤ) : ℝ) ≤ ι := by rw [← hi'def]; exact_mod_cast hιi
      have h4 : ((i : ℕ) : ℝ) ≤ ε * n := (Nat.cast_le.2 hi2).trans (Nat.floor_le (by
        have := lt_of_lt_of_le (div_pos one_pos hn0) hnε; positivity))
      push_cast at h3; linarith
    rw [sub_le_iff_le_add, div_add' _ _ _ hn0.ne', div_le_div_iff_of_pos_right hn0]; linarith
  rw [abs_le]
  constructor <;> linarith

end AO
end GMS
