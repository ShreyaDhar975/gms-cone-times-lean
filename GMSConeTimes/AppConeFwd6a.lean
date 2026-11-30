import GMSConeTimes.AppConeFwd8

/-!
# Appendix A: pre-burger excursions and maximal pre-burger times

* `FTB X i q`: `i` is a pre-burger time with `φ̄(i) = q` (the first `q ≥ i+1` such that
  `X(i+1, q)` contains an order); `FTB_unique`, `FTB_laminar` (observation 3: nested intervals,
  right endpoints may coincide), `FTB_of_phiB`.
* `exit_coord`: at `q = φ̄(i)` some coordinate of the walk is one below its value at `i`;
  `vZB_bounds`: `(q−1)/n ≤ v̄_{Zⁿ}(i/n) ≤ q/n`.
* `IsMaxFTB` (Definition `def-maximal-forward`), `maxB_exists`, `maxB_tie` (all maximal intervals
  containing `an` share their right endpoint when one of them contains `an` in its interior),
  `MaxSetB`, `tMaxB` (the least maximal pre-burger time `i` with `an ∈ [i, φ̄(i)]`).
FAITHFULNESS: the paper speaks of "the" maximal pre-burger time with `an ∈ [i, φ̄(i)]`; since
right endpoints of nested pre-burger excursions may coincide, several can exist, and we take the
least (all of them share `φ̄` in the relevant case, `maxB_tie`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

/-- `i` is a pre-burger time and `q = φ̄(i)`. -/
def FTB (X : Seq) (i q : ℤ) : Prop :=
  (X (i + 1)).isBurger = true ∧ i + 1 ≤ q ∧ (window X (i + 1) q).orders ≠ [] ∧
    ∀ k, i + 1 ≤ k → k < q → (window X (i + 1) k).orders = []

lemma FTB_unique {X : Seq} {i q q' : ℤ} (h : FTB X i q) (h' : FTB X i q') : q = q' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.2.2.1 (h'.2.2.2 q h.2.1 hlt)
  · exact h'.2.2.1 (h.2.2.2 q' h'.2.1 hlt)

lemma FTB_prev {X : Seq} {i q : ℤ} (h : FTB X i q) : (window X (i + 1) (q - 1)).orders = [] := by
  rcases lt_or_ge (q - 1) (i + 1) with hlt | hge
  · rw [PS.window_empty X hlt]; rfl
  · exact h.2.2.2 _ hge (by omega)

lemma FTB_laminar {X : Seq} {i q i' q' : ℤ} (h : FTB X i q) (h' : FTB X i' q') (hii : i < i')
    (hiq : i' < q) : q' ≤ q := by
  have hord := order_appended (a := i + 1) (j := q) h.2.1 (FTB_prev h) h.2.2.1 (k := i' + 1)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  exact hord (h'.2.2.2 q (by omega) hlt)

lemma FTB_of_phiB {X : Seq} {i : ℤ} (hb : (X (i + 1)).isBurger = true) (hφ : HasPhiB X i) :
    FTB X i (phiB X i) := by
  obtain ⟨h1, h2, h3⟩ := phiB_spec hφ
  exact ⟨hb, h1, h2, h3⟩

/-! ### The exit coordinate -/

lemma extractLast_none_forall {α : Type*} {p : α → Bool} {l : List α}
    (h : extractLast p l = none) : ∀ x ∈ l, p x = false := by
  intro x hx
  exact extractLast_none_imp p l h x hx

lemma exit_coord {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {i q : ℤ} (h : FTB X i q) :
    ∃ b, (dB X b q : ℝ) ≤ dB X b i - 1 := by
  have h0 := FTB_prev h
  set r := window X (i + 1) (q - 1)
  have hs : window X (i + 1) q = Reduced.step r (X q) := by
    have := window_succ_gen X (a := i + 1) (b := q - 1) (by have := h.2.1; omega)
    rwa [show q - 1 + 1 = q by ring] at this
  have hord := h.2.2.1
  rw [hs] at hord
  -- the walk over `(i, q−1]` is `≤ 0` in a coordinate with no burgers in `r`
  have hwalk : ∀ b, cB r b = 0 → (dB X b (q - 1) : ℝ) ≤ dB X b i := by
    intro b hb0
    have := (walk_net hX b (show i ≤ q - 1 by have := h.2.1; omega)).2
    have hO : cO r b = 0 := by simp [cO, r, h0]
    simp only [r] at hb0 hO
    rw [hb0, hO] at this
    simpa using this
  have hstep : ∀ b, (dB X b q : ℝ) = dB X b (q - 1) + val b (Y X q) := by
    intro b
    have := Sheffield.walk_sub_walk (fun k => val b (Y X k)) q
    have e : (dB X b q - dB X b (q - 1) : ℤ) = val b (Y X q) := this
    have : (dB X b q : ℝ) - dB X b (q - 1) = val b (Y X q) := by exact_mod_cast e
    linarith
  rcases hXq : X q with b | b | _
  · rw [hXq] at hord
    simp [Reduced.step, h0] at hord
  · -- an order of type `b` with no `b`-burger in `r`
    rw [hXq] at hord
    simp only [Reduced.step, Reduced.fill] at hord
    rcases hex : extractLast (Demand.ord b).fills r.burgers with _ | ⟨y, s'⟩
    · have hnb := extractLast_none_forall hex
      have hcb : cB r b = 0 := by
        simp only [cB]
        rw [List.count_eq_zero]
        intro hmem
        have := hnb b hmem
        simp [Demand.fills] at this
      refine ⟨b, ?_⟩
      have hY : Y X q = .order b := by rw [Sheffield.Proved.Y_of_ne_flex X q (by rw [hXq]; simp), hXq]
      rw [hstep, hY, val_order, if_pos rfl]
      push_cast
      linarith [hwalk b hcb]
    · rw [hex] at hord; exact absurd h0 hord
  · -- an `F` with no burger in `r`
    rw [hXq] at hord
    simp only [Reduced.step, Reduced.fill] at hord
    rcases hex : extractLast Demand.flex.fills r.burgers with _ | ⟨y, s'⟩
    · have hnb := extractLast_none_forall hex
      have hnil : r.burgers = [] := by
        rcases hr : r.burgers with _ | ⟨x, l⟩
        · rfl
        · have := hnb x (by rw [hr]; exact List.mem_cons_self)
          simp [Demand.fills] at this
      obtain ⟨b', hb'⟩ : ∃ b', Y X q = .order b' := by
        have hnb := Sheffield.Proved.isBurger_Y X q
        rw [hXq] at hnb
        rcases hy : Y X q with c | c | _
        · rw [hy] at hnb; simp [Sym.isBurger] at hnb
        · exact ⟨c, rfl⟩
        · exact absurd hy (hX q)
      have hcb : cB r b' = 0 := by simp [cB, hnil]
      refine ⟨b', ?_⟩
      rw [hstep, hb', val_order, if_pos rfl]
      push_cast
      linarith [hwalk b' hcb]
    · rw [hex] at hord; exact absurd h0 hord

/-- `(q−1)/n ≤ v̄_{Zⁿ}(i/n) ≤ q/n` for `q = φ̄(i)`. -/
lemma vZB_bounds {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {i q : ℤ}
    (h : FTB X i q) :
    ((q - 1 : ℤ) : ℝ) / n ≤ vZB (Zfull n X) ((i : ℝ) / n) ∧
      vZB (Zfull n X) ((i : ℝ) / n) ≤ (q : ℝ) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set W := reflZ (Zfull n X)
  have hcone := pre_burger_cone hn hX h.1
  obtain ⟨b, hb⟩ := exit_coord hX h
  have hiq : i < q := by have := h.2.1; omega
  -- every element of the cone set is `> −q/n`
  have hlow : ∀ t' ∈ coneSet W (-((i : ℝ) / n)), -((q : ℝ) / n) < t' := by
    intro t' ⟨ht', hc⟩
    by_contra hle
    push Not at hle
    have hqi : -((q : ℝ) / n) ≤ -((i : ℝ) / n) := by
      have : (i : ℝ) / n ≤ (q : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hiq.le) hn0.le
      linarith
    have := hc (-((q : ℝ) / n)) ⟨hle, hqi⟩
    simp only [W, reflZ, InCone, neg_neg] at this
    have hcb : crd b (Zfull n X ((i : ℝ) / n)) ≤ crd b (Zfull n X ((q : ℝ) / n)) := by
      cases b
      · exact this.2
      · exact this.1
    rw [Zfull_grid hn hX, Zfull_grid hn hX] at hcb
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    rw [div_le_div_iff_of_pos_right hsq] at hcb
    linarith
  have hbdd : BddBelow (coneSet W (-((i : ℝ) / n))) := ⟨-((q : ℝ) / n), fun t' ht' => (hlow t' ht').le⟩
  constructor
  · -- `−(q−1)/n` is in the cone set (or `q − 1 = i`)
    have hv : vZ W (-((i : ℝ) / n)) ≤ -(((q - 1 : ℤ) : ℝ) / n) := by
      rcases eq_or_lt_of_le (show i ≤ q - 1 by omega) with he | hlt
      · rw [← he]
        obtain ⟨t', ht'⟩ := hcone
        exact (csInf_le hbdd ht').trans ht'.1.le
      · refine csInf_le hbdd ⟨?_, fun s hs => ?_⟩
        · have : (i : ℝ) / n < ((q - 1 : ℤ) : ℝ) / n :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) hn0
          linarith
        · have key : ∀ c, crd c (Zfull n X ((i : ℝ) / n)) ≤ crd c (Zfull n X (-s)) := by
            intro c
            rw [Zfull_grid hn hX, Zfull_apply hn X hX, KR.crd_smul, div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_left (linInterp_crd_ge (k1 := i) (k2 := q - 1)
              (fun k hk1 hk2 => ?_) ?_ ?_) (by positivity)
            · rw [crd_Dint]
              rcases eq_or_lt_of_le hk1 with he | hlt'
              · rw [← he]
              · have hfree : (window X (i + 1) k).orders = [] := h.2.2.2 k (by omega) (by omega)
                have hw := (walk_net hX c hk1).1
                have hO : cO (window X (i + 1) k) c = 0 := by simp [cO, hfree]
                have hF : cF (window X (i + 1) k) = 0 := by simp [cF, hfree]
                rw [hO, hF] at hw
                push_cast at hw
                have : (0 : ℝ) ≤ cB (window X (i + 1) k) c := Nat.cast_nonneg _
                have : (dB X c i : ℝ) ≤ dB X c k := by linarith
                exact_mod_cast this
            · have := hs.2
              have h2 : (i : ℝ) / n ≤ -s := by linarith
              rw [div_le_iff₀ hn0] at h2; linarith
            · have := hs.1
              have h2 : -s ≤ ((q - 1 : ℤ) : ℝ) / n := by linarith
              rw [le_div_iff₀ hn0] at h2; push_cast at h2 ⊢; nlinarith
          simp only [W, reflZ, InCone, neg_neg]
          exact ⟨key .H, key .C⟩
    simp only [vZB]; linarith
  · have hv : -((q : ℝ) / n) ≤ vZ W (-((i : ℝ) / n)) :=
      le_csInf hcone fun t' ht' => (hlow t' ht').le
    simp only [vZB]; linarith

/-! ### Maximal pre-burger times -/

/-- `[i, q] ⊆ nI` with `I = (α, β)`. -/
def InNIB (n : ℕ) (α β : ℝ) (i q : ℤ) : Prop := α * n < i ∧ (q : ℝ) < β * n

/-- `i` is a maximal pre-burger time in `nI` (Definition `def-maximal-forward`), `φ̄(i) = q`. -/
def IsMaxFTB (n : ℕ) (X : Seq) (α β : ℝ) (i q : ℤ) : Prop :=
  FTB X i q ∧ InNIB n α β i q ∧ ¬ ∃ i' q', FTB X i' q' ∧ InNIB n α β i' q' ∧ i' < i ∧ q < q'

lemma maxB_exists {n : ℕ} {X : Seq} {α β : ℝ} {i0 q0 : ℤ} (h0 : FTB X i0 q0)
    (hI : InNIB n α β i0 q0) :
    ∃ i q, IsMaxFTB n X α β i q ∧ i ≤ i0 ∧ q0 ≤ q := by
  classical
  set Pm : ℤ → Prop := fun i => ∃ q, FTB X i q ∧ InNIB n α β i q ∧ i ≤ i0 ∧ q0 ≤ q
  obtain ⟨i, ⟨q, hFT, hIn, hi, hq⟩, hmin⟩ := Int.exists_least_of_bdd (P := Pm)
    ⟨⌊α * n⌋, fun z ⟨_, _, hz, _⟩ => by
      have := hz.1; exact Int.floor_le_iff.2 (by linarith [Int.lt_floor_add_one (α * n)])⟩
    ⟨i0, q0, h0, hI, le_rfl, le_rfl⟩
  refine ⟨i, q, ⟨hFT, hIn, ?_⟩, hi, hq⟩
  rintro ⟨i', q', hFT', hIn', hii, hqq⟩
  have : i ≤ i' := hmin i' ⟨q', hFT', hIn', by omega, by omega⟩
  omega

/-- All maximal intervals containing `an` share `q₀` if one of them contains `an` strictly. -/
lemma maxB_tie {n : ℕ} {X : Seq} {α β a : ℝ} {i0 q0 i q : ℤ} (h0 : IsMaxFTB n X α β i0 q0)
    (ha0 : (i0 : ℝ) < a * n ∧ a * n < q0) (h : IsMaxFTB n X α β i q)
    (ha : (i : ℝ) ≤ a * n ∧ a * n ≤ q) : q = q0 := by
  rcases lt_trichotomy i i0 with hlt | heq | hgt
  · have hi0q : i0 < q := by
      have : (i0 : ℝ) < q := by linarith [ha0.1, ha.2]
      exact_mod_cast this
    have h1 := FTB_laminar h.1 h0.1 hlt hi0q
    by_contra hne
    exact h0.2.2 ⟨i, q, h.1, h.2.1, hlt, lt_of_le_of_ne h1 (Ne.symm hne)⟩
  · subst heq; exact FTB_unique h.1 h0.1
  · have hiq0 : i < q0 := by
      have : (i : ℝ) < q0 := by linarith [ha.1, ha0.2]
      exact_mod_cast this
    have h1 := FTB_laminar h0.1 h.1 hgt hiq0
    by_contra hne
    exact h.2.2 ⟨i0, q0, h0.1, h0.2.1, hgt, lt_of_le_of_ne h1 hne⟩

/-- The maximal pre-burger times `i` in `nI` with `an ∈ [i, φ̄(i)]`. -/
def MaxSetB (n : ℕ) (X : Seq) (α β a : ℝ) : Set ℤ :=
  {i | ∃ q, IsMaxFTB n X α β i q ∧ (i : ℝ) ≤ a * n ∧ a * n ≤ q}

lemma bddBelow_MaxSetB (n : ℕ) (X : Seq) (α β a : ℝ) : BddBelow (MaxSetB n X α β a) :=
  ⟨⌊α * n⌋, fun z ⟨_, hz, _⟩ => by
    have := hz.2.1.1; exact Int.floor_le_iff.2 (by linarith [Int.lt_floor_add_one (α * n)])⟩

open scoped Classical in
/-- `t̄ₙ` of item (6): `n⁻¹` times the least maximal pre-burger time `i` in `nI` with
`an ∈ [i, φ̄(i)]` (or `n⁻¹ ⌊an⌋` if there is none). -/
def tMaxB (n : ℕ) (X : Seq) (α β a : ℝ) : ℝ :=
  if (MaxSetB n X α β a).Nonempty then ((sInf (MaxSetB n X α β a) : ℤ) : ℝ) / n
  else (⌊a * n⌋ : ℝ) / n

lemma tMaxB_mem {n : ℕ} {X : Seq} {α β a : ℝ} (hne : (MaxSetB n X α β a).Nonempty) :
    sInf (MaxSetB n X α β a) ∈ MaxSetB n X α β a :=
  Int.csInf_mem hne (bddBelow_MaxSetB n X α β a)

lemma tMaxB_eq {n : ℕ} {X : Seq} {α β a : ℝ} (hne : (MaxSetB n X α β a).Nonempty) :
    tMaxB n X α β a = ((sInf (MaxSetB n X α β a) : ℤ) : ℝ) / n := by
  classical
  unfold tMaxB; rw [if_pos hne]

/-- If some maximal interval contains `an` strictly, the chosen time `ι = min MaxSetB` has
`φ̄(ι) = q₀` and `ι ≤ i₀`. -/
lemma tMaxB_spec {n : ℕ} {X : Seq} {α β a : ℝ} {i0 q0 : ℤ} (h0 : IsMaxFTB n X α β i0 q0)
    (ha0 : (i0 : ℝ) < a * n ∧ a * n < q0) :
    ∃ ι, sInf (MaxSetB n X α β a) = ι ∧ IsMaxFTB n X α β ι q0 ∧ ι ≤ i0 ∧
      (ι : ℝ) ≤ a * n ∧ a * n ≤ q0 := by
  have hmem0 : i0 ∈ MaxSetB n X α β a := ⟨q0, h0, ha0.1.le, ha0.2.le⟩
  have hne : (MaxSetB n X α β a).Nonempty := ⟨i0, hmem0⟩
  obtain ⟨q, hq, h1, h2⟩ := tMaxB_mem hne
  have hqq := maxB_tie h0 ha0 hq ⟨h1, h2⟩
  subst hqq
  exact ⟨_, rfl, hq, csInf_le (bddBelow_MaxSetB n X α β a) hmem0, h1, h2⟩

end AO
end GMS
