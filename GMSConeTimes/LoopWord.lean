import GMSConeTimes.LoopCont

/-!
# §2: discrete facts about bubbles

For an `F`-time `i` matched to the `b`-burger at `m = φ(i)`, let `c = b.swap`:
* `mem_window`, `mem_windowY`: a symbol is in the reduced window iff it sits at an index of the
  window that is not matched inside the window (P3 of the Sheffield formalization);
* `walk_flat`: if every `c`-symbol of `Y` in `[a, b]` is matched inside `[a, b]`, the
  `c`-walk returns at `b` to its value at `a − 1` and stays at or above its value at `b`;
* `len_eq`: `|X(φ(i), i)| = d_c(φ(i)) − d_c(i − 1)` (the boundary length of
  Lemma `prop-cone-loops-discrete`, read on the walk);
* `phiStar_walk`: with `p = φ_*(i)`, the walk satisfies `d_c(p − 1) = d_c(i − 1)` and
  `d_c ≥ d_c(i − 1)` on `[p − 1, i − 1]`, and `p < φ(i)`;
* `crd_ge_of_walk`: a walk lower bound on grid points passes to `Zⁿ` on the real interval.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace LP

open PS XA FS KR Sheffield.Proved.IS

/-- Every index is matched (P2, `Sheffield.allmatched`). -/
def AllM (X : Seq) : Prop := ∀ k, ∃ l, Matched X k l

lemma ae_allM (p : unitInterval) : ∀ᵐ X ∂(mu p), AllM X := by
  filter_upwards [Sheffield.allmatched p] with X hX k
  obtain ⟨n, hn, -⟩ := hX k
  exact ⟨n, Sheffield.Proved.Var.phi_some hn⟩

variable {X : Seq}

lemma burger_of_isMatch {m n : ℤ} (h : IsMatch X m n) : ∃ b, X m = .burger b :=
  let ⟨_, b, hb, _⟩ := h; ⟨b, hb⟩

lemma not_burger_of_isMatch {m n : ℤ} (h : IsMatch X m n) (b : Burger) : X n ≠ .burger b := by
  obtain ⟨o, ho⟩ := Sheffield.Proved.AM.isMatch_target X h
  rw [ho]; cases o <;> simp [Demand.toSym]

/-- An order (a non-burger) is matched to an earlier burger. -/
lemma order_matched (hA : AllM X) {k : ℤ} (hk : ∀ b, X k ≠ .burger b) : ∃ m, IsMatch X m k := by
  obtain ⟨l, hl | hl⟩ := hA k
  · obtain ⟨b, hb⟩ := burger_of_isMatch hl; exact absurd hb (hk b)
  · exact ⟨l, hl⟩

/-- For a burger, `Matched` means matched to a later order. -/
lemma matched_burger {k l : ℤ} {b : Burger} (hk : X k = .burger b) (h : Matched X k l) :
    IsMatch X k l := by
  rcases h with h | h
  · exact h
  · exact absurd hk (not_burger_of_isMatch h b)

/-- For an order, `Matched` means matched to an earlier burger. -/
lemma matched_order {k l : ℤ} (hk : ∀ b, X k ≠ .burger b) (h : Matched X k l) :
    IsMatch X l k := by
  rcases h with h | h
  · obtain ⟨b, hb⟩ := burger_of_isMatch h; exact absurd hb (hk b)
  · exact h

lemma mem_segIdx {a b k : ℤ} : k ∈ segIdx a b ↔ a ≤ k ∧ k ≤ b := by
  simp [segIdx, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(k - a).toNat, by omega, by omega⟩

open scoped Classical in
/-- **P3**: membership in a reduced window. -/
lemma mem_window {a b : ℤ} {s : Sym} :
    s ∈ (window X a b).toWord ↔
      ∃ k, a ≤ k ∧ k ≤ b ∧ X k = s ∧ ¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l := by
  rw [Sheffield.window_toWord_eq_unmatched]
  simp only [List.mem_append, List.mem_map, List.mem_filter, mem_segIdx, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro (⟨k, ⟨hk, -, hu⟩, rfl⟩ | ⟨k, ⟨hk, -, hu⟩, rfl⟩)
    · exact ⟨k, hk.1, hk.2, rfl, hu⟩
    · exact ⟨k, hk.1, hk.2, rfl, hu⟩
  · rintro ⟨k, h1, h2, rfl, hu⟩
    cases hb : (X k).isBurger
    · exact Or.inl ⟨k, ⟨⟨h1, h2⟩, hb, hu⟩, rfl⟩
    · exact Or.inr ⟨k, ⟨⟨h1, h2⟩, hb, hu⟩, rfl⟩

open scoped Classical in
/-- **D1(e)**: membership in the reduced window of `Y`. -/
lemma mem_windowY {a b : ℤ} {s : Sym} :
    s ∈ (reduce (segment (Y X) a b)).toWord ↔
      ∃ k, a ≤ k ∧ k ≤ b ∧ Y X k = s ∧ ¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l := by
  rw [Sheffield.reduce_segment_Y]
  simp only [List.mem_append, List.mem_map, List.mem_filter, mem_segIdx, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro (⟨k, ⟨hk, -, hu⟩, rfl⟩ | ⟨k, ⟨hk, -, hu⟩, rfl⟩)
    · exact ⟨k, hk.1, hk.2, rfl, hu⟩
    · exact ⟨k, hk.1, hk.2, rfl, hu⟩
  · rintro ⟨k, h1, h2, rfl, hu⟩
    cases hb : (X k).isBurger
    · exact Or.inl ⟨k, ⟨⟨h1, h2⟩, hb, hu⟩, rfl⟩
    · exact Or.inr ⟨k, ⟨⟨h1, h2⟩, hb, hu⟩, rfl⟩

lemma cB_eq_zero {r : Reduced} {c : Burger} (h : Sym.burger c ∉ r.toWord) : cB r c = 0 := by
  rw [← toWord_count_burger]; exact List.count_eq_zero.2 h

lemma cO_eq_zero {r : Reduced} {c : Burger} (h : Sym.order c ∉ r.toWord) : cO r c = 0 := by
  rw [← toWord_count_order]; exact List.count_eq_zero.2 h

/-- The `c`-walk over `[r + 1, b]` is the `c`-count of the reduced `Y`-window. -/
lemma walk_window (hX : ∀ k, Y X k ≠ .flex) (c : Burger) {r b : ℤ} (hrb : r ≤ b) :
    dB X c b - dB X c r = (cB (reduce (segment (Y X) (r + 1) b)) c : ℤ) -
      cO (reduce (segment (Y X) (r + 1) b)) c := by
  have h := cB_sub_cO c _ (flex_not_mem_seg X hX (r + 1) b)
  have hs := sum_seg X c (r + 1) (b - r).toNat
  rw [show r + 1 + ((b - r).toNat : ℤ) - 1 = b by omega, show r + 1 - 1 = r by ring] at hs
  rw [h, hs]

/-- If every `c`-symbol of `Y` in `[a, b]` is matched inside `[a, b]`, the `c`-walk is flat on
`[a − 1, b]` in the sense below. -/
lemma walk_flat (hX : ∀ k, Y X k ≠ .flex) (c : Burger) {a b : ℤ} (hab : a ≤ b + 1)
    (hc : ∀ k, a ≤ k → k ≤ b → (Y X k = .burger c ∨ Y X k = .order c) →
      ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l) :
    dB X c b = dB X c (a - 1) ∧ ∀ r, a - 1 ≤ r → r ≤ b → dB X c b ≤ dB X c r := by
  have hB : ∀ r, a - 1 ≤ r → r ≤ b → cB (reduce (segment (Y X) (r + 1) b)) c = 0 := by
    intro r hr1 hr2
    refine cB_eq_zero fun hmem => ?_
    obtain ⟨k, hk1, hk2, hk, hu⟩ := mem_windowY.1 hmem
    obtain ⟨l, hl1, hl2, hm⟩ := hc k (by omega) hk2 (Or.inl hk)
    have hXk : X k = .burger c := (Y_burger_iff X k c).1 hk
    have := (matched_burger hXk hm).1
    exact hu ⟨l, by omega, hl2, hm⟩
  have hO : cO (reduce (segment (Y X) a b)) c = 0 := by
    refine cO_eq_zero fun hmem => ?_
    obtain ⟨k, hk1, hk2, hk, hu⟩ := mem_windowY.1 hmem
    exact hu (hc k hk1 hk2 (Or.inr hk))
  refine ⟨?_, fun r hr1 hr2 => ?_⟩
  · have h := walk_window hX c (show a - 1 ≤ b by omega)
    have hB' := hB (a - 1) le_rfl (by omega)
    rw [show a - 1 + 1 = a by ring] at h hB'
    rw [hO, hB'] at h
    simp at h; omega
  · have h := walk_window hX c hr2
    rw [hB r hr1 hr2] at h
    have : (0 : ℤ) ≤ cO (reduce (segment (Y X) (r + 1) b)) c := Int.natCast_nonneg _
    omega

/-! ### The boundary length -/

lemma swap_ne (b : Burger) : b.swap ≠ b := by cases b <;> simp [Burger.swap]

lemma orders_window_succ_flex {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex) {b : Burger}
    (hb : X m = .burger b) : (window X m i).orders = (window X m (i - 1)).orders := by
  have hw := (window_match_struct h hF hb).1
  have hmi := h.1
  rw [show i = i - 1 + 1 by ring, window_succ_gen X (by omega), show i - 1 + 1 = i by ring, hF]
  simp only [Reduced.step, Reduced.fill]
  rw [hw]
  simp [extractLast, Demand.fills]

/-- `|X(φ(i), i)| = d_c(φ(i)) − d_c(i − 1)`, `c` the type opposite to the burger at `φ(i)`. -/
theorem len_eq (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ} (h : IsMatch X m i) (hF : X i = .flex)
    {b : Burger} (hb : X m = .burger b) :
    ((window X m i).orders.length : ℤ) = dB X b.swap m - dB X b.swap (i - 1) := by
  obtain ⟨hw1, hw2, hw3⟩ := window_match_struct h hF hb
  have hmi := h.1
  rw [orders_window_succ_flex h hF hb]
  set c := b.swap
  set O := (window X m (i - 1)).orders
  -- every order of `O` is `ord c`
  have hall : ∀ d ∈ O, d = .ord c := by
    intro d hd
    exact Sheffield.Proved.AM.toSym_inj (by rw [Sheffield.Proved.ord_ok d b (hw3 d hd)]; rfl)
  have hlen : O.length = cO (window X m (i - 1)) c := by
    simp only [cO]
    exact (List.count_eq_length.2 fun d hd => by rw [hall d hd]).symm
  -- `X`-window and `Y`-window have the same `c`-counts
  have hO1 := cO_window_le_Y X m (i - 1) c
  have hO2 := cO_Y_le_window X m (i - 1) c
  have hF0 : cF (window X m (i - 1)) = 0 := hw2
  have hB : cB (window X m (i - 1)) c = 0 := by
    have : ([b] : List Burger).count b.swap = 0 := by cases b <;> rfl
    simpa [cB, hw1] using this
  have hBY := cB_window_Y X m (i - 1) c
  have hwin := walk_window hX c (show m - 1 ≤ i - 1 by omega)
  rw [show m - 1 + 1 = m by ring, ← hBY, hB] at hwin
  -- the step at `m`
  have hstep := Sheffield.walk_sub_walk (fun k => val c (Y X k)) m
  have hYm : Y X m = .burger b := by simp only [Y, hb]
  have hval : val c (Y X m) = 0 := by rw [hYm, val_burger]; simp [c, Ne.symm (swap_ne b)]
  simp only [hval] at hstep
  have e : dB X c m = dB X c (m - 1) := by have := hstep; simp only [dB]; omega
  rw [hlen]
  have : cO (reduce (segment (Y X) m (i - 1))) c = cO (window X m (i - 1)) c := by omega
  rw [this] at hwin
  push_cast at hwin ⊢
  omega

/-! ### `φ_*` -/

lemma outerOrders_bdd (X : Seq) (i : ℤ) : BddAbove (outerOrders X i) := ⟨i, fun _ h => h.2.1.le⟩

lemma sSup_outer_mem {i : ℤ} (h : (outerOrders X i).Nonempty) :
    sSup (outerOrders X i) ∈ outerOrders X i := Int.csSup_mem h (outerOrders_bdd X i)

/-- **The walk at `φ_*(i)`.** -/
theorem phiStar_walk (hX : ∀ k, Y X k ≠ .flex) (hA : AllM X) {i : ℤ} (hi : IsFT X i)
    {b : Burger} (hb : X (mOf X i) = .burger b) (hne : (outerOrders X i).Nonempty) :
    phiStar X i < mOf X i ∧
      dB X b.swap (phiStar X i - 1) = dB X b.swap (i - 1) ∧
      ∀ r, phiStar X i - 1 ≤ r → r ≤ i - 1 → dB X b.swap (i - 1) ≤ dB X b.swap r := by
  set m := mOf X i
  set c := b.swap
  have hmi : IsMatch X m i := hi.match
  have hF := hi.1
  obtain ⟨hw1, hw2, hw3⟩ := window_match_struct hmi hF hb
  set k := sSup (outerOrders X i)
  have hk := sSup_outer_mem hne
  obtain ⟨hk1, hk2, ⟨p0, hp0⟩, hkp⟩ := hk
  have hp : phiStar X i = mOf X k := by simp only [phiStar, dif_pos hne]; rfl
  set p := mOf X k
  have hpk : IsMatch X p k := by rw [show p = p0 from mOf_eq hp0]; exact hp0
  have hpm : p < m := hkp
  rw [hp]
  -- `X k` is a `c`-order: it is unmatched in `X(m, i − 1)`
  have hXk : X k = .order c := by
    have hmem : X k ∈ (window X m (i - 1)).toWord := by
      refine mem_window.2 ⟨k, hk1.le, by omega, rfl, ?_⟩
      rintro ⟨l, hl1, hl2, hl⟩
      have := matched_order (not_burger_of_isMatch hpk) hl
      have := Sheffield.Proved.AM.isMatch_inj X this hpk
      omega
    simp only [Reduced.toWord, List.mem_append, List.mem_map, hw1] at hmem
    rcases hmem with ⟨d, hd, e⟩ | ⟨y, hy, e⟩
    · rw [← e, Sheffield.Proved.ord_ok d b (hw3 d hd)]
    · simp at hy; subst hy; exact absurd e.symm (not_burger_of_isMatch hpk _)
  -- the burger at `p` is a `c`-burger, and `X(p+1, k−1)` contains only `b`-symbols
  have hcases := (Sheffield.isMatch_iff_cases X p k).1 hpk
  have hXp : X p = .burger c ∧ ∀ s ∈ (window X (p + 1) (k - 1)).toWord,
      s = .burger b ∨ s = .order b := by
    rcases hcases with ⟨-, h | h | h | h⟩
    · obtain ⟨h1, h2, h3⟩ := h
      rw [hXk] at h2
      have hc : c = .H := by cases hc' : c <;> simp_all
      have hbC : b = .C := by cases b <;> simp_all [c, Burger.swap]
      rw [hc]; refine ⟨h1, ?_⟩; rw [hbC]; exact h3
    · obtain ⟨h1, h2, h3⟩ := h
      rw [hXk] at h2
      have hc : c = .C := by cases hc' : c <;> simp_all
      have hbH : b = .H := by cases b <;> simp_all [c, Burger.swap]
      rw [hc]; refine ⟨h1, ?_⟩; rw [hbH]; exact h3
    · exact absurd (h.2.1.symm.trans hXk) (by simp)
    · exact absurd (h.2.1.symm.trans hXk) (by simp)
  obtain ⟨hXp, hmid⟩ := hXp
  have hbc : b ≠ c := (swap_ne b).symm
  refine ⟨hpm, ?_⟩
  have hkey := walk_flat hX c (a := p) (b := i - 1) (by omega) (by
    intro q hq1 hq2 hqc
    rcases lt_trichotomy q k with hqk | hqk | hqk
    · rcases eq_or_lt_of_le hq1 with e | hpq
      · subst e; exact ⟨k, by omega, by omega, Or.inl hpk⟩
      · -- `q ∈ (p, k)`: matched inside `X(p+1, k−1)`
        by_contra hno
        have hmem : X q ∈ (window X (p + 1) (k - 1)).toWord :=
          mem_window.2 ⟨q, by omega, by omega, rfl, fun ⟨l, hl1, hl2, hl⟩ =>
            hno ⟨l, by omega, by omega, hl⟩⟩
        rcases hmid _ hmem with e | e
        · rcases hqc with h | h
          · rw [(Y_burger_iff X q c).1 h] at e; exact hbc (Sym.burger.inj e).symm
          · rcases Y_cases X q with h' | ⟨h1, -⟩ | ⟨h1, -⟩
            · rw [h'] at h; rw [h] at e; simp at e
            · rw [h1] at e; simp at e
            · rw [h1] at e; simp at e
        · rcases hqc with h | h
          · rw [(Y_burger_iff X q c).1 h] at e; simp at e
          · rcases Y_cases X q with h' | ⟨h1, -⟩ | ⟨h1, -⟩
            · rw [h'] at h; rw [h] at e; exact hbc (Sym.order.inj e).symm
            · rw [h1] at e; simp at e
            · rw [h1] at e; simp at e
    · subst hqk; exact ⟨p, by omega, by omega, Or.inr hpk⟩
    · rcases hqc with h | h
      · -- a `c`-burger in `[m, i − 1]` is matched inside `X(m, i − 1)`
        by_contra hno
        have hXq := (Y_burger_iff X q c).1 h
        have hmem : Sym.burger c ∈ (window X m (i - 1)).toWord :=
          mem_window.2 ⟨q, by omega, hq2, hXq, fun ⟨l, hl1, hl2, hl⟩ =>
            hno ⟨l, by omega, hl2, hl⟩⟩
        simp only [Reduced.toWord, List.mem_append, List.mem_map, hw1] at hmem
        rcases hmem with ⟨d, -, e⟩ | ⟨y, hy, e⟩
        · cases d <;> simp [Demand.toSym] at e
        · simp at hy; subst hy; exact hbc (Sym.burger.inj e)
      · -- a `c`-order of `Y` after `k`: its match is not before `m`
        have hnb : ∀ b', X q ≠ .burger b' := by
          intro b' e
          have := (Y_burger_iff X q b').2 e
          rw [this] at h; simp at h
        obtain ⟨l, hl⟩ := order_matched hA hnb
        refine ⟨l, ?_, by have := hl.1; omega, Or.inr hl⟩
        by_contra hlp
        push Not at hlp
        have hmem : q ∈ outerOrders X i :=
          ⟨by omega, by omega, ⟨l, hl⟩, by rw [mOf_eq hl]; omega⟩
        have := le_csSup (outerOrders_bdd X i) hmem
        omega)
  exact ⟨hkey.1.symm, hkey.2⟩

/-! ### From the walk to `Zⁿ` -/

lemma crd_ge_of_walk {n : ℕ} (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (c : Burger) {k1 k2 : ℤ}
    {D : ℤ} (h : ∀ k, k1 ≤ k → k ≤ k2 → D ≤ dB X c k) {s : ℝ} (hs1 : (k1 : ℝ) / n ≤ s)
    (hs2 : s ≤ (k2 : ℝ) / n) : (D : ℝ) / √(n : ℝ) ≤ crd c (Zfull n X s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Zfull_apply hn X hX, KR.crd_smul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (linInterp_crd_ge (k1 := k1) (k2 := k2)
    (fun k hk1 hk2 => by rw [crd_Dint]; exact_mod_cast h k hk1 hk2) ?_ ?_) (by positivity)
  · rw [div_le_iff₀ hn0] at hs1; linarith
  · rw [le_div_iff₀ hn0] at hs2; linarith

end LP
end GMS
