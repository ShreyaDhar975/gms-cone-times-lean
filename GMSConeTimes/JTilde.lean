import GMSConeTimes.LateF

/-!
# Proposition `prop-J-reg-var`, second statement (`J̃`)

`J̃` is the smallest `j ≥ 1` such that `X(−j,−1)` contains no `F` symbol, so
`{J̃ > n} = JtE n = {X(−j,−1)` contains an `F` for all `1 ≤ j ≤ n}`.

* `JtE_eq`: for `n ≥ 1`, `JtE n = {X_{−1} = F} ∩ {X(−n,−2)` has no burgers`}` (the paper:
  "with probability `p/2`, `J̃` is the smallest `j` for which `X(−j,−2)` contains a burger").
  The nontrivial inclusion uses `noF_of_first_burger`: if `𝓡(v)` has no burgers and `𝓡(x v)` has
  one, then `𝓡(x v)` has no `F` (fold invariant `Inv`).
* `measure_JtE`: `P(J̃ > n) = κ P(J > n − 1)`, `κ = P(X_1 = F)` (`= p/2`).
* **`Jt_reg_var`**: `P(J̃ > ca)/P(J̃ > a) → c^{−μ}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### Reduced words -/

lemma window_succ_gen (X : Seq) {a b : ℤ} (h : a ≤ b + 1) :
    window X a (b + 1) = Reduced.step (window X a b) (X (b + 1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X a b (b + 1) h (by omega)]
  have : Sheffield.segment X (b + 1) (b + 1) = [X (b + 1)] := by
    rw [Sheffield.Proved.segment_eq_range, show b + 1 - (b + 1) + 1 = 1 by ring]
    simp
  rw [this]
  unfold reduce
  rw [List.foldl_append]
  rfl

lemma segment_cons (X : Seq) {a b : ℤ} (h : a ≤ b) :
    Sheffield.segment X a b = X a :: Sheffield.segment X (a + 1) b := by
  rw [Sheffield.Proved.segment_append X a a b (by omega) h]
  have : Sheffield.segment X a a = [X a] := by
    rw [Sheffield.Proved.segment_eq_range, show a - a + 1 = 1 by ring]
    simp
  rw [this]
  rfl

lemma window_empty (X : Seq) {a b : ℤ} (h : b < a) : window X a b = Reduced.empty := by
  unfold window
  rw [Sheffield.Proved.segment_eq_range, show (b - a + 1).toNat = 0 by omega]
  rfl

lemma step_burgers_congr {r s : Reduced} (h : r.burgers = s.burgers) (x : Sym) :
    (Reduced.step r x).burgers = (Reduced.step s x).burgers := by
  cases x with
  | burger c => simp [Reduced.step, h]
  | order d =>
    simp only [Reduced.step, Reduced.fill, h]
    rcases extractLast (Demand.ord d).fills s.burgers with _ | ⟨y, l⟩ <;> rfl
  | flex =>
    simp only [Reduced.step, Reduced.fill, h]
    rcases extractLast Demand.flex.fills s.burgers with _ | ⟨y, l⟩ <;> rfl

/-- The fold invariant: either the extra bottom burger `b` survives and no `F` was left
unmatched, or both runs have the same burgers. -/
def Inv (b : Burger) (A B : Reduced) : Prop :=
  (A = ⟨B.orders, b :: B.burgers⟩ ∧ B.orders.count .flex = 0) ∨ A.burgers = B.burgers

lemma Inv_step {b : Burger} {A B : Reduced} (h : Inv b A B) (x : Sym) :
    Inv b (Reduced.step A x) (Reduced.step B x) := by
  rcases h with ⟨rfl, hF⟩ | h
  · rcases B with ⟨O, R⟩
    simp only at hF ⊢
    have hfill : ∀ o : Demand, o ≠ .flex ∨ o.fills b = true →
        Inv b (Reduced.fill ⟨O, b :: R⟩ o) (Reduced.fill ⟨O, R⟩ o) := by
      intro o ho
      simp only [Reduced.fill, extractLast]
      rcases h' : extractLast o.fills R with _ | ⟨y, R'⟩
      · simp only
        by_cases hb : o.fills b = true
        · simp only [hb, ite_true]; exact Or.inr rfl
        · simp only [hb]
          left
          refine ⟨rfl, ?_⟩
          rcases ho with ho | ho
          · simp [List.count_append, hF, ho]
          · exact absurd ho hb
      · simp only; exact Or.inl ⟨rfl, hF⟩
    cases x with
    | burger c => exact Or.inl ⟨rfl, hF⟩
    | order d => exact hfill (.ord d) (Or.inl (by simp))
    | flex => exact hfill .flex (Or.inr rfl)
  · exact Or.inr (step_burgers_congr h x)

lemma Inv_foldl {b : Burger} : ∀ (v : List Sym) {A B : Reduced}, Inv b A B →
    Inv b (v.foldl Reduced.step A) (v.foldl Reduced.step B)
  | [], _, _, h => h
  | x :: v, _, _, h => Inv_foldl v (Inv_step h x)

/-- If `𝓡(v)` has no burgers and `𝓡(x v)` has one, then `𝓡(x v)` has no `F`. -/
lemma noF_of_first_burger {x : Sym} {v : List Sym} (hv : (reduce v).burgers = [])
    (hxv : (reduce (x :: v)).burgers ≠ []) : cF (reduce (x :: v)) = 0 := by
  have h0 : ∃ b, Inv b (Reduced.step Reduced.empty x) Reduced.empty := by
    cases x with
    | burger c => exact ⟨c, Or.inl ⟨rfl, rfl⟩⟩
    | order d =>
      refine ⟨.H, Or.inr ?_⟩
      simp [Reduced.step, Reduced.fill, Reduced.empty, extractLast]
    | flex =>
      refine ⟨.H, Or.inr ?_⟩
      simp [Reduced.step, Reduced.fill, Reduced.empty, extractLast]
  obtain ⟨b, hb⟩ := h0
  have hI := Inv_foldl v hb
  have e1 : reduce (x :: v) = v.foldl Reduced.step (Reduced.step Reduced.empty x) := rfl
  have e2 : reduce v = v.foldl Reduced.step Reduced.empty := rfl
  rw [← e1, ← e2] at hI
  rcases hI with ⟨h1, h2⟩ | h1
  · unfold cF; rw [h1]; exact h2
  · exact absurd (h1.trans hv) hxv

lemma cF_step_flex_of_burger {w : Reduced} (hw : w.burgers ≠ []) :
    cF (Reduced.step w .flex) = cF w := by
  simp only [Reduced.step, Reduced.fill]
  rcases h : extractLast Demand.flex.fills w.burgers with _ | ⟨y, s'⟩
  · exact absurd h (extractLast_flex_ne_none _ hw)
  · rfl

lemma cF_step_flex_of_noBurger {w : Reduced} (hw : w.burgers = []) :
    0 < cF (Reduced.step w .flex) := by
  simp [Reduced.step, Reduced.fill, hw, extractLast, cF]

/-! ### The event `{J̃ > n}` -/

/-- `{J̃ > n}`: `X(−j,−1)` contains an `F` for every `1 ≤ j ≤ n`. -/
def JtE (n : ℕ) : Set Seq := {X | ∀ j ∈ Finset.Icc 1 n, 0 < cF (window X (-(j : ℤ)) (-1))}

lemma JtE_eq {n : ℕ} (hn : 1 ≤ n) :
    JtE n = {X : Seq | X (-1) = .flex} ∩ {X | (window X (-(n : ℤ)) (-2)).burgers = []} := by
  classical
  have hw1 : ∀ (X : Seq) (j : ℕ), 1 ≤ j →
      window X (-(j : ℤ)) (-1) = Reduced.step (window X (-(j : ℤ)) (-2)) (X (-1)) := fun X j hj => by
    have := window_succ_gen X (a := -(j : ℤ)) (b := -2) (by omega)
    rwa [show (-2 : ℤ) + 1 = -1 by ring] at this
  ext X
  constructor
  · intro hX
    -- `X_{−1} = F`
    have h1 := hX 1 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
    rw [hw1 X 1 le_rfl, window_empty X (by norm_num)] at h1
    have hF : X (-1) = .flex := by
      rcases h : X (-1) with c | d | _
      · rw [h] at h1; simp [Reduced.step, Reduced.empty, cF] at h1
      · rw [h] at h1; simp [Reduced.step, Reduced.fill, Reduced.empty, extractLast, cF] at h1
      · rfl
    refine ⟨hF, ?_⟩
    -- no burgers in `X(−n,−2)`
    by_contra hB
    have hex : ∃ j : ℕ, (window X (-(j : ℤ)) (-2)).burgers ≠ [] := ⟨n, hB⟩
    set j0 := Nat.find hex
    have hj0 : (window X (-(j0 : ℤ)) (-2)).burgers ≠ [] := Nat.find_spec hex
    have hj0n : j0 ≤ n := Nat.find_min' hex hB
    have hj02 : 2 ≤ j0 := by
      by_contra h
      push Not at h
      rw [window_empty X (by omega)] at hj0
      exact hj0 rfl
    have hprev : (window X (-((j0 - 1 : ℕ) : ℤ)) (-2)).burgers = [] := by
      have := Nat.find_min hex (show j0 - 1 < j0 by omega)
      push Not at this
      exact this
    have hseg := segment_cons X (a := -(j0 : ℤ)) (b := -2) (by omega)
    have hv : (reduce (Sheffield.segment X (-(j0 : ℤ) + 1) (-2))).burgers = [] := by
      have : -(j0 : ℤ) + 1 = -((j0 - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ j0)]; ring
      rw [this]; exact hprev
    have hxv : (reduce (X (-(j0 : ℤ)) :: Sheffield.segment X (-(j0 : ℤ) + 1) (-2))).burgers ≠ [] := by
      rw [← hseg]; exact hj0
    have hcF := noF_of_first_burger hv hxv
    rw [← hseg] at hcF
    have h2 := hX j0 (Finset.mem_Icc.2 ⟨by omega, hj0n⟩)
    rw [hw1 X j0 (by omega), hF, cF_step_flex_of_burger hj0] at h2
    have : cF (window X (-(j0 : ℤ)) (-2)) = 0 := hcF
    omega
  · rintro ⟨hF, hB⟩ j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
    rw [hw1 X j hj1, hF]
    refine cF_step_flex_of_noBurger ?_
    -- monotonicity via `tr (−1)`
    have e : ∀ k : ℕ, 1 ≤ k → window X (-(k : ℤ)) (-2) = window (tr (-1) X) (-((k - 1 : ℕ) : ℤ)) (-1) :=
      fun k hk => by
        rw [window_tr]
        congr 1 <;> push_cast [Nat.cast_sub hk] <;> ring
    have hJ : tr (-1) X ∈ Jn (n - 1) := by
      show (window (tr (-1) X) (-((n - 1 : ℕ) : ℤ)) (-1)).burgers = []
      rw [← e n hn]; exact hB
    have := Jn_sub_Jm (show j - 1 ≤ n - 1 by omega) hJ
    rw [e j hj1]; exact this

variable (p : unitInterval)

lemma measure_JtE {n : ℕ} (hn : 1 ≤ n) :
    (mu p (JtE n)).toReal = (mu p {X : Seq | X 1 = .flex}).toReal * (mu p (Jn (n - 1))).toReal := by
  rw [JtE_eq hn]
  have hA : DepOn {(-1 : ℤ)} {X : Seq | X (-1) = .flex} := fun X X' h => by
    simp only [Set.mem_ofPred_eq]; rw [h _ (Finset.mem_singleton_self _)]
  have hB : DepOn (Finset.Icc (-(n : ℤ)) (-2)) {X : Seq | (window X (-(n : ℤ)) (-2)).burgers = []} :=
    depOn_window (fun r => r.burgers = [])
  rw [indep_inter p (Finset.disjoint_left.2 fun x hx hy => by
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega) hA hB, ENNReal.toReal_mul]
  congr 1
  · have hm : MeasurableSet {X : Seq | X 1 = .flex} := measurableSet_coord {Sym.flex}
    have := (RW.mp_translate p (-2)).measure_preimage hm.nullMeasurableSet
    rw [← this]
    congr 2
  · have e := measure_window_shift (p := p) (fun r => r.burgers = []) (-((n - 1 : ℕ) : ℤ)) (-1) (-1)
    rw [show -((n - 1 : ℕ) : ℤ) + -1 = -(n : ℤ) by push_cast [Nat.cast_sub hn]; ring,
      show (-1 : ℤ) + -1 = -2 by ring] at e
    rw [e]
    rfl

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Proposition `prop-J-reg-var`, second statement** (conditional on the imported results):
`J̃` is regularly varying with exponent `μ`. -/
theorem Jt_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun a : ℝ => (mu p (JtE ⌊c * a⌋₊)).toReal / (mu p (JtE ⌊a⌋₊)).toReal) atTop
      (𝓝 (c ^ (-coneMu p))) := by
  have hκ := kappa_pos p hp0
  have hn : Tendsto (fun a : ℝ => ⌊a⌋₊ - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hL : Tendsto (fun a : ℝ => ((⌊c * a⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) / ((⌊a⌋₊ - 1 : ℕ) : ℝ)) atTop
      (𝓝 (c - 1)) := by
    have t1 := tendsto_nat_floor_mul_div_atTop (show 0 ≤ c by linarith)
    have t2 := tendsto_nat_floor_div_atTop (R := ℝ)
    have t3 := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have t4 := (t1.sub t2).div (t2.sub t3) (by norm_num)
    rw [sub_zero, div_one] at t4
    refine t4.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with a ha
    have ha0 : 0 < a := by linarith
    have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hfl1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
    rw [Nat.cast_sub hfl, Nat.cast_sub hfl1]
    simp only [Pi.div_apply]
    field_simp
    norm_num
  refine (J_ratio_limit Shi Shi2 Sup NotMin MU MC ML B hB hind p hp0 hp c hc atTop _ _ hn hL).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with a ha
  have ha0 : 0 < a := by linarith
  have hfl : ⌊a⌋₊ ≤ ⌊c * a⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hfl1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
  rw [measure_JtE p (hfl1.trans hfl), measure_JtE p hfl1,
    mul_div_mul_left _ _ hκ.ne', show ⌊a⌋₊ - 1 + (⌊c * a⌋₊ - ⌊a⌋₊) = ⌊c * a⌋₊ - 1 by omega]

end PS
end GMS
