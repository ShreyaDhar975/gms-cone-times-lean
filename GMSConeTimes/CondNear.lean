import GMSConeTimes.CondPaths

/-!
# Corollary `prop-cone-limit-no-burger`, item (1): the near/far decomposition of `Zⁿ`

* `Zfull_split`: `Zⁿ(t) = Zⁿ(−1) + Zⁿ[τ_{−n} X](t + 1)`: the path before time `−1` is that of the
  far word `X_{≤ −n}`, which is independent of the conditioning window `X(1−n, 0)`.
* `glue_split`: on `[−T, 0]`, `Zⁿ = glueC (Zⁿ|_{[−1,0]}, Zⁿ[τ_{−n} X])`.
* `Xf n X`: the word with the far past `X_{≤ −n}` replaced by `F`s. Its path on `[−1, 0]` is the
  path `D̂` of the paper (unmatched `F`s of `X(1−n, 0)` get increment `0`), a function of the window
  letters only (`nearF_congr`); it is within `2 N_F(X(1−n,0))/√n` of `Zⁿ` (`near_flat_close`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-! ### The split at time `−1` -/

lemma Zfull_eq_lin {n : ℕ} (hn : 1 ≤ n) (X : Seq) (t : ℝ) :
    Zfull n X t = Lmap ((√(n : ℝ))⁻¹ • linInterp (Aint X) (n * t)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn0.le]
  simp only [Zfull, Apath, hsq, div_inv_eq_mul, mul_comm t]

lemma Aint_tr (c : ℤ) (X : Seq) (k : ℤ) : Aint (tr c X) k = Aint X (k + c) - Aint X c := by
  have h1 : Dwalk (tr c X) k = Dwalk X (k + c) - Dwalk X c := by
    unfold Dwalk; simp only [Y_tr]; exact walk_shift (fun j => (Y X j).disc) c k
  have h2 : Cwalk (tr c X) k = Cwalk X (k + c) - Cwalk X c := by
    unfold Cwalk; simp only [Y_tr]; exact walk_shift (fun j => (Y X j).cnt) c k
  simp only [Aint, h1, h2, Prod.mk_sub_mk]
  push_cast; rfl

lemma Aint_zero (X : Seq) : Aint X 0 = 0 := by
  simp [Aint, Dwalk, Cwalk, walk]

lemma Zfull_zero {n : ℕ} (hn : 1 ≤ n) (X : Seq) : Zfull n X 0 = 0 := by
  rw [Zfull_eq_lin hn, mul_zero]
  have := linInterp_int (Aint X) 0
  push_cast at this
  rw [this, Aint_zero, smul_zero]
  simp [Lmap]

theorem Zfull_split {n : ℕ} (hn : 1 ≤ n) (X : Seq) (t : ℝ) :
    Zfull n X t = Zfull n X (-1) + Zfull n (tr (-(n : ℤ)) X) (t + 1) := by
  rw [Zfull_eq_lin hn, Zfull_eq_lin hn, Zfull_eq_lin hn]
  have hA : Aint (tr (-(n : ℤ)) X) = fun k => Aint X (k + -(n : ℤ)) - Aint X (-(n : ℤ)) := by
    funext k; exact Aint_tr _ X k
  rw [hA, linInterp_shift]
  have e1 : (n : ℝ) * (t + 1) + ((-(n : ℤ) : ℤ) : ℝ) = n * t := by push_cast; ring
  have e2 : (n : ℝ) * (-1) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [e1, e2, linInterp_int, ← Lmap_add, smul_sub]
  congr 1
  abel

lemma glue_split_pt {n : ℕ} (hn : 1 ≤ n) (X : Seq) {T : ℝ} (hT : 0 ≤ T) {u : ℝ} (hu0 : u ≤ 0)
    (huT : -T ≤ u) :
    Zfull n X u = Zhat (negHalf (ZnPath n X 1)) (PS.ext (negT_le hT) (ZnPath n (tr (-(n : ℤ)) X) T)) u := by
  simp only [Zhat, PS.ext, min_eq_left hu0]
  have hmem2 : min (u + 1) 0 ∈ Icc (-T) T :=
    ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans hT⟩
  rw [Set.projIcc_of_mem _ hmem2, Zfull_eq, negHalf_apply, Zfull_eq]
  have hp : ((rhoN (Set.projIcc (-1) 1 neg_one_le_one u) : Set.Icc (-1 : ℝ) 1) : ℝ) =
      max (-1) u := by
    simp only [rhoN, ContinuousMap.coe_mk, Set.coe_projIcc, min_eq_right (show u ≤ 1 by linarith)]
    exact min_eq_left (max_le (by norm_num) hu0)
  rw [hp]
  dsimp only
  rcases le_or_gt (-1) u with h1 | h1
  · rw [max_eq_right h1, min_eq_right (by linarith : (0 : ℝ) ≤ u + 1), Zfull_zero hn, add_zero]
  · rw [max_eq_left h1.le, min_eq_left (by linarith : u + 1 ≤ 0)]
    exact Zfull_split hn X u

/-- On `[−T, 0]`, `Zⁿ` is the glueing of its restriction to `[−1,0]` and the far path. -/
theorem glue_split {n : ℕ} (hn : 1 ≤ n) (X : Seq) {T : ℝ} (hT : 0 ≤ T) :
    RcT hT (ZnPath n X T) =
      RcT hT (glueC hT (negHalf (ZnPath n X 1), ZnPath n (tr (-(n : ℤ)) X) T)) := by
  ext1 t
  simp only [RcT, ContinuousMap.comp_apply, glueC_apply]
  rw [Zfull_eq]
  exact glue_split_pt hn X hT (min_le_right _ _) (negClamp hT t).2.1

/-! ### The flattened word -/

/-- `X` with its far past `X_{≤ −n}` replaced by `F`s. -/
def Xf (n : ℕ) (X : Seq) : Seq := fun i => if i ≤ -(n : ℤ) then .flex else X i

lemma measurable_Xf (n : ℕ) : Measurable (Xf n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ≤ -(n : ℤ)
  · simp only [Xf, hi, ite_true]; exact measurable_const
  · simp only [Xf, hi, ite_false]; exact measurable_pi_apply i

/-- The near path of the flattened word, a function of the window letters. -/
def nearF (n : ℕ) (X : Seq) : PathT := negHalf (ZnPath n (Xf n X) 1)

lemma measurable_nearF (n : ℕ) : Measurable (nearF n) :=
  continuous_negHalf.measurable.comp ((measurable_ZnPath_T n 1).comp (measurable_Xf n))

lemma nearF_congr {n : ℕ} (hn : 1 ≤ n) {X X' : Seq}
    (h : ∀ i ∈ Finset.Icc (1 - (n : ℤ)) 0, X i = X' i) : nearF n X = nearF n X' := by
  ext1 t
  simp only [nearF, negHalf_apply]
  refine ZnPath_congr (fun i hi => ?_) hn _ (min_le_right _ _)
  simp only [Xf]
  by_cases hin : i ≤ -(n : ℤ)
  · simp [hin]
  · simp only [hin, ite_false]; exact h i (Finset.mem_Icc.2 ⟨by omega, hi⟩)

/-! ### Counting the differences -/

lemma isMatch_congr {X X' : Seq} {m i : ℤ} (h : ∀ k, m ≤ k → k ≤ i → X k = X' k)
    (hm : IsMatch X m i) : IsMatch X' m i := by
  obtain ⟨hmi, b, hb, hout, hmin⟩ := hm
  refine ⟨hmi, b, by rw [← h m le_rfl hmi.le]; exact hb, ?_, fun n' h1 h2 => ?_⟩
  · rwa [← Sheffield.Proved.window_congr h le_rfl]
  · rw [← Sheffield.Proved.window_congr h h2.le]; exact hmin n' h1 h2

lemma cF_step_ge (r : Reduced) (x : Sym) : cF r ≤ cF (Reduced.step r x) := by
  unfold cF
  cases x with
  | burger b => simp [Reduced.step]
  | order b =>
    show r.orders.count .flex ≤ (r.fill (.ord b)).orders.count .flex
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp
  | flex =>
    show r.orders.count .flex ≤ (r.fill .flex).orders.count .flex
    rcases fill_cases r .flex with ⟨hf, -⟩ | ⟨s', hf⟩ <;> rw [hf] <;> simp

lemma cF_step_flex (r : Reduced) (h : r.burgers = []) :
    cF (Reduced.step r .flex) = cF r + 1 := by
  unfold cF
  show (r.fill .flex).orders.count .flex = r.orders.count .flex + 1
  unfold Reduced.fill
  rw [h]
  simp [extractLast]

/-- The positions of `X(a, b)` where `Y` changes when the past before `a` is altered number at
most `N_F(X(a, b))`. -/
theorem card_diff_le {X X' : Seq} {a : ℤ} (hagree : ∀ i, a ≤ i → X i = X' i)
    (hmatch : ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i) :
    ∀ k : ℕ, ((Finset.Icc a (a - 1 + k)).filter (fun j => Y X j ≠ Y X' j)).card ≤
      cF (window X a (a - 1 + k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    set b := a - 1 + (k : ℤ)
    have hb : a - 1 + ((k + 1 : ℕ) : ℤ) = b + 1 := by simp only [b]; push_cast; ring
    rw [hb]
    have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hstep := window_succ_gen X (a := a) (b := b) (by simp only [b]; omega)
    rw [hIcc, Finset.filter_insert, hstep]
    by_cases hd : Y X (b + 1) ≠ Y X' (b + 1)
    · rw [if_pos hd]
      refine (Finset.card_insert_le _ _).trans ?_
      -- the new position is an `F` unmatched in `X(a, b+1)`
      have hF : X (b + 1) = .flex := by
        by_contra hF
        apply hd
        rw [Sheffield.Proved.Y_of_ne_flex X _ hF, Sheffield.Proved.Y_of_ne_flex X' _
          (by rwa [← hagree _ (by simp only [b]; omega)]), hagree _ (by simp only [b]; omega)]
      have hnb : (window X a b).burgers = [] := by
        by_contra hne
        obtain ⟨m, -, hm⟩ := hmatch _ hF
        have hle := match_le_iff hm hF (j := a - 1) (by simp only [b]; omega)
        rw [show a - 1 + 1 = a by ring, show b + 1 - 1 = b by ring] at hle
        have hma : a ≤ m := by by_contra h; push Not at h; exact hne (hle.1 (by omega))
        have hm' := isMatch_congr (fun k h1 _ => hagree k (by omega)) hm
        obtain ⟨c, hc, -⟩ := hm.2
        have hF' : X' (b + 1) = .flex := by
          rw [← hagree _ (by simp only [b]; omega)]; exact hF
        have hc' : X' m = .burger c := by rw [← hagree m hma]; exact hc
        apply hd
        rw [Sheffield.Proved.Y_flex_some X _ m c hF hm hc,
          Sheffield.Proved.Y_flex_some X' _ m c hF' hm' hc']
      rw [hF, cF_step_flex _ hnb]
      omega
    · rw [if_neg hd]
      exact ih.trans (cF_step_ge _ _)

lemma abs_cnt_le (s : Sym) : |(s.cnt : ℝ)| ≤ 1 := by
  rcases s with b | b | _ <;> simp [Sym.cnt]

lemma abs_disc_le (s : Sym) : |(s.disc : ℝ)| ≤ 1 := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.disc]

/-- A sum over `Ioc k 0` of terms vanishing where `Y` agrees and bounded by `2` elsewhere. -/
lemma sum_diff_le {X X' : Seq} (g : Sym → ℤ) (hg : ∀ s, |(g s : ℝ)| ≤ 1) {n : ℕ} {k : ℤ}
    (hk : -(n : ℤ) ≤ k) :
    |∑ j ∈ Finset.Ioc k 0, ((g (Y X j) : ℝ) - g (Y X' j))| ≤
      2 * (((Finset.Icc (1 - (n : ℤ)) 0).filter (fun j => Y X j ≠ Y X' j)).card : ℝ) := by
  classical
  calc |∑ j ∈ Finset.Ioc k 0, ((g (Y X j) : ℝ) - g (Y X' j))|
      ≤ ∑ j ∈ Finset.Ioc k 0, |((g (Y X j) : ℝ) - g (Y X' j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ioc k 0, (if Y X j ≠ Y X' j then (2 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : Y X j ≠ Y X' j
        · rw [if_pos h]
          have := abs_sub (g (Y X j) : ℝ) (g (Y X' j))
          linarith [hg (Y X j), hg (Y X' j)]
        · rw [if_neg h]; push Not at h; rw [h, sub_self, abs_zero]
    _ = 2 * (((Finset.Ioc k 0).filter (fun j => Y X j ≠ Y X' j)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ ≤ 2 * (((Finset.Icc (1 - (n : ℤ)) 0).filter (fun j => Y X j ≠ Y X' j)).card : ℝ) := by
        gcongr
        intro j hj
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢
        omega

lemma norm_Aint_diff_le {X X' : Seq} {n : ℕ} {k : ℤ} (hk1 : -(n : ℤ) ≤ k) (hk2 : k ≤ 0) :
    ‖Aint X k - Aint X' k‖ ≤
      2 * (((Finset.Icc (1 - (n : ℤ)) 0).filter (fun j => Y X j ≠ Y X' j)).card : ℝ) := by
  have hw : ∀ (g : Sym → ℤ) (Z : Seq), ((walk (fun j => g (Y Z j)) k : ℤ) : ℝ) =
      -∑ j ∈ Finset.Ioc k 0, (g (Y Z j) : ℝ) := fun g Z => by
    unfold walk
    by_cases h0 : 0 ≤ k
    · have : k = 0 := le_antisymm hk2 h0
      subst this; simp
    · rw [if_neg h0]; push_cast; rfl
  have hD := sum_diff_le (X := X) (X' := X') Sym.disc abs_disc_le hk1
  have hC := sum_diff_le (X := X) (X' := X') Sym.cnt abs_cnt_le hk1
  rw [Prod.norm_def, max_le_iff]
  simp only [Aint, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Dwalk, Cwalk]
  rw [hw Sym.disc X, hw Sym.disc X', hw Sym.cnt X, hw Sym.cnt X']
  constructor
  · rw [show -∑ j ∈ Finset.Ioc k 0, ((Y X j).disc : ℝ) - -∑ j ∈ Finset.Ioc k 0, ((Y X' j).disc : ℝ)
      = -∑ j ∈ Finset.Ioc k 0, (((Y X j).disc : ℝ) - (Y X' j).disc) by
        rw [Finset.sum_sub_distrib]; ring, abs_neg]
    exact hD
  · rw [show -∑ j ∈ Finset.Ioc k 0, ((Y X j).cnt : ℝ) - -∑ j ∈ Finset.Ioc k 0, ((Y X' j).cnt : ℝ)
      = -∑ j ∈ Finset.Ioc k 0, (((Y X j).cnt : ℝ) - (Y X' j).cnt) by
        rw [Finset.sum_sub_distrib]; ring, abs_neg]
    exact hC

lemma norm_Lmap_le (v : ℝ × ℝ) : ‖Lmap v‖ ≤ ‖v‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Lmap, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
    have := abs_add_le v.2 v.1
    linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|]
  · rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
    have := abs_sub v.2 v.1
    linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|]

lemma norm_linInterp_le {a : ℤ → ℝ × ℝ} {x M : ℝ} (h1 : ‖a ⌊x⌋‖ ≤ M)
    (h2 : Int.fract x ≠ 0 → ‖a (⌊x⌋ + 1)‖ ≤ M) : ‖linInterp a x‖ ≤ M := by
  unfold linInterp
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  by_cases hf : Int.fract x = 0
  · rw [hf, sub_zero, one_smul, zero_smul, add_zero]; exact h1
  calc ‖(1 - Int.fract x) • a ⌊x⌋ + Int.fract x • a (⌊x⌋ + 1)‖
      ≤ (1 - Int.fract x) * ‖a ⌊x⌋‖ + Int.fract x * ‖a (⌊x⌋ + 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hf0]
    _ ≤ (1 - Int.fract x) * M + Int.fract x * M :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left (h2 hf) hf0)
    _ = M := by ring

/-- The near path and its flattened version are within `2 N_F(X(1−n,0))/√n`. -/
theorem near_flat_close {n : ℕ} (hn : 1 ≤ n) {X : Seq}
    (hmatch : ∀ i : ℤ, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i) :
    dist (negHalf (ZnPath n X 1)) (nearF n X) ≤
      2 * (cF (window X (1 - n) 0) : ℝ) / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hcard := card_diff_le (X := X) (X' := Xf n X) (a := 1 - (n : ℤ))
    (fun i hi => by simp only [Xf]; rw [if_neg (by omega)]) hmatch n
  rw [show (1 - (n : ℤ)) - 1 + (n : ℤ) = 0 by ring] at hcard
  set K : ℝ := (((Finset.Icc (1 - (n : ℤ)) 0).filter (fun j => Y X j ≠ Y (Xf n X) j)).card : ℝ)
  have hK : K ≤ cF (window X (1 - n) 0) := by
    convert (Nat.cast_le (α := ℝ)).2 hcard using 1
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  simp only [nearF, negHalf_apply]
  rw [Zfull_eq, Zfull_eq, Zfull_eq_lin hn, Zfull_eq_lin hn, dist_eq_norm, ← Lmap_sub', ← smul_sub]
  refine (norm_Lmap_le _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  set u : ℝ := ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ)
  have hu0 : u ≤ 0 := min_le_right _ _
  have hu1 : -1 ≤ u := (rhoN t).2.1
  have hlin : linInterp (Aint X) (n * u) - linInterp (Aint (Xf n X)) (n * u) =
      linInterp (fun k => Aint X k - Aint (Xf n X) k) (n * u) := by
    unfold linInterp; simp only [smul_sub]; abel
  rw [hlin]
  have hbd : ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ 0 → ‖Aint X k - Aint (Xf n X) k‖ ≤ 2 * K :=
    fun k h1 h2 => norm_Aint_diff_le h1 h2
  have hfl1 : -(n : ℤ) ≤ ⌊(n : ℝ) * u⌋ := by
    rw [Int.le_floor]; push_cast; nlinarith
  have hfl2 : ⌊(n : ℝ) * u⌋ ≤ 0 := by
    rw [Int.floor_le_iff]; push_cast; nlinarith
  have hli : ‖linInterp (fun k => Aint X k - Aint (Xf n X) k) (n * u)‖ ≤ 2 * K := by
    refine norm_linInterp_le (hbd _ hfl1 hfl2) fun hf => hbd _ (by omega) ?_
    by_contra hlt
    push Not at hlt
    have h0 : ⌊(n : ℝ) * u⌋ = 0 := by omega
    have : (n : ℝ) * u = 0 := by
      have h3 : (0 : ℝ) ≤ n * u := by
        have := Int.floor_le ((n : ℝ) * u); rw [h0] at this; push_cast at this; linarith
      nlinarith
    apply hf; rw [this, Int.fract_zero]
  calc (√(n : ℝ))⁻¹ * ‖linInterp (fun k => Aint X k - Aint (Xf n X) k) (n * u)‖
      ≤ (√(n : ℝ))⁻¹ * (2 * K) := by gcongr
    _ ≤ (√(n : ℝ))⁻¹ * (2 * (cF (window X (1 - n) 0) : ℝ)) := by gcongr
    _ = 2 * (cF (window X (1 - n) 0) : ℝ) / √(n : ℝ) := by rw [div_eq_inv_mul]

end PS
end GMS
