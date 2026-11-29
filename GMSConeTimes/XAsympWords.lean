import GMSConeTimes.InfiniteF
import GMSConeTimes.Walk

/-!
# Deterministic word lemmas for Lemmas `prop-X-asymp` and `prop-X-asymp'`

Counts in a reduced word `r`: `cB r b` burgers of type `b`, `cO r b` orders of type `b`,
`cF r` flexible orders.

* Concatenation (`compA`, `compB`, `compC`): how the orders of `𝓡(v)` act on the burgers of
  `𝓡(u)` in `𝓡(uv)`.
  - `compA`: if `𝓡(v)` has no burgers and at least as many `b`-orders as `𝓡(u)` has
    `b`-burgers (both types), then `𝓡(uv)` has no burgers (used for `R_n`).
  - `compB`: if `𝓡(u)` has no orders and `#b-orders + #F ≤ #b-burgers` (both types), then
    `𝓡(uv)` has no orders (used for `R_n^*`).
  - `compC`: if `𝓡(v)` has a burger, or `#b-orders + #F < #b-burgers` for one type, then
    `𝓡(uv)` has a burger (used for `R'_n`).
* Walk description of `F`-free words (`lindley`, `cB_sub_cO`): the number of `b`-burgers of
  `𝓡(w)` is at most `a` if every suffix of `w` has `b`-value sum at most `a`, and
  `#b-burgers − #b-orders` is the `b`-value sum of `w`.
* `X` versus `Y` (`cB_window_Y`, `cO_window_le_Y`, `cO_Y_le_window`): the windows `X(a,b)` and
  `Y(a,b)` have the same burgers, and their order counts differ by at most the number of `F`'s.
-/

open Sheffield

namespace GMS
namespace XA

/-! ### Counts -/

/-- Number of burgers of type `b`. -/
def cB (r : Reduced) (b : Burger) : ℕ := r.burgers.count b
/-- Number of orders of type `b`. -/
def cO (r : Reduced) (b : Burger) : ℕ := r.orders.count (.ord b)
/-- Number of flexible orders. -/
def cF (r : Reduced) : ℕ := r.orders.count .flex

/-- The `b`-coordinate value of a symbol: `hVal` for `H`, `cVal` for `C`. -/
def val : Burger → Sym → ℤ
  | .H => Sym.hVal
  | .C => Sym.cVal

lemma val_burger (b b' : Burger) : val b (.burger b') = if b' = b then 1 else 0 := by
  cases b <;> cases b' <;> rfl

lemma val_order (b b' : Burger) : val b (.order b') = if b' = b then -1 else 0 := by
  cases b <;> cases b' <;> rfl

lemma val_flex (b : Burger) : val b .flex = 0 := by cases b <;> rfl

lemma burger_cases (b : Burger) : b = .H ∨ b = .C := by cases b <;> simp

lemma eq_nil_of_counts {l : List Burger} (hH : l.count .H = 0) (hC : l.count .C = 0) : l = [] := by
  rcases l with _ | ⟨x, l⟩
  · rfl
  · exfalso
    rcases burger_cases x with rfl | rfl
    · simp at hH
    · simp at hC

lemma extractLast_count {P : Burger → Bool} {l : List Burger} {y : Burger} {l' : List Burger}
    (h : extractLast P l = some (y, l')) (b : Burger) :
    l.count b = l'.count b + (if y = b then 1 else 0) ∧ P y = true := by
  obtain ⟨l1, l2, rfl, rfl, hP, -⟩ := Sheffield.Proved.extractLast_spec P l y l' h
  refine ⟨?_, hP⟩
  simp only [List.count_append, List.count_cons, beq_iff_eq]
  omega

lemma extractLast_none_count {P : Burger → Bool} {l : List Burger}
    (h : extractLast P l = none) (b : Burger) (hb : P b = true) : l.count b = 0 := by
  have := Sheffield.Proved.extractLast_none P l h
  exact List.count_eq_zero.2 fun hm => by simp [this b hm] at hb

/-- Effect of one order on the counts. -/
lemma fill_cases (r : Reduced) (o : Demand) :
    (∃ y, o.fills y = true ∧ (r.fill o).orders = r.orders ∧
      ∀ b, cB r b = cB (r.fill o) b + (if y = b then 1 else 0)) ∨
    ((∀ b, o.fills b = true → cB r b = 0) ∧ (r.fill o).orders = r.orders ++ [o] ∧
      (r.fill o).burgers = r.burgers) := by
  unfold Reduced.fill
  rcases h : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · exact Or.inr ⟨fun b hb => extractLast_none_count h b hb, rfl, rfl⟩
  · refine Or.inl ⟨y, (extractLast_count h .H).2, rfl, fun b => ?_⟩
    exact (extractLast_count h b).1

lemma fills_ord (b y : Burger) : (Demand.ord b).fills y = true ↔ y = b := by
  cases b <;> cases y <;> simp [Demand.fills]

/-! ### Folding orders over a burger stack -/

/-- Each `b`-order removes a `b`-burger if there is one. -/
lemma foldA (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB (os.foldl Reduced.fill s) b ≤ cB s b - os.count (.ord b) := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    refine (ih _).trans ?_
    rcases fill_cases s o with ⟨y, hy, -, hc⟩ | ⟨h0, -, hb⟩
    · have := hc b
      by_cases ho : o = .ord b
      · subst ho
        rw [(fills_ord b y).1 hy] at this
        simp only [ite_true] at this
        simp only [ite_true]; omega
      · simp only [ho, ite_false]; split_ifs at this <;> omega
    · simp only [cB, hb]
      by_cases ho : o = .ord b
      · subst ho
        have := h0 b ((fills_ord b b).2 rfl)
        simp only [cB] at this
        simp [this]
      · simp [ho]

/-- If the burgers suffice, the orders of `os` are all filled. -/
lemma foldB (os : List Demand) : ∀ s : Reduced,
    os.count (.ord .H) + os.count .flex ≤ cB s .H →
    os.count (.ord .C) + os.count .flex ≤ cB s .C →
    (os.foldl Reduced.fill s).orders = s.orders := by
  induction os with
  | nil => intro s _ _; rfl
  | cons o os ih =>
    intro s hH hC
    simp only [List.foldl_cons]
    rcases fill_cases s o with ⟨y, hy, hord, hc⟩ | ⟨h0, -, -⟩
    · rw [ih _ ?_ ?_, hord]
      · have := hc .H
        rcases o with b | _
        · rw [(fills_ord b y).1 hy] at this
          rcases burger_cases b with rfl | rfl
          · simp only [List.count_cons, beq_iff_eq, ite_true] at hH; simp at this; omega
          · simp only [List.count_cons, beq_iff_eq] at hH; simp at hH this; omega
        · simp only [List.count_cons, beq_iff_eq] at hH; simp at hH; split_ifs at this <;> omega
      · have := hc .C
        rcases o with b | _
        · rw [(fills_ord b y).1 hy] at this
          rcases burger_cases b with rfl | rfl
          · simp only [List.count_cons, beq_iff_eq] at hC; simp at hC this; omega
          · simp only [List.count_cons, beq_iff_eq, ite_true] at hC; simp at this; omega
        · simp only [List.count_cons, beq_iff_eq] at hC; simp at hC; split_ifs at this <;> omega
    · exfalso
      rcases o with b | _
      · have := h0 b ((fills_ord b b).2 rfl)
        rcases burger_cases b with rfl | rfl
        · simp only [List.count_cons, beq_iff_eq, ite_true] at hH; omega
        · simp only [List.count_cons, beq_iff_eq, ite_true] at hC; omega
      · have := h0 .H rfl
        simp only [List.count_cons, beq_iff_eq, ite_true] at hH; omega

/-- A `b`-burger can only be removed by a `b`-order or an `F`. -/
lemma foldC (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB s b ≤ cB (os.foldl Reduced.fill s) b + os.count (.ord b) + os.count .flex := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    have := ih (s.fill o)
    rcases fill_cases s o with ⟨y, hy, -, hc⟩ | ⟨-, -, hb⟩
    · have h := hc b
      rcases o with b' | _
      · rw [(fills_ord b' y).1 hy] at h
        by_cases hbb : b' = b
        · subst hbb; simp at h ⊢; omega
        · simp [hbb] at h ⊢; omega
      · simp only [reduceCtorEq, ite_false, ite_true]; split_ifs at h <;> omega
    · have : cB (s.fill o) b = cB s b := by simp [cB, hb]
      split_ifs <;> omega

/-! ### Concatenation -/

lemma reduce_uv (u v : List Sym) :
    reduce (u ++ v) = ⟨((reduce v).orders.foldl Reduced.fill (reduce u)).orders,
      ((reduce v).orders.foldl Reduced.fill (reduce u)).burgers ++ (reduce v).burgers⟩ := by
  rw [Sheffield.Proved.reduce_append_reduce, Sheffield.Proved.Frac.reduce_concat]

lemma orders_prefix_uv (u v : List Sym) : (reduce u).orders <+: (reduce (u ++ v)).orders := by
  have : reduce (u ++ v) = v.foldl Reduced.step (reduce u) := by
    simp [reduce, List.foldl_append]
  rw [this]
  exact orders_prefix_foldl _ _

lemma cO_le_uv (u v : List Sym) (b : Burger) : cO (reduce u) b ≤ cO (reduce (u ++ v)) b :=
  (orders_prefix_uv u v).sublist.count_le _

lemma cF_le_uv (u v : List Sym) : cF (reduce u) ≤ cF (reduce (u ++ v)) :=
  (orders_prefix_uv u v).sublist.count_le _

lemma cB_le_uv (u v : List Sym) (b : Burger) : cB (reduce v) b ≤ cB (reduce (u ++ v)) b := by
  rw [reduce_uv]
  simp only [cB, List.count_append]
  omega

/-- Composition for `R_n`. -/
theorem compA (u v : List Sym) (hv : (reduce v).burgers = [])
    (hH : cB (reduce u) .H ≤ cO (reduce v) .H) (hC : cB (reduce u) .C ≤ cO (reduce v) .C) :
    (reduce (u ++ v)).burgers = [] := by
  rw [reduce_uv, hv, List.append_nil]
  show ((reduce v).orders.foldl Reduced.fill (reduce u)).burgers = []
  refine eq_nil_of_counts ?_ ?_
  · have := foldA .H (reduce v).orders (reduce u)
    simp only [cB, cO] at this hH; omega
  · have := foldA .C (reduce v).orders (reduce u)
    simp only [cB, cO] at this hC; omega

/-- Composition for `R_n^*`. -/
theorem compB (u v : List Sym) (hu : (reduce u).orders = [])
    (hH : cO (reduce v) .H + cF (reduce v) ≤ cB (reduce u) .H)
    (hC : cO (reduce v) .C + cF (reduce v) ≤ cB (reduce u) .C) :
    (reduce (u ++ v)).orders = [] := by
  rw [reduce_uv]
  simp only
  rw [foldB _ _ hH hC, hu]

/-- Composition for `R'_n`. -/
theorem compC (u v : List Sym)
    (h : (reduce v).burgers ≠ [] ∨
      (∃ b, cO (reduce v) b + cF (reduce v) < cB (reduce u) b)) :
    (reduce (u ++ v)).burgers ≠ [] := by
  rw [reduce_uv]
  simp only [ne_eq, List.append_eq_nil_iff, not_and_or]
  rcases h with h | ⟨b, hb⟩
  · exact Or.inr h
  · left
    intro h0
    have := foldC b (reduce v).orders (reduce u)
    rw [show cB ((reduce v).orders.foldl Reduced.fill (reduce u)) b = 0 by simp [cB, h0]] at this
    simp only [cO, cF] at hb
    omega

/-! ### Walk description of `F`-free words -/

lemma step_val (r : Reduced) (x : Sym) (hx : x ≠ .flex) (b : Burger) :
    (cB (r.step x) b : ℤ) = max 0 (cB r b + val b x) ∧
    (cB (r.step x) b : ℤ) - cO (r.step x) b = cB r b - cO r b + val b x := by
  rcases x with b' | b' | _
  · simp only [Reduced.step, cB, cO, List.count_append, List.count_singleton, val_burger,
      beq_iff_eq]
    split_ifs <;> push_cast <;> constructor <;> omega
  · simp only [Reduced.step, val_order]
    rcases fill_cases r (.ord b') with ⟨y, hy, hord, hc⟩ | ⟨h0, hord, hbur⟩
    · rw [(fills_ord b' y).1 hy] at hc
      have := hc b
      simp only [cO, hord]
      simp only [cB] at this ⊢
      split_ifs at this ⊢ <;> push_cast <;> constructor <;> omega
    · simp only [cB, cO, hord, hbur, List.count_append, List.count_singleton, Demand.ord.injEq,
        beq_iff_eq]
      by_cases hbb : b' = b
      · subst hbb
        have := h0 b' ((fills_ord b' b').2 rfl)
        simp only [cB] at this
        simp [this] <;> ring
      · simp only [hbb, ite_false]; push_cast; constructor <;> omega
  · exact absurd rfl hx

lemma sum_drop_snoc (f : Sym → ℤ) (w : List Sym) (x : Sym) (k : ℕ) (hk : k ≤ w.length) :
    (((w ++ [x]).drop k).map f).sum = ((w.drop k).map f).sum + f x := by
  rw [List.drop_append_of_le_length hk]
  simp

/-- **Lindley bound.** If every suffix of the `F`-free word `w` has `b`-sum at most `a ≥ 0`,
then `𝓡(w)` has at most `a` burgers of type `b`. -/
theorem lindley (b : Burger) (w : List Sym) (hw : Sym.flex ∉ w) (a : ℤ) (ha : 0 ≤ a)
    (h : ∀ k ≤ w.length, ((w.drop k).map (val b)).sum ≤ a) : (cB (reduce w) b : ℤ) ≤ a := by
  induction w using List.reverseRecOn generalizing a with
  | nil => simp [cB, reduce, Reduced.empty]; exact ha
  | append_singleton w x ih =>
    have hx : x ≠ .flex := fun hx => hw (by simp [hx])
    have hw' : Sym.flex ∉ w := fun hm => hw (List.mem_append_left _ hm)
    rw [Sheffield.Proved.reduce_snoc, (step_val _ x hx b).1]
    have h' : ∀ k ≤ w.length, ((w.drop k).map (val b)).sum ≤ a - val b x := by
      intro k hk
      have := h k (by simp; omega)
      rw [sum_drop_snoc _ _ _ _ hk] at this
      linarith
    have hax : 0 ≤ a - val b x := by
      have := h' w.length le_rfl
      simpa using this
    have := ih hw' (a - val b x) hax h'
    exact max_le ha (by linarith)

/-- `#b-burgers − #b-orders` of `𝓡(w)` is the `b`-sum of the `F`-free word `w`. -/
theorem cB_sub_cO (b : Burger) (w : List Sym) (hw : Sym.flex ∉ w) :
    (cB (reduce w) b : ℤ) - cO (reduce w) b = (w.map (val b)).sum := by
  induction w using List.reverseRecOn with
  | nil => simp [cB, cO, reduce, Reduced.empty]
  | append_singleton w x ih =>
    have hx : x ≠ .flex := fun hx => hw (by simp [hx])
    have hw' : Sym.flex ∉ w := fun hm => hw (List.mem_append_left _ hm)
    rw [Sheffield.Proved.reduce_snoc, (step_val _ x hx b).2, ih hw']
    simp

/-! ### `X` versus `Y` -/

lemma toWord_count_burger (r : Reduced) (b : Burger) : r.toWord.count (.burger b) = cB r b := by
  have h1 : (r.orders.map Demand.toSym).count (.burger b) = 0 :=
    List.count_eq_zero.2 fun hm => by
      obtain ⟨o, -, ho⟩ := List.mem_map.1 hm
      cases o <;> simp [Demand.toSym] at ho
  have h2 : (r.burgers.map Sym.burger).count (.burger b) = r.burgers.count b :=
    List.count_map_of_injective _ _ (fun _ _ h => Sym.burger.inj h) _
  simp [Reduced.toWord, List.count_append, h1, h2, cB]

lemma toWord_count_order (r : Reduced) (b : Burger) : r.toWord.count (.order b) = cO r b := by
  have h1 : (r.orders.map Demand.toSym).count (.order b) = r.orders.count (.ord b) := by
    have : (Sym.order b) = Demand.toSym (.ord b) := rfl
    rw [this]
    exact List.count_map_of_injective _ _ (fun x y h => by
      cases x <;> cases y <;> simp_all [Demand.toSym]) _
  have h2 : (r.burgers.map Sym.burger).count (.order b) = 0 :=
    List.count_eq_zero.2 fun hm => by simp at hm
  simp [Reduced.toWord, List.count_append, h1, h2, cO]

lemma toWord_count_flex (r : Reduced) : r.toWord.count .flex = cF r := by
  have h1 : (r.orders.map Demand.toSym).count .flex = r.orders.count .flex := by
    have : (Sym.flex) = Demand.toSym .flex := rfl
    rw [this]
    exact List.count_map_of_injective _ _ (fun x y h => by
      cases x <;> cases y <;> simp_all [Demand.toSym]) _
  have h2 : (r.burgers.map Sym.burger).count .flex = 0 :=
    List.count_eq_zero.2 fun hm => by simp at hm
  simp [Reduced.toWord, List.count_append, h1, h2, cF]

lemma Y_cases (X : Seq) (k : ℤ) : Y X k = X k ∨ (X k = .flex ∧ (∃ b, Y X k = .order b) ∨
    X k = .flex ∧ Y X k = .flex) := by
  by_cases hk : X k = .flex
  · right
    have : (∃ b, Y X k = .order b) ∨ Y X k = .flex := by
      unfold Y
      rw [hk]
      simp only
      rcases phi X k with _ | m
      · exact Or.inr rfl
      · simp only
        rcases X m with b | b | _
        · exact Or.inl ⟨b, rfl⟩
        · exact Or.inr rfl
        · exact Or.inr rfl
    rcases this with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr ⟨hk, h⟩
  · exact Or.inl (Sheffield.Proved.Y_of_ne_flex X k hk)

lemma Y_burger_iff (X : Seq) (k : ℤ) (b : Burger) : Y X k = .burger b ↔ X k = .burger b := by
  rcases Y_cases X k with h | ⟨h1, c, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · simp [h1, h2]
  · simp [h1, h2]

lemma Y_order_of (X : Seq) (k : ℤ) (b : Burger) (h : X k = .order b) : Y X k = .order b := by
  rw [Sheffield.Proved.Y_of_ne_flex X k (by rw [h]; simp), h]

lemma X_of_Y_order (X : Seq) (k : ℤ) (b : Burger) (h : Y X k = .order b) :
    X k = .order b ∨ X k = .flex := by
  rcases Y_cases X k with h' | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [← h', h]; exact Or.inl rfl
  · exact Or.inr h1
  · exact Or.inr h1

lemma count_map_burger (X : Seq) (l : List ℤ) (b : Burger) :
    (l.map (Y X)).count (.burger b) = (l.map X).count (.burger b) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, ih, Y_burger_iff]

lemma count_map_order_le (X : Seq) (l : List ℤ) (b : Burger) :
    (l.map X).count (.order b) ≤ (l.map (Y X)).count (.order b) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    by_cases h : X k = .order b
    · simp [h, Y_order_of X k b h]; omega
    · simp only [h, ite_false]; split_ifs <;> omega

lemma count_map_order_Y_le (X : Seq) (l : List ℤ) (b : Burger) :
    (l.map (Y X)).count (.order b) ≤ (l.map X).count (.order b) + (l.map X).count .flex := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    by_cases h : Y X k = .order b
    · rcases X_of_Y_order X k b h with h' | h' <;> simp [h, h'] <;> omega
    · simp only [h, ite_false]; split_ifs <;> omega

/-- `X(a,b)` and `Y(a,b)` have the same number of burgers of each type. -/
theorem cB_window_Y (X : Seq) (a c : ℤ) (b : Burger) :
    cB (window X a c) b = cB (reduce (segment (Y X) a c)) b := by
  rw [← toWord_count_burger, ← toWord_count_burger, window_toWord_eq_unmatched,
    reduce_segment_Y]
  simp only [List.count_append, count_map_burger]

theorem cO_window_le_Y (X : Seq) (a c : ℤ) (b : Burger) :
    cO (window X a c) b ≤ cO (reduce (segment (Y X) a c)) b := by
  rw [← toWord_count_order, ← toWord_count_order, window_toWord_eq_unmatched,
    reduce_segment_Y]
  simp only [List.count_append]
  exact add_le_add (count_map_order_le _ _ _) (count_map_order_le _ _ _)

theorem cO_Y_le_window (X : Seq) (a c : ℤ) (b : Burger) :
    cO (reduce (segment (Y X) a c)) b ≤ cO (window X a c) b + cF (window X a c) := by
  rw [← toWord_count_order, ← toWord_count_order, ← toWord_count_flex,
    window_toWord_eq_unmatched, reduce_segment_Y]
  simp only [List.count_append]
  refine le_trans (add_le_add (count_map_order_Y_le X _ b) (count_map_order_Y_le X _ b)) ?_
  omega

end XA
end GMS
