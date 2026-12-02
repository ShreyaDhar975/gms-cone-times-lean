import GMSConeTimes.ConeLimit

/-!
# §2: the objects of `thm-loop-limit`, read off from the word (Layer A)

Every discrete object of Theorem `thm-loop-limit` is defined here directly from the bi-infinite
word `X`, through the characterizations of Lemmas `prop-cone-loops-discrete`,
`prop-discrete-inner`, `prop-discrete-outer`, `prop-extra-bubbles-discrete` and
`prop-discrete-components`. Layer B (the planar map) identifies them with the map objects.

Discrete objects:
* `mOf X i = φ(i)` for an order `i`;
* `RootD X`, the root chain: the `F`-times `i` with `φ(i) ≤ 0 ≤ i`;
* `fdir X i`, the type of the burger matched to `i` (`C` for `𝓘^L`, `H` for `𝓘^R`);
* the switch times `ιⱼ = iotaD X j`: chain elements whose successor in the chain has the
  opposite direction (the last element of a run). Also `θⱼ = thetaD X j`, the successor of `ιⱼ`,
  and `θ̃ⱼ = φ(θⱼ)`;
* `IsMaxD X a b i`: `i` is a maximal `F`-time in `(a, b)`;
* `phiStar X i = φ_*(i)`: the match of the rightmost order of `X(φ(i), i)`;
* `Iset X j` and `ThetaSet X j`, the sets `Iⱼ` and `Θⱼ`;
* areas and lengths, `areaD`, `lenD`, `areaInf`, `areaIn`.

Continuum objects:
* `RootC Z`: cone times `t` with `v(t) < 0 < t`;
* `IsStart Z σ`: `σ` is one of the paper's `σⱼ`;
* `predC Z σ = τ`, the largest root cone time before `σ`;
* `SigmaC Z σ` (`Σⱼ`), `TC Z σ` (`Tⱼ`), `SigmaIn Z σ` (`Σⱼ^in`).

FAITHFULNESS.
* `Σⱼ` and `Tⱼ` use the open interval `(v(σⱼ), σⱼ)`, as in §2.4. With the closed interval of
  §1.3, `σⱼ` itself would be the only maximal cone time.
* `Σⱼ^in` takes the elements in the direction *opposite* to `σⱼ`, i.e. the direction of `τⱼ` and
  `ιⱼ`. By Lemma `prop-discrete-components` and the formula for `M^{in}` in the proof of the
  theorem, these are the components in the interior of `ℓⱼ`. The paper's §1.3 says "same direction
  as `σⱼ`", which contradicts both.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal Classical

noncomputable section

namespace GMS
namespace LP

open PS XA

/-! ### Discrete objects -/

/-- `φ(i)` for an order `i` (junk value `i` if `i` is not matched to an earlier burger). -/
def mOf (X : Seq) (i : ℤ) : ℤ := if h : ∃ m, IsMatch X m i then h.choose else i

lemma mOf_eq {X : Seq} {m i : ℤ} (h : IsMatch X m i) : mOf X i = m := by
  have hex : ∃ m, IsMatch X m i := ⟨m, h⟩
  simp only [mOf, dif_pos hex]
  exact Sheffield.Proved.AM.isMatch_inj X hex.choose_spec h

/-- `i` is an `F`-time (a flexible order matched to an earlier burger). -/
def IsFT (X : Seq) (i : ℤ) : Prop := X i = .flex ∧ ∃ m, IsMatch X m i

lemma IsFT.match {X : Seq} {i : ℤ} (h : IsFT X i) : IsMatch X (mOf X i) i := by
  obtain ⟨-, m, hm⟩ := h; rw [mOf_eq hm]; exact hm

lemma IsFT.ft {X : Seq} {i : ℤ} (h : IsFT X i) : FT X (mOf X i) i := ⟨h.1, h.match⟩

lemma IsFT.lt {X : Seq} {i : ℤ} (h : IsFT X i) : mOf X i < i := h.match.1

/-- The type of the burger at `m` (junk value `H`). -/
def btype (X : Seq) (m : ℤ) : Burger :=
  match X m with
  | .burger b => b
  | _ => .H

lemma btype_eq {X : Seq} {m : ℤ} {b : Burger} (h : X m = .burger b) : btype X m = b := by
  simp only [btype, h]

/-- The direction of the `F`-time `i`: the type of the burger it consumes. `C` corresponds to
`𝓘^L` and `H` to `𝓘^R`. -/
def fdir (X : Seq) (i : ℤ) : Burger := btype X (mOf X i)

/-- The root chain: `F`-times `i` with `0 ∈ [φ(i), i]`. -/
def RootD (X : Seq) : Set ℤ := {i | IsFT X i ∧ mOf X i ≤ 0 ∧ 0 ≤ i}

/-- `i'` is the successor of `i` in the root chain. -/
def IsNextD (X : Seq) (i i' : ℤ) : Prop :=
  i' ∈ RootD X ∧ i < i' ∧ ∀ k ∈ RootD X, i < k → i' ≤ k

/-- `i` is a switch time: an element of the root chain whose successor has the opposite
direction (the last element of a run). These are the times `ιⱼ`. -/
def IsSwitchD (X : Seq) (i : ℤ) : Prop :=
  i ∈ RootD X ∧ ∃ i', IsNextD X i i' ∧ fdir X i' ≠ fdir X i

/-- The successor of `i` in the root chain (junk value `i`). -/
def nextD (X : Seq) (i : ℤ) : ℤ := if h : ∃ i', IsNextD X i i' then h.choose else i

/-- `ιⱼ`, the `j`-th switch time (counted from `0`; junk value `0` for `j < 0`). -/
def iotaD (X : Seq) (j : ℤ) : ℤ :=
  if 0 ≤ j then (Nat.nth (fun k : ℕ => IsSwitchD X k) j.toNat : ℤ) else 0

/-- `θⱼ`, the successor of `ιⱼ` in the root chain. -/
def thetaD (X : Seq) (j : ℤ) : ℤ := nextD X (iotaD X j)

/-- `θ̃ⱼ = φ(θⱼ)`. -/
def thetaTD (X : Seq) (j : ℤ) : ℤ := mOf X (thetaD X j)

/-- `i` is a maximal `F`-time in `(a, b)`: `[φ(i), i] ⊆ (a, b)` and no `F`-excursion in `(a, b)`
strictly contains it. -/
def IsMaxD (X : Seq) (a b i : ℤ) : Prop :=
  IsFT X i ∧ a < mOf X i ∧ i < b ∧
    ¬ ∃ i', IsFT X i' ∧ a < mOf X i' ∧ i' < b ∧ mOf X i' < mOf X i ∧ i < i'

/-- The orders of `X(φ(i), i)`: indices `k ∈ (φ(i), i)` holding an order matched before
`φ(i)`. -/
def outerOrders (X : Seq) (i : ℤ) : Set ℤ :=
  {k | mOf X i < k ∧ k < i ∧ (∃ m, IsMatch X m k) ∧ mOf X k < mOf X i}

/-- `φ_*(i)`: the match of the rightmost order of `X(φ(i), i)`. The junk value `φ(i)` is used
when there is no such order. -/
def phiStar (X : Seq) (i : ℤ) : ℤ :=
  if h : (outerOrders X i).Nonempty then mOf X (sSup (outerOrders X i)) else mOf X i

/-- The discrete area `i − φ(i)` of the bubble `P(i) = λ([φ(i), i − 1])`. -/
def areaD (X : Seq) (i : ℤ) : ℤ := i - mOf X i

/-- The boundary length `|X(φ(i), i)| + 1` of the bubble `P(i)`. -/
def lenD (X : Seq) (i : ℤ) : ℕ := (window X (mOf X i) i).orders.length + 1

/-- The maximal `F`-times in `(θ̃ⱼ, θⱼ)`, as a finite set. -/
def maxSet (X : Seq) (j : ℤ) : Finset ℤ :=
  (Finset.Ioo (thetaTD X j) (thetaD X j)).filter (fun i => IsMaxD X (thetaTD X j) (thetaD X j) i)

/-- `Iⱼ`, by Lemma `prop-extra-bubbles-discrete`: maximal `F`-times in `(θ̃ⱼ, θⱼ)` in the
direction of `θⱼ` with `φ_*(i) < θ̃ⱼ`. These are the excursions outside `ℓⱼ`. -/
def Iset (X : Seq) (j : ℤ) : Finset ℤ :=
  (maxSet X j).filter (fun i => fdir X i = fdir X (thetaD X j) ∧ phiStar X i < thetaTD X j)

/-- `Θⱼ`, the remaining maximal `F`-times in `(θ̃ⱼ, θⱼ)`. By Lemma `prop-discrete-components`
these are the bounded complementary connected components of `ℓⱼ`. -/
def ThetaSet (X : Seq) (j : ℤ) : Finset ℤ := maxSet X j \ Iset X j

/-- `Area(M_j^∞) = θⱼ − θ̃ⱼ − Σ_{i ∈ Iⱼ} (i − φ(i))`, formula `eqn-outer-area-discrete`. -/
def areaInf (X : Seq) (j : ℤ) : ℤ :=
  thetaD X j - thetaTD X j - ∑ i ∈ Iset X j, areaD X i

/-- `Area(M_j^{in})`: `Area(M_j^∞)` minus the areas of the components of `Θⱼ` in the direction
of `θⱼ` (those outside the cluster surrounded by `ℓⱼ`). -/
def areaIn (X : Seq) (j : ℤ) : ℤ :=
  areaInf X j - ∑ i ∈ (ThetaSet X j).filter (fun i => fdir X i = fdir X (thetaD X j)), areaD X i

/-- The `k`-th element (from `0`) of a finite set `A ⊆ ℤ` in decreasing order of `f`, with ties
broken by decreasing index. The junk value is `0`. -/
def kthD (A : Finset ℤ) (f : ℤ → ℤ) (k : ℕ) : ℤ :=
  if h : ∃ i ∈ A, (A.filter (fun i' => toLex (f i, i) < toLex (f i', i'))).card = k then
    h.choose else 0

/-- `U_{j,k}`: the `k`-th bounded complementary component of `ℓⱼ` (from `0`), in decreasing
order of area. It is encoded by its `F`-time. -/
def compD (X : Seq) (j : ℤ) (k : ℕ) : ℤ := kthD (ThetaSet X j) (areaD X) k

/-! ### Continuum objects -/

/-- Cone times `t` with `v_Z(t) < 0 < t`. -/
def RootC (Z : ℝ → ℝ × ℝ) (t : ℝ) : Prop := IsConeTime Z t ∧ vZ Z t < 0 ∧ 0 < t

/-- `τ` is the largest root cone time before `σ`. -/
def IsPredC (Z : ℝ → ℝ × ℝ) (τ σ : ℝ) : Prop :=
  RootC Z τ ∧ τ < σ ∧ ∀ s, RootC Z s → τ < s → σ ≤ s

/-- `σ` is one of the times `σⱼ`: a root cone time whose predecessor `τ` in the root chain exists
and is in the opposite direction. -/
def IsStart (Z : ℝ → ℝ × ℝ) (σ : ℝ) : Prop :=
  RootC Z σ ∧ ∃ τ, IsPredC Z τ σ ∧ (IsLeftConeTime Z τ ↔ ¬ IsLeftConeTime Z σ)

/-- `τⱼ`, the predecessor of `σⱼ` (junk value `σ`). -/
def predC (Z : ℝ → ℝ × ℝ) (σ : ℝ) : ℝ := if h : ∃ τ, IsPredC Z τ σ then h.choose else σ

/-- `Σⱼ`: maximal cone times in `(v(σ), σ)` with `u(t) ≥ v(σ)`. -/
def SigmaC (Z : ℝ → ℝ × ℝ) (σ : ℝ) : Set ℝ :=
  {t | IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ vZ Z σ ≤ uZ Z t}

/-- `Tⱼ`: maximal cone times in `(v(σ), σ)` with `u(t) < v(σ)`. -/
def TC (Z : ℝ → ℝ × ℝ) (σ : ℝ) : Set ℝ :=
  {t | IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ uZ Z t < vZ Z σ}

/-- `Σⱼ^in`: the elements of `Σⱼ` in the direction opposite to `σⱼ` (see FAITHFULNESS). -/
def SigmaIn (Z : ℝ → ℝ × ℝ) (σ : ℝ) : Set ℝ :=
  {t ∈ SigmaC Z σ | IsLeftConeTime Z t ↔ ¬ IsLeftConeTime Z σ}

/-- The `k`-th element (from `0`) of `A ⊆ ℝ` in decreasing order of `t − v_Z(t)`: the element
with exactly `k` elements of larger length (junk value `0`). -/
def kthC (Z : ℝ → ℝ × ℝ) (A : Set ℝ) (k : ℕ) : ℝ :=
  if h : ∃ t ∈ A, {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.Finite ∧
      {t' ∈ A | t - vZ Z t < t' - vZ Z t'}.ncard = k then h.choose else 0

end LP
end GMS
