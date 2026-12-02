import GMSConeTimes.LoopThm

/-!
# §2 Layer B: the infinite-volume FK planar map encoded by a word

Sheffield's bijection (§2.1) read in the direction word → map. Everything is indexed by `ℤ`.
* **Q-edges** are `k ∈ ℤ` (`λ(k) = k`).
* **True triangles.** `t(k)` has the Q-edges `k` and `π(k)`. It lies in the quadrilateral of the
  symbol `k + 1`, and its partner across the diagonal of that quadrilateral is
  `t(partner k)`, `partner k = mate(k + 1) − 1`.
* **Quadrilaterals** are the matched pairs `(m, o)`, indexed by the burger `m`.
  - The diagonal of the quadrilateral of the burger `q` is in `S` iff the quadrilateral is
    `(H, not F)` or `(C, F)` (`InS`).
  - `F`-quadrilaterals carry a fictional edge, so their true diagonal is the other one.
* **The loop permutation** (`loopNext`): `π(k) = k + 1`, except at a fictional quadrilateral
  `(m, o)`, where `π(m − 1) = o` and `π(o − 1) = m`. These are the true triangles
  `{λ(m−1), λ(o)}` and `{λ(o−1), λ(m)}` of the quadrilateral with its fictional edge undone.
* **FK loops** (`IsLoop`) are the finite forward orbits of `π`.
* **The complement of a loop `ℓ`** (`cAdj`): the graph on `ℤ ∖ ℓ` in which true triangles off `ℓ`
  are adjacent through a shared Q-edge (`k — π k`) or a shared diagonal (`k — partner k`).
  - The bounded complementary components are its finite components (`IsBddComp`).
  - `Area(U) = #U`.
  - `Len(∂U)` is the number of diagonals shared with `ℓ` (`bdryLen`).
* **Cluster types.**
  - A component is primal if its boundary diagonals are in `S`.
  - `ℓ` surrounds a primal cluster (`SurrPrimal`) if its unbounded complementary component
    touches it through a diagonal not in `S`.
* **The sets of the theorem.**
  - `M^∞(ℓ) = ℓ ∪` the bounded components.
  - `M^in(ℓ)` is `M^∞(ℓ)` minus the bounded components of the type opposite to the cluster
    surrounded by `ℓ`.
  - `ℓ` surrounds the root edge iff `0 ∈ M^in(ℓ)`.
* **Indexing.** The loops surrounding the root are indexed in nesting order, by their greatest
  Q-edge (`loopSeq`). Their bounded components are indexed by decreasing area, with ties broken
  by the greatest Q-edge (`compSeq`).

FAITHFULNESS: "complementary connected component" is formalized literally, as a connected
component of the complement of the loop's triangles. The paper's Definition `def-fk-component`
describes these components through maximal simple cycles, and its
Lemma `prop-discrete-components` says the two descriptions agree. "Surround" is the interior
`M^in`, as in the definition of `M^{in}` in §1.3. The tie-breaking of components of equal area,
left arbitrary in the paper, is by the greatest Q-edge.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable (X : Seq)

/-- The match of `k` (junk value `k`). -/
def mate (k : ℤ) : ℤ := (phi X k).getD k

/-- `k` is the burger of a fictional quadrilateral (its order is an `F`). -/
def FictB (k : ℤ) : Prop := (∃ b, X k = .burger b) ∧ X (mate X k) = .flex

/-- The loop permutation `π` on Q-edges. -/
def loopNext (k : ℤ) : ℤ :=
  if X (k + 1) = .flex ∨ FictB X (k + 1) then mate X (k + 1) else k + 1

/-- The inverse of `π`. -/
def loopPrev (k : ℤ) : ℤ :=
  if X k = .flex ∨ FictB X k then mate X k - 1 else k - 1

/-- The partner of the triangle `t(k)` across the diagonal of its quadrilateral. -/
def partner (k : ℤ) : ℤ := mate X (k + 1) - 1

/-- The burger of the quadrilateral containing the triangle `t(k)`. -/
def quadB (k : ℤ) : ℤ := if ∃ b, X (k + 1) = .burger b then k + 1 else mate X (k + 1)

/-- The true diagonal of the quadrilateral of the burger `q` is an edge of `S`. -/
def InS (q : ℤ) : Prop :=
  (btype X q = .H ∧ X (mate X q) ≠ .flex) ∨ (btype X q = .C ∧ X (mate X q) = .flex)

/-- `k'` is reached from `k` by iterating `π`. -/
def Reach (k k' : ℤ) : Prop := ∃ n : ℕ, (loopNext X)^[n] k = k'

/-- The forward orbit of `k`. -/
def orbit (k : ℤ) : Set ℤ := {k' | Reach X k k'}

/-- An FK loop: a finite orbit of `π`, as a set of Q-edges. -/
def IsLoop (ℓ : Set ℤ) : Prop := ∃ k, ℓ = orbit X k ∧ ℓ.Finite

/-- Adjacency of true triangles off the loop `ℓ`. -/
def cAdj (ℓ : Set ℤ) (k k' : ℤ) : Prop :=
  k ∉ ℓ ∧ k' ∉ ℓ ∧ (k' = loopNext X k ∨ k' = partner X k)

/-- The complementary connected component of `k ∉ ℓ`. -/
def comp (ℓ : Set ℤ) (k : ℤ) : Set ℤ := {k' | Relation.EqvGen (cAdj X ℓ) k k'}

/-- `U` is a bounded complementary connected component of `ℓ`. -/
def IsBddComp (ℓ U : Set ℤ) : Prop := ∃ k ∉ ℓ, U = comp X ℓ k ∧ U.Finite

/-- The boundary length `Len(∂U)`: the diagonals shared by `U` and `ℓ`. -/
def bdryLen (ℓ U : Set ℤ) : ℕ := {k ∈ U | partner X k ∈ ℓ}.ncard

/-- `U` is a primal component: its boundary diagonals are edges of `S`. -/
def IsPrimalComp (ℓ U : Set ℤ) : Prop := ∀ k ∈ U, partner X k ∈ ℓ → InS X (quadB X k)

/-- `ℓ` surrounds a primal cluster: its unbounded complementary component touches `ℓ` through a
diagonal that is not in `S`. -/
def SurrPrimal (ℓ : Set ℤ) : Prop :=
  ∃ k ∉ ℓ, (comp X ℓ k).Infinite ∧ partner X k ∈ ℓ ∧ ¬ InS X (quadB X k)

/-- `M^∞(ℓ)`: `ℓ` and the Q-edges disconnected from `∞` by `ℓ`. -/
def Minf (ℓ : Set ℤ) : Set ℤ := ℓ ∪ {k | k ∉ ℓ ∧ (comp X ℓ k).Finite}

/-- `M^in(ℓ)`: `M^∞(ℓ)` minus the bounded components of the type opposite to the surrounded
cluster. -/
def Mins (ℓ : Set ℤ) : Set ℤ :=
  Minf X ℓ \ {k | k ∉ ℓ ∧ (comp X ℓ k).Finite ∧
    (IsPrimalComp X ℓ (comp X ℓ k) ↔ ¬ SurrPrimal X ℓ)}

/-- The greatest Q-edges of the loops surrounding the root edge `0`. -/
def surrMax : Set ℕ :=
  {K | (orbit X K).Finite ∧ IsGreatest (orbit X K) K ∧ (0 : ℤ) ∈ Mins X (orbit X K)}

/-- `ℓ_j`: the `j`-th loop surrounding the root edge (from `0`, in nesting order). -/
def loopSeq (j : ℤ) : Set ℤ :=
  orbit X (if 0 ≤ j then (Nat.nth (· ∈ surrMax X) j.toNat : ℤ) else 0)

/-- The `k`-th bounded complementary component of `ℓ` (from `0`), in decreasing order of area,
ties broken by the greatest Q-edge (junk value `∅`). -/
def compSeq (ℓ : Set ℤ) (k : ℕ) : Set ℤ :=
  if h : ∃ U, IsBddComp X ℓ U ∧
      {U' | IsBddComp X ℓ U' ∧ toLex (U.ncard, sSup U) < toLex (U'.ncard, sSup U')}.ncard = k
  then h.choose else ∅

end FK
end GMS
