import GMSConeTimes.MapThm
import SheffieldHamburger.Proofs.Maps

/-!
# Intrinsic FK-loop objects of a combinatorial map

These definitions are stated for an arbitrary combinatorial map `M : Sheffield.CombMap D`
(`σ` = rotation around vertices, `α` = edge involution) with an edge set `T` (a set of darts,
closed under `α`) — the FK configuration `S` of the paper. They make no reference to words.

* **Corners / Q-edges and triangles.** Each dart `d` is one corner of `M`, i.e. one edge of the
  quadrangulation `Q(M)` (Sheffield's `CombMap.quad` joins the vertex of `d` to the face of the
  corner between `d` and `σ d`). Each quadrilateral of `Q(M)` (= edge `{d, α d}` of `M`) is cut by
  its `S`-diagonal (if `d ∈ T`) or its `S*`-diagonal (if not) into two triangles of the
  triangulation `𝒯 = Q ∪ S ∪ S*`. The triangle `t(d)` has the two Q-edges `d` and `mTour d`, and
  the triangle across its diagonal is `t(α d)`.
* **The FK loop permutation** `mTour d = σ (α_T d)` (Sheffield's `CombMap.tour`, for a `Set`
  edge set so that infinite maps are allowed). Its cycles are the FK loops: the loops separating
  the clusters of `T` from the clusters of the dual edge set (Sheffield l.826, `numLoops`).
* **Complement of a loop `L`:** the graph on the triangles off `L`, adjacent through a shared
  Q-edge (`d — mTour d`) or a shared diagonal (`d — α d`).
* **Which components count as "bounded"** is a parameter `Bd : Set D → Prop`:
  - for an infinite map, `Bd = Set.Finite` (disconnected from `∞`);
  - for a finite rooted map with root dart `r`, `Bd U = r ∉ U` (disconnected from the root).
* `mBdryLen`, `mPrimal`, `mSurrPrimal`, `mMinf`, `mMins` mirror `Len(∂U)`, primal component,
  "surrounds a primal cluster", `M^∞`, `M^in`.
-/

open Sheffield Set

noncomputable section

namespace GMS
namespace MapLink

open scoped Classical

variable {D : Type*} (M : CombMap D) (T : Set D)

/-- The FK loop permutation (tour) of `(M, T)`: cross the edge if it is in `T`, then rotate. -/
def mTour (d : D) : D := M.σ (if d ∈ T then M.α d else d)

/-- The forward orbit of `d` under the tour. -/
def mOrbit (d : D) : Set D := {d' | ∃ n : ℕ, (mTour M T)^[n] d = d'}

/-- An FK loop: a finite tour orbit. -/
def IsMLoop (L : Set D) : Prop := ∃ d, L = mOrbit M T d ∧ L.Finite

/-- Adjacency of triangles off the loop `L`: through a shared Q-edge or a shared diagonal. -/
def tAdj (L : Set D) (d d' : D) : Prop :=
  d ∉ L ∧ d' ∉ L ∧ (d' = mTour M T d ∨ d' = M.α d)

/-- The complementary connected component of `d ∉ L`. -/
def mComp (L : Set D) (d : D) : Set D := {d' | Relation.EqvGen (tAdj M T L) d d'}

/-- `U` is a bounded complementary connected component of `L` (for the notion `Bd`). -/
def IsMBdd (Bd : Set D → Prop) (L U : Set D) : Prop := ∃ d ∉ L, U = mComp M T L d ∧ Bd U

/-- `Len(∂U)`: the diagonals shared by `U` and `L`. -/
def mBdryLen (L U : Set D) : ℕ := {d ∈ U | M.α d ∈ L}.ncard

/-- `U` is a primal component: its boundary diagonals are edges of `T`. -/
def mPrimal (L U : Set D) : Prop := ∀ d ∈ U, M.α d ∈ L → d ∈ T

/-- `L` surrounds a primal cluster: its unbounded side touches `L` through a dual diagonal. -/
def mSurrPrimal (Bd : Set D → Prop) (L : Set D) : Prop :=
  ∃ d ∉ L, ¬ Bd (mComp M T L d) ∧ M.α d ∈ L ∧ d ∉ T

/-- `M^∞(L)`: `L` and the triangles cut off by `L`. -/
def mMinf (Bd : Set D → Prop) (L : Set D) : Set D := L ∪ {d | d ∉ L ∧ Bd (mComp M T L d)}

/-- `M^in(L)`: `M^∞(L)` minus the bounded components of the type opposite to the cluster
surrounded by `L`. -/
def mMins (Bd : Set D → Prop) (L : Set D) : Set D :=
  mMinf M T Bd L \ {d | d ∉ L ∧ Bd (mComp M T L d) ∧
    (mPrimal M T L (mComp M T L d) ↔ ¬ mSurrPrimal M T Bd L)}

/-- "Bounded" in a finite map rooted at `r`: disconnected from the root. -/
def rootBd (r : D) (U : Set D) : Prop := r ∉ U

lemma gmsl_mTour_coe [Fintype D] [DecidableEq D] (T : Finset D) (d : D) :
    mTour M (↑T : Set D) d = M.tour T d := by
  unfold mTour CombMap.tour
  simp only [Finset.mem_coe]

end MapLink
end GMS
