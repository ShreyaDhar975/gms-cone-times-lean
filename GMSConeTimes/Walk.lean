import SheffieldHamburger.All

/-!
# The walk `D = (d, d*)`, the rescaled paths `Zⁿ`, and Theorem `prop-burger-limit`

Paper (GMS, §1.2, Notation `def-theta-count`, eq. `eqn-Z^n-def`):
`d(x) = 𝒩_H(x) − 𝒩_h(x)`, `d*(x) = 𝒩_C(x) − 𝒩_c(x)`, `d(n) = d(Y(1,n))`, `d(−n) = −d(Y(−n+1,0))`
(similarly `d*`), extended by linear interpolation; `Zⁿ(t) = n^{-1/2} (d(nt), d*(nt))`.

In terms of Sheffield's walks `𝒞` (`Cwalk`, net burger count) and `𝒟` (`Dwalk`, discrepancy):
`d = (𝒞 + 𝒟)/2` and `d* = (𝒞 − 𝒟)/2` (on the full-measure event that `Y` has no `F`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GMS

/-- The change of coordinates `(𝒟, 𝒞) ↦ (d, d*) = ((𝒞 + 𝒟)/2, (𝒞 − 𝒟)/2)`. -/
def Lmap (a : ℝ × ℝ) : ℝ × ℝ := ((a.2 + a.1) / 2, (a.2 - a.1) / 2)

lemma continuous_Lmap : Continuous Lmap := by unfold Lmap; fun_prop

/-- `Lmap` as a continuous map. -/
def LmapC : C(ℝ × ℝ, ℝ × ℝ) := ⟨Lmap, continuous_Lmap⟩

lemma Lmap_smul (c : ℝ) (a : ℝ × ℝ) : Lmap (c • a) = c • Lmap a := by
  simp only [Lmap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  ext <;> ring

lemma Lmap_add (a b : ℝ × ℝ) : Lmap (a + b) = Lmap a + Lmap b := by
  simp only [Lmap, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> ring

/-- `d(n)` (Notation `def-theta-count`): two-sided sums of `𝒩_H − 𝒩_h` along `Y`.

FAITHFULNESS NOTE: the paper defines `d(n) = d(Y(1,n))` on the *reduced* word. Reduction cancels
`H` against `h` (preserving `𝒩_H − 𝒩_h`) and `C` against `c` (not affecting it); `Y` contains no
`F` almost surely (`Sheffield.allmatched`), so this agrees with the sum of `hVal` along `Y`,
which is what we use. -/
def dWalk (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).hVal) n

/-- `d*(n)` (Notation `def-theta-count`): two-sided sums of `𝒩_C − 𝒩_c` along `Y`. -/
def dStarWalk (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).cVal) n

/-- `D(n) = (d(n), d*(n))` at integer times (eq. `eqn-discrete-paths`). -/
def Dint (X : Seq) (n : ℤ) : ℝ × ℝ := ((dWalk X n : ℝ), (dStarWalk X n : ℝ))

lemma two_hVal (s : Sym) (h : s ≠ .flex) : 2 * s.hVal = s.cnt + s.disc := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp_all [Sym.hVal, Sym.cnt, Sym.disc]

lemma two_cVal (s : Sym) (h : s ≠ .flex) : 2 * s.cVal = s.cnt - s.disc := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp_all [Sym.cVal, Sym.cnt, Sym.disc]

lemma walk_add (f g : ℤ → ℤ) (n : ℤ) : walk (fun k => f k + g k) n = walk f n + walk g n := by
  unfold walk; split_ifs <;> simp [Finset.sum_add_distrib]; ring

lemma walk_sub (f g : ℤ → ℤ) (n : ℤ) : walk (fun k => f k - g k) n = walk f n - walk g n := by
  unfold walk; split_ifs <;> simp [Finset.sum_sub_distrib] <;> ring

lemma walk_two_mul (f : ℤ → ℤ) (n : ℤ) : walk (fun k => 2 * f k) n = 2 * walk f n := by
  unfold walk; split_ifs <;> simp [← Finset.mul_sum]

/-- On the event that `Y` has no `F`, `D = Lmap ∘ (𝒟, 𝒞)`. -/
lemma Dint_eq_Lmap (X : Seq) (h : ∀ k, Y X k ≠ .flex) (n : ℤ) :
    Dint X n = Lmap (Aint X n) := by
  have h1 : 2 * dWalk X n = Cwalk X n + Dwalk X n := by
    unfold dWalk Cwalk Dwalk
    rw [← walk_two_mul, ← walk_add]
    congr 1; funext k; exact two_hVal _ (h k)
  have h2 : 2 * dStarWalk X n = Cwalk X n - Dwalk X n := by
    unfold dStarWalk Cwalk Dwalk
    rw [← walk_two_mul, ← walk_sub]
    congr 1; funext k; exact two_cVal _ (h k)
  have h1' : (2 : ℝ) * dWalk X n = Cwalk X n + Dwalk X n := by exact_mod_cast h1
  have h2' : (2 : ℝ) * dStarWalk X n = Cwalk X n - Dwalk X n := by exact_mod_cast h2
  simp only [Dint, Lmap, Aint, Prod.mk.injEq]
  constructor <;> linarith

lemma Lmap_linInterp (a : ℤ → ℝ × ℝ) (t : ℝ) :
    Lmap (linInterp a t) = linInterp (fun k => Lmap (a k)) t := by
  simp only [linInterp, Lmap_add, Lmap_smul]

/-- The rescaled path `Zⁿ` on `[−T, T]` (eq. `eqn-Z^n-def`), as an element of
`C([−T,T], ℝ²)`. It is built from Sheffield's `rescaledPath` with `ε = n^{-1/2}`; its values are
identified with the paper's formula in `ZnPath_apply`. -/
def ZnPath (n : ℕ) (X : Seq) (T : ℝ) : C(Set.Icc (-T) T, ℝ × ℝ) :=
  LmapC.comp (rescaledPath X (√(n : ℝ))⁻¹ T)

/-- `Zⁿ(t) = n^{-1/2} D(nt)` with `D` the linear interpolation of `(d, d*)`
(eqs. `eqn-discrete-paths`, `eqn-Z^n-def`), on the full-measure event that `Y` has no `F`. -/
theorem ZnPath_apply (n : ℕ) (hn : 1 ≤ n) (X : Seq) (h : ∀ k, Y X k ≠ .flex) (T : ℝ)
    (t : Set.Icc (-T) T) :
    ZnPath n X T t = (√(n : ℝ))⁻¹ • linInterp (Dint X) (n * t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hn0)
  simp only [ZnPath, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [rescaledPath_apply X hs, Lmap_smul, Apath, Lmap_linInterp]
  have hsq : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn0.le]
  rw [hsq, div_inv_eq_mul, mul_comm]
  congr 2
  funext k
  exact (Dint_eq_Lmap X h k).symm

/-- The limit path `Z = (U, V)` on `[−T, T]` (eq. `eqn-bm-cov`): the image under `Lmap` of
Sheffield's limit `(B¹_{αt}, B²_t)` (two-sided, built from four independent standard Brownian
motions). Its covariance structure is identified in `Zlimit_cov` (to be proved). -/
def Zlimit {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (T : ℝ) (ω : Ω') :
    C(Set.Icc (-T) T, ℝ × ℝ) :=
  LmapC.comp (bmLimitPath B (alpha p) T ω)

lemma tendsto_inv_sqrt_nhdsWithin :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)

/-- **Theorem `prop-burger-limit`** (Sheffield): `Zⁿ → Z` in law, in the topology of uniform
convergence on `[−T, T]`.

FAITHFULNESS NOTE: as in `Sheffield.brownianlimit`, convergence in law in `C([−T,T], ℝ²)` is
convergence of `E[F(Zⁿ)]` for every bounded continuous `F`, and `Z` is realized from four
independent standard Brownian motions. The statement on every compact interval `[−T, T]` is
equivalent to the paper's "uniformly on compacts" (Sheffield's `brownianlimitGlobal_iff_restrict`).
The statement holds for every `p ∈ [0, 1]`; the paper uses it for `p ∈ (0, 1/2)`, where `Z` has
the covariances of eq. `eqn-bm-cov`. -/
theorem burger_limit (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ X, F (ZnPath n X T) ∂(mu p)) atTop
      (𝓝 (∫ ω, F (Zlimit B p T ω) ∂P')) := by
  let G : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ :=
    F.compContinuous ⟨fun x => LmapC.comp x, ContinuousMap.continuous_postcomp LmapC⟩
  have h := (Sheffield.brownianlimit p T hT P' B hB hind G).2
  exact h.comp tendsto_inv_sqrt_nhdsWithin

end GMS
