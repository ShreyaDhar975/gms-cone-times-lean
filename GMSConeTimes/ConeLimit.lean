import GMSConeTimes.ConeLimit2c

/-!
# **Theorem `thm-cone-limit`**

Conditional on the imports of `thm-no-burger-conv` and on `Imported.ConeTimeExists`,
`Imported.SheffieldCoupling`, `Imported.Recouple` (Skorokhod's theorem with resampling),
`Imported.ConeRegular` and `Imported.MaximalRegular` (a.s. path properties of the correlated
Brownian motion). With `𝒬 = ℚ`: there is a coupling of the words `Xⁿ` (law `μ_p`) with the
Brownian motion `Z` such that a.s.
1. `Zⁿ → Z` uniformly on compacts;
2. for rational `α < a < β` and the maximal `π/2`-cone time `t` of `Z` in `(α, β)` with
   `a ∈ [v_Z(t), t]`, `tₙ → t` (`tₙ = n⁻¹·` the maximal flexible order time in `n(α,β)` whose
   excursion contains `an`, or `n⁻¹⌊an⌋`);
3. `τₙ^{a,r} → τ^{a,r}` for rational `a` and rational `r > 0`;
4. for `F`-times `i_k` of `X^{n_k}` with `i_k/n_k → t` and `liminf (i_k − φ(i_k))/n_k > 0`, `t` is a
   `π/2`-cone time, `φ(i_k)/n_k → v_Z(t)`, the directions agree eventually, and
   `u_{Z^{n_k}}((i_k − 1)/n_k) → u_Z(t)` (see `cone_limit_4` for the form of the last statement).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace GMS
namespace PS

open XA FS KR Sheffield.Proved.IS

/-- **Theorem `thm-cone-limit`** (conditional on the imported results). -/
theorem thm_cone_limit (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (CTE : Imported.ConeTimeExists)
    (SC : Imported.SheffieldCoupling) (RC : Imported.Recouple) (CR : Imported.ConeRegular)
    (MR : Imported.MaximalRegular) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : Coupling p, ∀ᵐ ω ∂C.P,
      -- (1)
      TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (ZB C.B p ω) atTop ∧
      -- (2)
      (∀ α a β : ℚ, α < a → a < β → ∀ t,
        IsMaximalConeTime (ZB C.B p ω) (Ioo (α : ℝ) β) t → (a : ℝ) ∈ Icc (vZ (ZB C.B p ω) t) t →
        Tendsto (fun n => tMax n (C.Xs n ω) α β a) atTop (𝓝 t)) ∧
      -- (3)
      (∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
        tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε) ∧
      -- (4)
      (∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk →
        (∀ k, C.Xs (nk k) ω (ik k) = .flex) → (∀ k, IsMatch (C.Xs (nk k) ω) (mk k) (ik k)) →
        Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
        (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
        IsConeTime (ZB C.B p ω) t ∧
        Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (ZB C.B p ω) t)) ∧
        (IsLeftConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
          IsLeftConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        (IsRightConeTime (ZB C.B p ω) t → ∀ᶠ k in atTop,
          IsRightConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        Tendsto (fun k => uZ (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k))
          atTop (𝓝 (uZ (ZB C.B p ω) t))) := by
  obtain ⟨C, hC⟩ := cone_limit_13 Shi Shi2 Sup NotMin MU MC ML CTE SC RC p hp0 hp
  have h3 : ∀ᵐ ω ∂C.P, ∀ a r : ℚ, 0 < r → ∀ ε > 0, ∀ᶠ n in atTop,
      tauClose n (C.Xs n ω) a r (tauZ (ZB C.B p ω) a r) ε := by
    filter_upwards [hC] with ω hω using hω.2
  refine ⟨C, ?_⟩
  filter_upwards [hC, cone_limit_2 hp0 hp CR MR C h3, cone_limit_4 hp0 hp CR C] with ω h13 h2 h4
  exact ⟨h13.1, h2, h13.2, h4⟩

end PS
end GMS
