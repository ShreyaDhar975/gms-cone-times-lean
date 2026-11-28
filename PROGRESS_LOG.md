# Progress log: formalization of Gwynne–Mao–Sun, arXiv:1502.00546

See `blueprint.md` for the plan and dependency graph. Constraint: stay under 90% of the weekly
Claude usage limit; check usage during long runs and pause with the work resumable.

## 2026-11-27 (run 1, Stage A started)
Set-up:
* Lean project `GMSConeTimes` (Lean 4.36.0, Mathlib v4.36.0), depending on the Sheffield
  formalization via a local path (`../sheffield-hamburger-lean/SheffieldHamburger`). Switch the
  lakefile to the git form once that repo is public.
* Paper source: `source/arxiv/x/*.tex` (v3).
* Mathlib check: no Skorokhod representation theorem, no regular variation. Both are needed.

Proved (no `sorry`):
* `GMSConeTimes/Exponents.lean`: `coneMu_pOfKappa`: μ = κ/8, μ' = κ/(4(κ−2)) under the p ↔ κ relation
  (eqs. `eqn-cone-exponent`, `eqn-p-kappa`), via Sheffield's `dms_parameters`.
* `GMSConeTimes/Words.lean`: `reverse_length` (Lemma `prop-reverse-length`), deterministically for every
  word, via `length_reduce_le : |𝓡(v)| ≤ |𝓡(uv)| + |𝓡(u)|`.
* `GMSConeTimes/Walk.lean`: d, d*, D, Zⁿ; `ZnPath_apply` (Zⁿ(t) = n^{-1/2} D(nt) a.s.);
  `burger_limit` (Theorem `prop-burger-limit`) from Sheffield's T1.
* `GMSConeTimes/ConeTime.lean`: definitions of weak/strict/left/right/maximal π/2-cone times, v_Z, u_Z;
  `isConeTime_of_tendsto` (first assertion of Lemma `prop-cone-conv`, weak form).

Findings:
* **Lemma `prop-cone-conv` (u_Z convergence) has a gap.** The last step of the proof derives
  u = u_Z(t) from "U(s) ≥ U(t) on [u, t]", which only gives u_Z(t) ≤ u. The reverse needs U to
  go strictly below U(t) just before u, which the limit only gives as U ≤ U(t). It is not clear
  that hypotheses 1–3 exclude a path that touches the level U(t) at some u > u_Z(t) without
  crossing (then a small dip in Zⁿ near u would give u_{Zⁿ}(t) → u ≠ u_Z(t)); no counterexample
  satisfying 1–3 has been constructed, so this is a gap in the proof, not a confirmed false
  statement. Brownian motion a.s. has no such touching, so `thm-cone-limit` is unaffected. Plan: add the
  hypothesis "Z has no local extremum of a coordinate at the level of a cone time without
  crossing" (true a.s. for Z) and prove it for Z.

### Run 1, continued (same day)
Proved (no `sorry`):
* `GMSConeTimes/CorrBM.lean`: `Zlimit_cov`: the limit `Z` has the covariances of eq. `eqn-bm-cov`
  (Var U = Var V = (1−p)/2·|t|, Cov = p/2·|t|) for p ≤ 1/2.
* `GMSConeTimes/Renewal.lean`: `renewal_relation` (Lemma `prop-renewal-relation`), via the
  shift/independence argument (no strong Markov property needed).
* `GMSConeTimes/RenewalFew.lean`: `few_renewal` (Lemma `prop-few-renewal` under hypothesis
  `eqn-few-renewal-lower`, the form used for Lemma `prop-few-F`), by a direct argument
  P(M_n ≥ m) ≤ P(Y ≤ n)^m (no moment bounds needed).
* `GMSConeTimes/ConeTime.lean`: `vZ_tendsto` (Lemma `prop-cone-conv`: v_{Zⁿ}(t_n) → v_Z(t) and
  eventual equality of directions). Hypothesis 1 is used in the weaker form "strictly inside the
  cone on (v_Z(s), s)"; hypothesis 2 is only needed for the direction claim; only the U half of
  hypothesis 3 is used.

More findings:
* (Retracted.) An earlier note here claimed the upper-bound form (`eqn-few-renewal-upper`) of
  Lemma `prop-few-renewal` fails for α > 1. It does not: for α > 1 the hypothesis is unsatisfiable,
  since Σ_i P(E_i) = E[#renewals] = ∞ while Σ_i i^{−α+o(1)} < ∞. Not an error in the paper.
* Lemma `prop-renewal-moment` is not needed for the tail form of `prop-few-renewal` (direct proof).

* `GMSConeTimes/ConeTime.lean`: `uZ_tendsto_left` (the u_Z assertion of Lemma `prop-cone-conv`, left
  cone times) under the extra non-degeneracy hypothesis (H4), with `uZ_eq_sSup_belowU`
  (u_Z(t) = sup{s < t : U(s) < U(t)} for left cone times).

Next: right-cone-time case of `uZ_tendsto` (by swapping coordinates); prove H1–H4 hold a.s. for
the correlated Brownian motion (needs Stage C); discrete observation l.169; then Stage C (Shimura:
Brownian motion in a cone), the main missing infrastructure.

### Run 1, Stage C started
* Mathlib survey (v4.36): basic Brownian motion API, discrete/countable-range optional sampling,
  harmonic functions; no strong Markov property, continuous-time optional stopping, Itô calculus,
  or Bessel functions. Stage C design written into `blueprint.md` (§2b).
* `GMSConeTimes/Whitening.lean` (C1): `Amap_whitens` (A Σ Aᵀ = I), `Amap_basis_args` (A maps the
  quadrant's edges to arguments 0 and π − arctan(√(1−2p)/p), the cone `F_p`).
* `GMSConeTimes/ConeHarmonic.lean` (C3a): h(z) = Im(z^{π/θ}) is harmonic on the slit plane
  (`coneHarm_harmonicAt`), positive on the cone, zero on its edges, and `h(cz) = c^{π/θ} h(z)`.

Next (C3b, the hard core): martingale property of h(W_{t∧τ}) for planar BM killed at the cone exit,
without continuous-time optional stopping in Mathlib. Strategy options recorded for the user:
build it now (blocks §3–§6), or state Shimura's results as explicit `Imported` hypotheses (as was
done for Zaitsev's Lemmas 2.14/2.15), formalize §3–§6 conditionally, and discharge them later.
