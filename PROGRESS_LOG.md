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

### Run 2 (2026-11-28): Shimura imported, Lemma `prop-bm-cone-asymp` (second parts)
Decision (user): state Shimura's results as explicit imported hypotheses first, formalize §3–§6
conditionally, and discharge the imports later.
* `GMSConeTimes/Shimura.lean`:
  * `Imported.Shimura43`: [Shi, Eq. (4.3)] as a `Prop` hypothesis (never an axiom), for every
    cone `K_s = {s|w₁| ≤ w₂}` and interior start point, uniformly over all standard planar BMs.
    Faithfulness notes are in the file: closed vs open cone, uniformity in `W`.
  * `stay_scaling`: Brownian scaling (`IsBrownianReal.smul`) turns [Shi, (4.3)] into the
    `[0,1]`, `δ → 0` form.
  * `Edelta_ae_eq`: in the coordinates `W = (α^{−1/2}B¹(α·), B²)`, `E_δ` is a.s. *exactly*
    `W[0,1] + (0, 2δ^{1/2}) ⊂ K_{√α}`, and `E'_δ` is exactly the same with `K_{−√α}`. No
    neighbourhood sandwich is needed. `isStdPlanarBM_W`: `W` is a standard planar BM.
  * `coneAngle_eq_two_arctan`: arctan(√(1−2p)/p) = 2 arctan √(1−2p), so the openings are
    `π − arctan(√(1−2p)/p)` and `π + arctan(√(1−2p)/p)`, matching μ, μ'.
  * `bm_cone_asymp`, `bm_cone_asymp'`, `bm_cone_asymp_asymp`: Lemma `prop-bm-cone-asymp`, second
    proportionalities of `eqn-bm-cone-asymp` and `eqn-bm-cone-asymp'`: `δ^{−μ}P(E_δ) → c > 0`,
    `P(E_δ) ≍ δ^μ` and the same for `E'_δ` with `μ'`, for small `δ` (forward time `[0,1]`),
    conditional on `Imported.Shimura43`. Axioms: propext, Classical.choice, Quot.sound only.

* `GMSConeTimes/ShimuraMeander.lean`:
  * `Imported.Shimura2`: [Shi, Thm 2] (conditioned law → meander `P̂`, test-function form, uniform
    over planar BMs) plus positivity of `P̂`'s time-1 marginal on open subsets of the cone
    (from the density [Shi, (3.2)]).
  * `bm_cone_asymp_G`: first proportionalities of `eqn-bm-cone-asymp`/`eqn-bm-cone-asymp'`:
    `P(E ∩ G(C)) ≥ c P(E)` for all `C ≥ C₀`, small `δ`. Proof on path space with the law of the
    path (`Gen.aemeasurable_bmLimitPathPos`), explicit continuous test functions, and a
    countable-union argument for positivity.
  * **Finding** `GZ_empty`: `G(C) = ∅` when `C⁴ < 2`, so the lemma's "for each `C > 1`" is false
    for `C ∈ (1, 2^{1/4})`. This is harmless: the paper only uses large `C` (`C > 4` in
    `prop-X-asymp`).
* `GMSConeTimes/InfiniteF.lean`: **Proposition `prop-infinite-F`** (all three assertions:
  `infinite_noBurger`, `infinite_noOrder`, `infinite_flex`), with the lower bound
  `P(·) ≥ n^{−μ+o(1)}` of Lemma `prop-X-asymp` as hypothesis (`μ < 1`: `coneMu_lt_one`).
  * Deterministic: `reduce_append_noBurgers` (a burger-free prefix does not interact with what
    follows), `reduce_append_noOrders` (an order-free suffix does not interact with what precedes).
  * `RW.IntervalEvents.ae_infinitely_often`: abstract renewal recurrence
    (`Σ P(E(0,k)) = ∞ ⇒` a.s. infinitely many renewals), via the renewal equation. The paper's
    "elementary renewal theory".
  * Third assertion: the paper argues "`P(X_{K_m+1} = F) = p/2` for each `m`"; here this is a
    finite-horizon recursion `P(Bad_N) ≤ (1 − p/2) P(Bad_{N−M}) + P(no renewal in [1,M])`.
* `GMSConeTimes/FewF.lean`: **Lemma `prop-few-F`** (unconditional form, `few_F`), with the lower
  bound `P(K₁ > n) ≥ n^{−μ'+o(1)}` of Lemma `prop-X-asymp'` as hypothesis.
  * `IntervalEvents.measure_le_Mc`: `P(≥ m renewals in [1,n]) ≤ P(K₁ ≤ n)^m`, by induction,
    splitting at the first renewal. This replaces the paper's i.i.d.-gaps argument; no strong
    Markov property is needed.
  * `IntervalEvents.few_renewals`: `prop-few-renewal` for renewal events (same analysis as
    `few_renewal`).
  * `count_flex_le_Mc`: `N_F(X(1,i)) ≤` the number of renewal times in `[1,i]` (deterministic).
  * The conditional version (given `X(1,n')` has no burgers) is in `FewFCond.lean` (`few_F_cond`, added
    2026-12-05).
* `GMSConeTimes/CondLawCounterexample.lean`: **Finding: Lemma `prop-cond-law-conv` is false as
  stated.** Its hypothesis (convergence in law of `E(f(X_n)|Y_n) 𝟙_{E_n}` alone) does not give the
  joint convergence with `Y_n` that its proof uses. Counterexample (formalized:
  `hypothesis_holds`, `conclusion_fails`): `Y` uniform on `{±1}`, `X = Y`, `μ_y = δ_{−y}`.
  `thm-no-burger-conv` is unaffected: there the convergence holds under a Skorokhod coupling with
  `Y_n → Y` a.s., so the lemma should assume convergence jointly with `Y_n`.
* `GMSConeTimes/ConeTime.lean`: `uZ_tendsto_right` (the right-cone-time case of the `u_Z`
  assertion of Lemma `prop-cone-conv`), from `uZ_tendsto_left` by swapping coordinates
  (`coneSet_swap`, `vZ_swap`, `uZ_swap`).

### Status at end of run 2 (2026-11-28)
Proved (no `sorry`; axioms only propext/choice/Quot.sound; imports `Imported.Shimura43`,
`Imported.Shimura2` appear as explicit premises):
§1 `prop-burger-limit`, exponents; §3 `prop-bm-cone-asymp` (for `C ≥ C₀`), `prop-renewal-relation`,
`prop-few-renewal`, `prop-infinite-F` and `prop-few-F` (given the `prop-X-asymp(')` lower bounds);
§5 `prop-reverse-length`; §6 `prop-cone-conv` (both cone-time cases, with H4).
Findings: `prop-cone-conv` proof gap (H4), `prop-bm-cone-asymp` false for `C⁴ < 2`,
`prop-cond-law-conv` false as stated (needs joint convergence).

Largest remaining pieces, in dependency order:
1. `prop-X-asymp`, `prop-X-asymp'`: multi-scale block argument. Needs the walk `d` built from `Y`
   (F's resolved via `φ`), its relation to burger/order counts up to `N_F`, a portmanteau lower
   bound from T1, and time reversal of `Z`. Their lower bounds are the only hypotheses of
   `infinite_*` and `few_F`.
2. `prop-bm-meander` (uniqueness of the quadrant meander; needs the Markov property of Shimura's
   limit, i.e. more of [Shi]).
3. §4 (F-regularity), §5 (`thm-no-burger-conv`), §6 (`prop-J-reg-var`, …), Appendix A,
   `thm-cone-limit`.
4. §2: an infinite-volume version of Sheffield's bijection, then `thm-loop-limit`.


### Run 3 (2026-11-28): Lemmas `prop-X-asymp`, `prop-X-asymp'` (lower bounds)

New files `XAsympWords.lean`, `XAsympWalk.lean`, `XAsympBlocks.lean`, `XAsymp.lean` (≈2050 lines).

* **Main results** (conditional on `Imported.Shimura43`, `Imported.Shimura2`; Brownian motion is
  supplied as four independent standard BMs `B` on some probability space, since Mathlib does not
  construct BM; the conclusions do not mention `B`):
  * `X_asymp_noBurger`: `P(X(−n,−1) has no burgers) ≥ c_ε n^{−μ−ε}`;
  * `X_asymp_noOrder`: `P(X(1,n) has no orders) ≥ c_ε n^{−μ−ε}`;
  * `X_asymp'`: `P(X(1,i) has a burger ∀ i ∈ [1,n]) ≥ c_ε n^{−μ'−ε}`.
  These are exactly the premises of `infinite_noBurger`, `infinite_noOrder`, `infinite_flex`,
  `few_F`, which are now discharged: `infinite_noBurger_of_shimura`, `infinite_noOrder_of_shimura`,
  `infinite_flex_of_shimura`, `few_F_of_shimura`. So `prop-infinite-F` and `prop-few-F`
  (unconditional form) depend only on Shimura's results.
* **Scope** (superseded 2026-12-05 by `XAsympReg.lean`; see the last log entry). The regularity conditions in `R_n(C)`, `R_n^*(C)`, `R'_n(C)` (upper bounds on the
  numbers of orders/burgers, `|X(1,n)| ≤ C n^{1/2}`) are not part of the formal statements; the
  proofs give lower bounds `≥ ⌊θ√n⌋` on the counts of the other type as a by-product. Nothing
  downstream formalized so far uses the upper bounds; `prop-J-reg-var` and §4 will need them
  (to be added when those are done).
* **Route.** The paper's multi-block argument is organized as a recursion
  `P(Q(N)) ≥ b δ^μ P(Q(⌊δN⌋))` (`rec_lower`, `assemble`), with `δ^λ = b δ^μ`,
  `λ = μ + log b / log δ ≤ μ + ε` for small `δ` (`exponent`).
  * Deterministic composition of reduced words: `compA`, `compB`, `compC` (`XAsympWords`).
  * Window counts from the `Y`-walk: Lindley bound (`lindley`), `#b-burgers − #b-orders = walk
    increment` (`cB_sub_cO`), `X` vs `Y` windows (`cB_window_Y`, `cO_window_le_Y`,
    `cO_Y_le_window`: same burgers; order counts differ by at most `#F`).
  * Block estimates `blockA`, `blockB`, `blockC`: walk events are contained in the block events
    up to the bad event `{#F ≥ η√L}` (probability → 0 by Sheffield's `flex_count_small`); the
    walk events contain `{Φ(Zᴸ) > 0}` for explicit continuous test functions `Φ` on
    `C([−1,1], ℝ²)` (sup-norm functionals `NP`, `NM`); `E Φ(Zᴸ) → E Φ(Z)` by `burger_limit`;
    `E Φ(Z) ≥ P(E_δ' ∩ G(C)) ≥ c δ^μ` by `prop-bm-cone-asymp` (`cone_constants`), with `b`
    independent of `δ`.
  * `blockA` reads the block backward, i.e. uses negative times of the two-sided limit `Z`; these
    are identified with forward times of `Z` built from `B ∘ σ`, `σ = (2 3 0 1)` (`Zlimit_neg`).
  * Small `N`: explicit words (`h…hc…c`, `H…HC…C`) of probability `≥ ((1−p)/4)^N`
    (`measure_word_ge`).
* **Finding (minor): the paper's last block can be impossible.** In the proof of `prop-X-asymp`,
  `𝕜_n` is the least `k` with `δ^k n ≤ 1`. If `1 < δ^{𝕜_n−1} n < 2`, the block
  `k = 𝕜_n` is the single letter at `−1`, and condition 2 of `E_{n,𝕜_n}` asks it to contain at least
  `C^{−1}(δ^{𝕜_n−1}n)^{1/2} > 0` hamburger orders *and* as many cheeseburger orders. So
  `⋂_k E_{n,k} = ∅` for infinitely many `n`, and "`P(⋂_{k>k_*} E_{n,k})` is at least a positive
  constant" is false. (Also, `⌊δ^k n⌋ = ⌊δ^{k−1} n⌋` gives empty blocks.) The same happens in
  `prop-X-asymp'`. Fix (used here): stop the blocks at scale `≈ m_*` and handle the final segment
  by an explicit word, comparing integer counts with `⌊θ√M⌋`. Separately, in `prop-X-asymp'` the
  `F`-count thresholds use `ξ_{⌊δ^k n⌋}` in condition 5 of `E'_{n,k}` but `ξ_{⌊δ^{k−1}n⌋}` in
  condition 5 of `Ẽ'_{n,k}`, so `Ẽ' ⊆ E'` needs `ξ` monotone in the right direction; the
  formalization uses one threshold `η√L` throughout.

### Run 3 (cont.): §4 begins — Lemma `prop-F-symmetry`

New files `FExc.lean`, `FSymCount.lean`, `BMImports.lean`, `FSymProb.lean`, `FSym.lean`,
`FSymMain.lean`.

* **New imported hypothesis** `Imported.BMSupport` (support theorem for the limit `Z`: every
  continuous path with `f(0)=0` on `[−T,T]` has `P(‖Z − f‖ < r) > 0`). Mathlib lacks it; it is a
  premise of `F_symmetry`, like the Shimura imports.
* `F`-excursions in window language (`FExc`): `Present`, `AppF`, `phiF` (= the paper's `φ` for an
  `F`), `Kin` (= `K_i^n`); `window_burger_iff`, `appF_iff` (`AppF X i j ↔ φ(j) ≤ i`), `noncross`
  (`F`-intervals are nested or disjoint).
* **`F_symmetry`** (Lemma `prop-F-symmetry`), conditional on `Shimura43`, `Shimura2`, `BMSupport`.
* **Finding: the paper's counting step `eqn-A(ep)-sum` is false as written.** For an interval
  `I = [φ(j), j]`, the number of `i ∈ [φ(j), j−1]` with `i ≥ φ(j) + ε|I|` is `|I| − ⌈ε|I|⌉`, not
  `≥ (1−ε)|I|` (it is `0` for `|I| = 1`). With many short maximal intervals the inequality fails.
  **Corrected proof** (simpler, no maximal-interval decomposition): group `i ∈ [1, n/2]` by the
  value of `K_i`; distinct values give disjoint intervals (non-crossing + maximality of `K_i`, on
  the event `Ga = {K_i ≤ n ∀ i}`); long excursions lose at most a fraction `ε + 1/L`, the one
  excursion through `0` loses at most `εn`, and short excursions (`K_i − φ(K_i) < L`) are rare in
  expectation since `K_0^n → ∞` in probability (`prop-infinite-F`) — `count_bad`, `main_ineq`.
  The paper's other uses of `Q_n` (cone times; facts (c)–(e)) are not needed: `Ga` follows from a
  walk event (`Ga_of_walk`) whose probability is bounded below by `prop-burger-limit` and
  `BMSupport` (`integral_Psi_pos`, `eventually_Ga`).
* **Finding (typo-level), noted for later:** in the proof of `prop-pos-stack`, `G^s(δ)` is defined
  by increments `U_1 − U_s ≥ δ`, and eq. `eqn-delta-inf` (an infimum over all `ε₁, ε₂ > 0`) is
  false with that definition (for large `ε₁, ε₂` the conditioning is vacuous). It should be stated
  for the final position `ε₁ + (U_{−1} − U_{−s}) ≥ δ` (and similarly for `V`).

### Run 3 (cont.): Lemma `prop-K-regularity`

`KRegWalk.lean`, `KReg.lean`.
* **New imported hypothesis** `Imported.BMNotAtMin`: for each coordinate `b` of `Z`,
  `P(Z_b(1) − min_{[0,1]} Z_b ≤ c) → 0` as `c → 0` (no atom at `0`; standard).
* `few_burgers_small`: `P(X(1,m)` has `< c√m` burgers of type `b`) `≤ η` for large `m`, small `c`
  (walk ≥ suffix increments; a grid-to-path interpolation lemma `grid_bound`; a sharper
  portmanteau lemma `eventually_lower'`).
* **`K_regularity`** (Lemma `prop-K-regularity`, same `q₀` as `F_symmetry`), conditional on
  `Shimura43`, `Shimura2`, `BMSupport`, `BMNotAtMin`. Proof as in the paper, in window language:
  `incl_past` (few orders in `X(1,K_n)` + few `F`'s ⇒ the past `X(1−⌊ε̃K_n⌋, 0)` has few burgers),
  independence of past and `K_n`, `prop-few-F` (`few_F_of_shimura`) and `prop-infinite-F`.

### Run 3 (cont.): Lemma `prop-F-regularity-subsequence`

`FRegSub.lean`: `F_regularity_subsequence` — there are `ε₀, q₀` such that for `ε ≤ ε₀` and every
`j` some `m ≥ j` has `q₀ P(J > m) ≤ P(E_m(ε))` (`E_m(ε)` read on `X(−m,−1)`). Proof as in the
paper: `Kin_eq_iff` (`{K_n = m+1} = {X(1,m)` has no burgers`} ∩ Rest_m`, with `Rest_m` depending
on `X_{m+1..n}`), `cO_appended`, independence, pigeonhole over `m`, translation invariance.
The paper's "slightly smaller `ε`" step is not needed.

### Run 3 (cont.): rest of §4 — Lemmas `prop-Z-cond-limit`, `prop-pos-stack`, `prop-empty-burger-ratio`, `prop-F-induct`, Proposition `prop-F-regularity`

New files `StackImports.lean`, `StackWords.lean`, `StackCont.lean`, `StackCore.lean`,
`PosStack.lean`, `FReg.lean`.

* **New imported hypotheses** (`StackImports.lean`), both about the negative-time half of `Z`:
  * `Imported.MeanderUniform`: for every `q > 0` there is `δ > 0` such that for **every** starting
    point `z` in the open quadrant, `P(z + Z` stays in the open quadrant on `[−1,0]` and ends in
    `(δ,∞)²) ≥ (1 − q) P(z + Z` stays in the closed quadrant`)`. This is the corrected eq.
    `eqn-delta-inf` (final positions, not increments). It is *not* a textbook statement: it follows
    from Shimura's Theorem 2 (meander limit at the corner), its half-plane case near the edges, and
    continuity elsewhere — the paper's own justification is at this level of detail.
  * `Imported.MinCDFCont`: `a ↦ P(min_{[−1,0]} Z_b ≥ −a)` is continuous (reflection principle).
  The third fact anticipated earlier (`P(min ≥ −ζ) ≤ Cζ`) is **not needed**: only `G_b(ζ) → 0`,
  which follows from continuity and `Z(0) = 0` (`PS.G_small`).
* `StackWords`: `cO_comb` (orders of `uv` ≥ orders of `u` + orders of `v` − burgers of `u`),
  `noBurger_imp`; walk bounds for the window `X(1−L,0)`: `cB = max_{[−L,0]}(−D_b)` (`cB_le_neg`,
  `neg_le_cB`) and `cO − cB ≥ D_b(−L) − cF` (`cO_sub_cB_ge`).
* `StackCont`: path functionals `Nc`, `N2`, `eN`; test functions; `eventually_lower_bad`,
  `eventually_upper` (uses measurability of `Zⁿ`); transfers `T1` (lower), `T2` (upper, via a
  negative-time interpolation lemma `grid_neg`), `T3` (one coordinate).
* `StackCore.core`: for `q ∈ (0,1)` there is `δ` such that for every `ε` there are `ρ, θ` with,
  for all large `L` and **all** starting points `a ≥ ε`: `P(LowW L a δ) ≥ ρ` and
  `(1−q) P(UpW L (a+θ)) ≤ P(LowW L a δ)`. Grid of starting points in `[ε/4, H]²`, monotonicity,
  uniform continuity of the minimum's law (`MinCDFCont`), tail of `‖Z‖` for coordinates `> H`,
  positivity from `BMSupport`. **Route decision:** this event-level uniform statement replaces the
  Prokhorov-distance statement of `prop-Z-cond-limit`; it is exactly what the later proofs use.
* `PosStack`: **`pos_stack`** (Lemma `prop-pos-stack`, conditioning on any event `C` determined by
  `X_{−m} … X_{−1}` on which `X(−m,−1) = r`, e.g. `C = {X_{−m}…X_{−1} = x}`; `δ₀` depends only on
  `q, λ`), `top_bound` (eq. `eqn-top-bound`), `bottom_bound` (eq. `eqn-bottom-bound`).
* `FReg`: **`F_induct`** (Lemma `prop-F-induct`) and **`F_regularity`** (Proposition
  `prop-F-regularity`, as: `∀ q > 0 ∃ ε₀ > 0 ∀ ε ∈ (0,ε₀]`, eventually `a_n(ε) ≥ 1 − q`; this is
  `lim_{ε→0} liminf a_n(ε) = 1` since `a_n ≤ 1`), conditional on `Shimura43`, `Shimura2`,
  `BMSupport`, `BMNotAtMin`, `MeanderUniform`, `MinCDFCont`.
* **Simplification (route decision): `prop-F-induct` needs no intermediate time `m̃` and no
  separate Lemma `prop-empty-burger-ratio`.** Split `{J > n}` by the past `X(−m,−1)`: good pasts
  (`≥ ζ√m` orders of each type, `F_m`) — `pos_stack`; bad pasts — `bottom_bound` gives
  `≤ β P(J > m)`; `F_m^c` — superpolynomially small. And `q₀ P(J > m) ≤ P(E_m(ε)) ≤ P(J>n)/ρ +
  P(F_m^c)` by `top_bound`. With `β = q q₀ ρ/8` and `P(J > n) ≥ c n^{−μ−1}` this gives
  `a_n(ε) ≥ (1 − q/2)(1 − q/4) ≥ 1 − q`. The paper's ratio statement
  `eqn-empty-burger-ratio` conditions on `E_m(ζ)^c ∩ {J > m}`, whose probability needs an extra
  lower bound (the paper's `P(E_m(ζ)^c ∩ F_m | E_{m₀}(ε), J > m) ≳ 1` step); the reorganized proof
  avoids conditioning on that event.
* The induction in `F_regularity` uses `λ = 1/4`: from one `m ≥ m_*` with `a_m(ε) ≥ q₀`
  (`F_regularity_subsequence`), strong induction gives `a_n(ε) ≥ 1 − q` for all `n ≥ 4m/3`
  (for `n > 4m` use `m' = ⌊n/2⌋`).

### Run 3 (cont.): §5 — Lemmas `prop-J-compare`, `prop-F-pos`, `prop-upper-regularity-subsequence`, `prop-initial-reg`, `prop-reverse-cond-regularity`

New files `JCompare.lean`, `FPos.lean`, `UpperReg.lean`, `InitialReg.lean`, `RevCond.lean`. No new
imported hypotheses (Sheffield's Lemma 3.13 is `Sheffield.wordlength`, proved in the Sheffield
formalization; `prop-reverse-length` was already `GMS.reverse_length`).

* `J_compare` (Lemma `prop-J-compare`): `P(J > Nn) ≥ (c N^{−μ} − η) P(J > n)` for large `n`. Uses
  `u_lower` (`u(kk a) ≥ c a^{2μ}` from Lemma `prop-bm-cone-asymp` applied to `B ∘ σ`), `T1_up`.
* `F_pos` (Lemma `prop-F-pos`): second moment with the renewal identity `renewal_Ev`, a
  self-contained second-moment inequality `second_moment` (Mathlib has no Paley–Zygmund), and the
  block-sum bookkeeping `Sm`. **Minor finding:** in the paper's proof, "each term in the big sum
  of (eqn-B-expand) is at most `E(B_n)`" compares a block of length `Nn` with one of length
  `(N−1)n`; we use blocks of equal length `(N−1)n` (then `N+1` of them), which gives the same
  conclusion.
* `upper_reg` (Lemma `prop-upper-regularity-subsequence`, for **every** `n`, `m ∈ [n, Nn]`).
  **Simplification:** decomposing by the *last* time `i ∈ [n, Nn]` with `X(1,i)` burger-free
  (whose event factors as `{X(1,m)` burger-free`} ∩ R_m`, `R_m` measurable w.r.t. the future)
  replaces the paper's `K_{N^k}` and needs no `F` symbol.
* `initial_reg` (Lemma `prop-initial-reg`), with `α = e^{−x}`; the key limit
  `α/ρ̂(α) ≲ x^{2μ}e^{−x} → 0` is `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`.
* `reverse_cond_reg` (Lemma `prop-reverse-cond-regularity`), same scheme as `F_induct`.

**Plan for `thm-no-burger-conv` (design note).** Direct approximation for bounded Lipschitz test
functions `F` instead of tightness + Prokhorov + Skorokhod + `prop-bm-meander`: condition on the
past `X_{−m}…X_{−1}` with `m` from `initial_reg` (small initial piece), `reverse_cond_reg` and
`F_m`; replace the past piece by a linear segment (Lipschitz error `≲ ζ`); the future is the walk
of length `n − m` (independent), transferred to Brownian motion uniformly over the parameters
`(z, s) = ((h,c)/√n, m/n)` by a grid argument as in `StackCore.core`; finally an imported
uniform version of Shimura's Theorem 2 (BM from `z → 0` conditioned to stay in the quadrant,
run for time `1 − s`, `s → 0`, converges to the meander law `M̂`). Tightness
(`prop-no-burger-tight`) and `prop-bm-meander` are then not needed for the convergence.

**`thm-no-burger-conv` assembly status (in progress).** Done and compiling: `NBPaths` (`negHalf`,
`phiS`, `rhoS`, `Gam`, `stayZ`, `Imported.MeanderLimit`), `NBShift` (`Zn_split`, `past_bound`,
`Dm_bounds`), `NBIndep` (`integral_indep_past`), `NBTransfer` (`ZnPath_congr`, `Gam_Zn_congr`,
`incl_low/up`, `WT_lower/upper`), `NBCompare` (`path_compare`: deterministic sup bound
`3ζ + d + (cF+7)/√n`), and `initial_reg` now also gives `λ₁ ≤ C₀ζ²`.
Remaining (`NBMain`): conditioning on `J'_n = {X(1−n,0)` burger-free`}` (translate of `J>n`
by one site; the paper's version follows by translation and a `2/√n` shift of `Zⁿ`); `m = ⌈λ₀n⌉`,
`s₀ = λ₀`; good past `G' ∩ E' ∩ F'` (`initial_reg`, `reverse_cond_reg`, `prop-few-F`, translated by
`tr 1`); cells of the grid in `w = (orders of X(1−m,0))/√L`; per cell: path comparison, sandwich
of `J'_n` between `UpW L g` and `UpW L (g+2d)` for the future word `tr (−m) X`, independence
(`integral_indep_past`) and translation, weighted transfers, `MeanderLimit` at `(√(1−s₀)g, s₀)`;
sum over cells.

### Run 3 (cont.): **Theorem `thm-no-burger-conv`** (`NBThm.lean`, `no_burger_conv`)

Conditional on `Shimura43`, `Shimura2`, `BMSupport`, `BMNotAtMin`, `MeanderUniform`, `MinCDFCont`
and the **new imported hypothesis `Imported.MeanderLimit`** (`NBPaths.lean`): a uniform form of
[Shi, Theorem 2] — there is a law `M̂` (the meander `Ẑ(−·)`) such that for bounded 1-Lipschitz
`F`, Brownian motion started at `z → 0` in the quadrant, run for time `1 − s` (`s → 0`), preceded by
a segment from `0` and conditioned to stay in the quadrant, has `E[F] → ∫F dM̂`, uniformly. This is
how the paper itself uses Shimura's theorem in the proof of Lemma `prop-bm-meander`.

Statement: `E[F(Zⁿ|_{[−1,0]}) | X(1−n,0)` burger-free`] → ∫F dM̂` for bounded 1-Lipschitz `F`
(this determines convergence in law). FAITHFULNESS: `X(1−n,0)` is the translate of the paper's
`X(−n,−1)` by one site, matching the indexing of `Zⁿ`; the two are equivalent by translation
invariance up to a `2/√n` shift of the path.

**Route (differs from the paper).** No tightness (`prop-no-burger-tight`), Prokhorov, Skorokhod,
regular conditional laws or `prop-bm-meander`/`prop-cond-law-conv` are used (the latter is false
as stated, see `CondLawCounterexample.lean`). Instead: cut at `m = ⌈λ₀n⌉` with `λ₀ ≲ ζ²` from
`initial_reg`; good pasts (`G' ∩ E' ∩ F'`, probability `≥ 1 − 3η` given `J'_n`); a grid of cells in
`w = h/√L`; on each cell the path is within `3ζ + 2d` of `Γ_{√(1−λ₀) g, λ₀}(future walk)`
(`path_compare`), `J'_n` is sandwiched between `UpW` events of the future word, the future is
independent of the past (`integral_indep_past`, needed because `Y` depends on the infinite past),
the weighted transfers `WT_lower/upper` move to Brownian motion, and `MeanderLimit` identifies the
limit (`cell_estimate`, `cell_arith`).


### Run 4 (2026-11-29): §6.1 — **Proposition `prop-J-reg-var`** and **Proposition `prop-late-F`**

New files `RVBasic`, `RVCells`, `RVRatio`, `RVLimit`, `RVMain`, `LateF` (≈2000 lines). Both results
are conditional on exactly the imports of `thm-no-burger-conv`; **no new imported hypotheses**.
Axioms of the main theorems: propext, Classical.choice, Quot.sound.

* `no_burger_conv_cont` (`RVBasic`): `thm-no-burger-conv` for all bounded continuous test functions
  (Mathlib portmanteau `tendsto_iff_forall_lipschitz_integral_tendsto`).
* **`J_reg_var`** (`RVMain`): for `c > 1`, `P(J > ca)/P(J > a) → c^{−μ}` as `a → ∞` (real `a`,
  `P(J > x) = P(Jn ⌊x⌋₊)`, and `Jn k = {J > k}` by `Jn_eq_J`).
  * `ratio_key` (`RVRatio`): the paper's display `P(J > cn | J > n) → E Φ_c(Z̃(1))`, proved by
    splitting into the past `X(1−n,0)` and the independent future, a finite grid of cells of past
    order counts clipped at a level `A` (`integral_cells`, `sum_cells`), the sandwich
    `lower_cell`/`upper_cell` (the latter with a tail event for clipped coordinates,
    `tail_bound` from Sheffield's Lemma 3.13), the transfers `T1_up`/`T2`, and the endpoint
    comparison `endpoint_bounds` (`cO ≤ √n Zⁿ(−1) ≤ cO + cF`).
  * `ratio_limit` (`RVLimit`): the limit `f(c)` exists along any filter with `n → ∞`,
    `L/n → c − 1`; `f` is antitone, multiplicative (`f_mul`) and `≥ c₀ N^{−μ}` (`f_lower`, from
    `prop-J-compare`); `power_of_mult` gives `f(c) = c^{−α}`.
  * **Route change for `α = μ`.** `α ≤ μ` from `prop-J-compare`. `α ≥ μ` (`f_upper`,
    `exponent_eq`): along the subsequence of `prop-upper-regularity-subsequence`, the past has at
    most `cs log(1/q)√m` symbols except with conditional probability `q`, so
    `f(K) ≤ q + ν(K2(2a,2a))`, `a = cs log(1/q)/√(K−1)`, and `ν(K2(a,a)) ≤ C a^{2μ}` (`u_upper`, from
    Lemma `prop-bm-cone-asymp`); `q = K^{−β}` with `α < β < μ` gives a contradiction. This replaces
    the paper's Vitali argument, its use of [Shi, (4.2)] and the Gaussian tail of the meander
    endpoint [Shi, (3.2)].
  * Second statement (`JTilde.lean`, `Jt_reg_var`): `{J̃ > n} = {X_{−1} = F} ∩ {X(−n,−2)`
    burger-free`}` (`JtE_eq`; the nontrivial inclusion is the fold invariant `Inv`:
    if `𝓡(v)` is burger-free and `𝓡(xv)` is not, then `𝓡(xv)` has no `F`), so
    `P(J̃ > n) = κ P(J > n−1)` and `J̃` is regularly varying with exponent `μ`.
* **`late_F`** (`LateF`): for every `η > 0` there is `δ₀` with `P(E_n(δ)) ≥ 1 − η` for `δ ≤ δ₀` and
  large `n` (`E_n(δ)`: some `i ∈ [⌊δn⌋, n]` with `X_i = F` and `X(1,i−1)` burger-free, which is
  `φ(i) ≤ 0`). **Route change: no Dynkin–Lamperti theorem.** `F`-indices (`X(1,k)` burger-free,
  `X_{k+1} = F`) form a renewal sequence (`Ft_shift_iff`). The last-renewal decomposition
  (`measure_Gno_le`) and disjointness of last renewals (`renewal_le_one`) give
  `P(E_n(δ)ᶜ) ≤ 1/U(n−1) + U(δn)/U(n/2)` with `U(m) = κ Σ_{k≤m} P(J > k)`; from `prop-J-reg-var`
  (`μ < 1`) a discrete Karamata bound `U(m) ≤ C m u_m` (`Wsum_le`) and geometric growth
  `U(2m) ≥ γU(m)` (`Wsum_growth`) make both terms small.

* **`few_F_optimal`** (`FewFOpt.lean`, Corollary `prop-few-F-optimal`), no new imports. The lower
  bound `P(K₁ > n) ≥ n^{−(1−μ)+o(1)}` for the first no-burger time (`noRen_lower`) is derived from
  the exact last-renewal identity (`renewal_sum_eq`) with `N = Kn`, a Potter-type bound
  (`potter`) and `Σ_{j<n}(j+1)^{s−1} ≤ n^s/s` (`sum_rpow_le`); then `few_renewals` applies as in
  `prop-few-F`.
* **`K_reg_var`** (`KRegVar.lean`, Corollary `prop-K-reg-var`), conditional also on the **new
  imported hypothesis `Imported.RenewalTauberian`** (Karamata's Tauberian theorem for renewal
  sequences: `U` regularly varying of index `−μ ∈ (−1,0)`, `V` nonincreasing,
  `Σ_{i≤N} U_i V_{N−i} = 1` ⇒ `V` regularly varying of index `μ−1`). This replaces the paper's
  "converse to the Dynkin–Lamperti theorem". `{K^F > j}` = no `F`-index `< j` (`cF_window_eq`);
  exact identity `renewal_identity_F`.

### Run 4 (cont.): **design note for §6.2** (`prop-F-conv`, `thm-cone-limit`)

`prop-F-conv` is stated relative to a given coupling (as in the paper): a probability space with
words `Xⁿ` of law `μ_p` and independent BMs `B` such that a.s. `Zⁿ(Xⁿ) → Z(B)` locally uniformly;
conclusion `τⁿ^{a,r} → τ^{a,r}` in probability. No Skorokhod theorem is needed for it.
Planned files:
* `CLDefs`: two-sided `Zfull n X t = n^{−1/2} D(nt)` and `ZB B p ω t` (the `bmLimitPath` formula on
  `ℝ`); `tauSet Z a r = {t ≥ a : Z(s) ≥ Z(t) on [t−r, t]}` (= cone times with `t − v_Z(t) ≥ r`,
  lemma), `τ = sInf`; `ιₙ` = least `i ≥ an` with `X_i = F`, `φ(i) = some m`, `i − m ≥ rn − 1`.
  Import `Imported.ConeTimeExists`: a.s., for all rational `a`, `r > 0`, `tauSet` is nonempty.
* `MatchWindow`: for `X_i = F` matched to `m` (`IsMatch X m i`): `X(m+1, i−1)` has no burgers
  (window induction with the invariant of `JTilde.Inv`), and `m ≤ j ↔ X(j+1,i−1)` burger-free.
  A.s. matching from `AllMatched` (`∀ m, ∃ n, phi X m = some n ∧ phi X n = some m`).
* `DiscreteCone`: (i) cone property of an `F`-excursion for `Zⁿ` (walk stays above `d(i−1)` on
  `[φ(i), i−1]`, `grid_neg`); (ii) `Zⁿ(t) ≤ Zⁿ(s) + δ` on `[t−r,t]` ⇒ `X(nt−rn, nt)` has
  `≤ δ√n + 1` burgers of each type (Lindley, `cB_window_Y`); (iii) ≥ `δ₁√n` orders of each type
  after a burger-light stretch ⇒ the next `F` with `φ ≤ ι̃` has `φ ≤ ι̃ − rn` (`compA`).
* `StrongMarkov`: for a stopping time `T` of `X` read forward (`{T = i}` depends on `X_{≤ i}`, the
  infinite past allowed because `Y` uses it), `P(T < ∞, shifted word ∈ A) = P(T < ∞) P(A)`
  (`integral_indep_past` summed over `i`).
* `LateFOrders`: `prop-late-F` with `X(1,i)` containing `≥ δ₁√n` orders of each type, using
  `late_F`, `window_orders_prefix` and a transfer of `min` of the walk to Brownian motion.
* `FConv`: the paper's proof with `ι̃ₙ` (first `i ≥ an` with `Zⁿ(i/n) ≤ Zⁿ(s) + δ` on
  `[i/n − r, i/n]`), the event `E` (deterministic `b, δ₂, ζ₂, N`), `G_n`, `ι̃ ≤ ι ≤ ι'`.
Then `thm-cone-limit`: needs a coupling theorem (Skorokhod representation plus resampling of the
words, not in Mathlib) as an explicit import, and the a.s. Brownian properties H1–H4 of
`prop-cone-conv` and "rational endpoints are not cone-time endpoints".

**§6.2 status (in progress).** Done and compiling: `MatchWindow` (`noBurger_of_match`,
`match_le_iff`, `ae_flex_match`), `CLDefs` (`Zfull`, `ZB`, `coneR`, `tauSet`, `tauZ`, `Iset`,
`tauClose`, `Imported.ConeTimeExists`), `DiscreteCone` (`Zfull_grid`, `Zfull_lip`, `cone_of_match`,
`condD`, `cond_of_Iset`, `cB_of_cond`, `match_far`), `CLMarkov` (`Zfull_diff_congr`,
`condD_congr`, `measurableSet_condD`, `strong_markov`), `LateFOrders` (`orders_many`, `LFe`,
`lateF_orders`), `FConvCont` (`Mf`, `coneR_iff_Mf`, `condS_iff_Mf`, closed path sets `Etau`,
`EZb`, `Eeq` in `C([−T,T],ℝ²)` via `ext`, `zbar_exists`, `exists_good_param`).
Remaining for `prop-F-conv` (`FConv.lean`): the assembly. Plan: fix `ε`; `lateF_orders ε` gives
`ζ₁, δ₁`; choose `b` (`Etau`), `δ₂ = 1/(k+1)` (`EZb` with `ζ₁`), `δ = min δ₁ δ₂ /4`, `ζ₂` (`Eeq`
on `[a−r−1, b+1]` with `w = δ/4`), `N` (sup distance `≤ δ/4` for all `n ≥ N`), all via
`exists_good_param` on preimages under `ω ↦ Zlimit B p T ω` (a.e. measurable) or
`ω ↦ ZnPath n (Xs n ω) T`; `ι̃ = min {j ≥ ⌈an⌉ : condD n X δ r j}` (`S_j`), strong Markov with
`A = LFe …`; on the good event: `ι̃ ≤ ⌈τn⌉` (`condD` at `⌈τn⌉`), `τ − ζ₁ ≤ ι̃/n` (`EZb`),
`ι̃ ≤ ι` (`cond_of_Iset`), `ι ≤ ι̃ + εn` (`cB_of_cond`, `match_far`), hence `|ι/n − τ| ≤ 2ε`.

### Run 4 (cont.): **Lemma `prop-F-conv`** (`FConv.lean`, `F_conv`)

Conditional on the imports of `thm-no-burger-conv` and the **new imported hypothesis
`Imported.ConeTimeExists`** (`CLDefs.lean`: for each `a` and `r > 0`, a.s. the correlated Brownian
motion has a `π/2`-cone time `t ≥ a` with `t − v_Z(t) ≥ r`; the paper uses "`τ` is a.s. finite").
Statement: given a coupling (probability space with words `Xⁿ` of law `μ_p` and the Brownian motions
`B`) with `Zⁿ(Xⁿ) → Z` locally uniformly a.s., for every `ε > 0`,
`P(ιₙ^{a,r}` does not exist or `|ιₙ^{a,r}/n − τ^{a,r}| > ε) → 0` (outer measure of the bad event).
`τ^{a,r} = min tauSet`, `tauSet = {t ≥ a : Z ≥ Z(t)` on `[t−r,t]}` (= cone times with
`t − v_Z(t) ≥ r`, `coneR_iff`); `ιₙ^{a,r} = min Iset`, `Iset = {i ≥ an : X_i = F,
i − φ(i) ≥ rn − 1}` with the library's `φ`.
Route: the paper's. Differences in detail: `ι̃ₙ ≤ ⌈τn⌉` instead of `≤ τn` (rounding); the constants
`b, δ₂, ζ₂, N` are chosen through closed sets of paths in `C([−T,T],ℝ²)` so that the events are
null-measurable (`FConvCont`); the strong Markov property is proved for the word
(`strong_markov`), with the stopping index depending on the infinite past only through
increments of `Zⁿ` (`Zfull_diff_congr`); observation 1 uses `prop-late-F` plus a transfer of the
running minimum (`orders_many`) in place of [Sheffield, Thm 2.5].

**Design note for `thm-cone-limit`.** Mathlib has no Skorokhod representation theorem and no
Polish structure/weak convergence theory on `C(ℝ, ℝ²)`, so the two coupling steps of the paper are
imported as explicit hypotheses (both are Skorokhod's theorem in a Polish space followed by
resampling the words from their conditional law given the path, which exists since `Seq` is
standard Borel):
* `Imported.SheffieldCoupling`: there are a probability space, independent standard Brownian
  motions `B` and words `Xⁿ` of law `μ_p` with `Zⁿ(Xⁿ) → ZB B p` locally uniformly a.s. (the
  paper's first sentence of the proof; the convergence in law itself is Sheffield's Theorem 2.5,
  `burger_limit`, proved for each `[−T, T]`).
* `Imported.Recouple`: given such a coupling and countably many real functionals with
  `Fₖ(n, Xⁿ) → Gₖ(Z)` in probability, there is another such coupling in which in addition
  `Fₖ(n, Xⁿ) → Gₖ(Z)` a.s. for all `k` (the paper's second Skorokhod step).
Then items (1) and (3) follow from `F_conv`. Items (2) and (4) need: the discrete observation
after Definition `def-cone-time` (`(i−1)/n` is a cone time of `Zⁿ` with `v = φ(i)/n`,
`u = φ_*(i)/n`, direction = type of `X_{φ(i)}`), maximal flexible order times, Lemma
`prop-cone-conv` (done, `ConeTime.lean`) and the a.s. Brownian path properties H1–H4 of
`prop-cone-conv` plus "no rational time is a cone time or `v_Z` of one" (to be imported as
`Imported.ConeRegular`).

### Run 4 (cont.): **Theorem `thm-cone-limit`, items (1) and (3)** (`ConeLimit13.lean`, `cone_limit_13`)

New imported hypotheses (both Skorokhod's representation theorem plus resampling the words):
`Imported.SheffieldCoupling` (a `Coupling p` exists: Brownian motions `B`, words `Xⁿ` of law `μ_p`,
`Zⁿ(Xⁿ) → ZB B p` locally uniformly a.s.) and `Imported.Recouple` (countably many measurable real
functionals converging in probability in a coupling converge a.s. in some coupling). With
`F_conv` (convergence in probability of `τₙ^{a,r}`) and measurability of `τₙ` (`measurable_tauVal`,
via `phi_eq_some_iff` and `measurable_isMatch`): there is a coupling with, a.s., (1) `Zⁿ → Z`
locally uniformly and (3) `τₙ^{a,r} → τ^{a,r}` for all rational `a`, rational `r > 0`
(`𝒬 = ℚ`). Remaining: items (2) and (4) (see the design note above), and
`prop-cone-limit-no-burger`.
* `ConeLimit4.lean`: `window_match_struct` (for `X_i = F` matched to the `b`-burger at `m`:
  `X(m,i−1) = ⟨O,[b]⟩` with no `F` and no `b`-order in `O`), `walk_match_eq`
  (`d_b(i−1) = d_b(m) = d_b(m−1)+1`), and **`cone_discrete`** (the discrete observation after
  Definition `def-cone-time`: for `i − φ(i) ≥ 2`, `(i−1)/n` is a cone time of `Zⁿ` with
  `v_{Zⁿ}((i−1)/n) = φ(i)/n`, the `b`-coordinate equal at both times). The paper's formula for
  `u_{Zⁿ}((i−1)/n)` in terms of `φ_*` holds only up to `1/n` (the path crosses between grid
  points); item (4) will be stated with `u_{Zⁿ}` and `φ`.
  Next: `Imported.ConeRegular` (a.s. H1–H4 of `prop-cone-conv` for `ZB`), item (4) from
  `isConeTime_of_tendsto`, `vZ_tendsto`, `uZ_tendsto_left/right` along `(ik − 1)/nk` (shift the
  sequence so that `ik − φ(ik) ≥ 2` for all `k`), then item (2).
* **`cone_limit_4`** (`ConeLimit4b.lean`, item (4) of `thm-cone-limit`), in any coupling, conditional
  on the **new imported hypothesis `Imported.ConeRegular`** (a.s. H1–H4 of `prop-cone-conv` for the
  correlated Brownian motion). Stated with `u_{Zⁿ}((i−1)/n)` in place of `φ_*(i)/n` (they differ by
  `O(1/n)`), and `liminf (i_k − φ(i_k))/n_k > 0`. Remaining: item (2) (maximal times), then
  `prop-cone-limit-no-burger`, Appendix A, §2.
  Plan for item (2) (maximal times): define `IsMaximalConeTime` (exists in `ConeTime.lean`) and
  maximal flexible order times; the paper's proof uses (3), (4) and a.s. facts not yet available:
  existence of the maximal cone time `t` in `I` with `a ∈ [v(t),t]`, `t ≠ a`, `v(t) ≠ a`, rational
  endpoints are not cone times or `v` of cone times, and the approximation of `t` by
  `τ^{a,r}` for rational `r < t − v(t)`. These would be further imports (`Imported.MaximalRegular`).
* `ConeLimit2.lean`: `excursion_laminar` (F-excursion intervals `[φ(i), i]` are nested or disjoint), `burger_present`. Next: item (2) assembly with `Imported.MaximalRegular`.
  **Item (2) proof plan.** Import `Imported.MaximalRegular` (a.s., for all rational `α < a < β`,
  `I = (α,β)`): (M1) a unique maximal cone time `t` in `I` with `a ∈ [v(t),t]` (`IsMaximalConeTime`);
  (M2) `a ∉ {v(t), t}`; (M3) `∀ε>0 ∃ r ∈ ℚ₊`, `τ^{a,r} ≤ t ≤ τ^{a,r}+ε`,
  `v(τ^{a,r}) − ε ≤ v(t) ≤ v(τ^{a,r})`; (M4) no cone time `s` has `s` or `v(s)` rational;
  (M5) distinct cone times have distinct `v` (needed for "by maximality `t' = t`" when the left
  endpoints coincide). Step 1: `ιₙ^{a,r}` (items (3), (4)) is an `F`-time in `nI` with
  `an ∈ [φ, ι]`; by `excursion_laminar` the maximal one `iₙ` contains it, so `iₙ ≥ ιₙ`,
  `φ(iₙ) ≤ φ(ιₙ)`, `liminf tₙ ≥ t`, and `iₙ − φ(iₙ) ≥ rn − 1`. Step 2: along a subsequence
  `tₙ → t'`, item (4) gives a cone time `t'` with `[v(t),t] ⊆ [v(t'),t'] ⊆ [α,β]`; (M4) makes it
  `⊆ I`, maximality and (M5) give `t' = t`.
* `ConeLimit2b.lean`: `FT`, `InNI`, `IsMaxFT`, `maxF_exists`, `maxF_unique`, `Imported.MaximalRegular` (M1–M5). Next: the convergence proof of item (2) (`cone_limit_2`).
* `ConeLimit2c.lean`: `tMax`, `tMax_eq`, `maxF_contains`. Next: `lower_step` and `cone_limit_2` (convergence), then `thm_cone_limit` combining (1)–(4).
* `lower_step` (Step 1 of item (2)) done. Next: `cone_limit_2` (Step 2 by subsequences, item (4), maximality, M4, M5) and `thm_cone_limit`.

### Run 4 (cont.): **Theorem `thm-cone-limit`** (`ConeLimit.lean`, `thm_cone_limit`)

All four items, with `𝒬 = ℚ`, conditional on the imports of `thm-no-burger-conv` and on
`ConeTimeExists`, `SheffieldCoupling`, `Recouple`, `ConeRegular`, `MaximalRegular`.
* Item (2) (`cone_limit_2`, `ConeLimit2c.lean`): `tMax`, Step 1 `lower_step` (via `ιₙ^{a,r}`,
  items (3), (4) and laminarity), Step 2 by subsequences (Bolzano–Weierstrass on `[c, β]`,
  item (4), (M4) rational endpoints, (M5) distinct `v`, maximality).
  FAITHFULNESS: the import `MaximalRegular` includes (M5) "distinct cone times have distinct
  `v_Z`", which the paper's "by maximality `t' = t`" uses implicitly when `v_Z(t') = v_Z(t)`.
* Item (4) is stated with `u_{Zⁿ}((i−1)/n)` instead of `φ_*(i)/n` (they differ by `O(1/n)`).
Remaining in §6: `prop-cone-limit-no-burger`. Then Appendix A and §2 (`thm-loop-limit`).

User accepted the §6.2 imports (SheffieldCoupling, Recouple, ConeTimeExists, ConeRegular, MaximalRegular, RenewalTauberian) on 2026-11-29 and asked to continue.

**`prop-cone-limit-no-burger` assessment (not started).** Its statement involves a new limit
object, the correlated Brownian motion on `(−∞, 0]` conditioned to stay in the quadrant until time
`−1` backward, and convergence of the conditioned words' paths on all compacts of `(−∞, 0]`.
`thm-no-burger-conv` (proved) covers only `[−1, 0]`; `Imported.MeanderLimit` provides the meander
law only on `[−1, 0]`. The paper's proof extends to `(−∞, 0]` by conditioning on the initial piece
`X(−ζn, 0)`, uses convergence of the conditional law of the past given it (the content of the
false-as-stated `prop-cond-law-conv` / `prop-Z-cond-limit` in Prokhorov form), Skorokhod twice, and
"it follows as in the proof of `thm-cone-limit`". A faithful formalization needs: a construction
(or import) of the conditioned process on `(−∞,0]`, the extension of `thm-no-burger-conv` to
`(−∞, 0]` (provable with the §5 machinery plus `burger_limit` on longer windows), a conditioned
coupling import, and the conditioned analogue of `F_conv`. Paused here for a scope decision.

### Run 5: **Corollary `prop-cone-limit-no-burger`** (user: "Do the corollary properly", 2026-11-29)

Route (decided autonomously, per the standing instruction):
* Conditioning event `Jp n = {X(1−n,0)` burger-free`}` (the convention of `no_burger_conv`; the
  paper's `{J > n}` is its translate by one site). Conditioned law `(mu p)[|Jp n]` on two-sided
  words; only `X_i, i ≤ 0`, matter.
* Limit `Ẑ = Zhat M w`: `M` (law `M̂`, the limit of `no_burger_conv`, `IsMeanderLaw`) on `[−1,0]`,
  followed backward by `M(−1) + w(·+1)`, `w = ZB B p` an independent correlated Brownian motion
  (Markov property of the conditioned process at time `−1`). `CondCoupling p` packages a
  coupling with `Zⁿ → Ẑ` uniformly on every `[−T, 0]`.
* Item (1): convergence in law on every `[−T,0]` proved from `no_burger_conv`, the independence of
  `X_{≤ −n}` from the conditioning window, Sheffield's coupling for the far part, and the
  conditional few-`F` bound (the near path depends on the far past only through unmatched `F`s);
  `Imported.CondSkorokhod` (Skorokhod's representation + transfer) then gives a coupling.
* Item (3): new bounded-density transfer: for events of `X_{≤ −⌊ζn⌋}`,
  `P(A | Jp n) ≤ q + P(A)/ρ` (from `reverse_cond_reg`, `top_bound`, independence). With it the
  strong-Markov step of `F_conv` transfers to the conditioned law for stopping indices
  `≤ −ζ n`; truncation at `−ζ` handles times near `0`. `Imported.CondRecouple` (Skorokhod for
  countably many functionals) gives a.s. convergence.
* Items (2), (4): the pathwise arguments of `cone_limit_2/4`, applied to `extUp Ẑ` (equal to `Ẑ`
  on `(−∞,0]`, increasing afterwards so it has no cone times in `(0,∞)`), with imports
  `Imported.CondConeRegular`, `Imported.CondMaximalRegular` (a.s. path properties of `Ẑ`, the
  analogues of `ConeRegular`, `MaximalRegular`).
FAITHFULNESS: item (2) is stated for `β < 0`: for `β = 0` the paper's step "endpoints of `I` are
not cone times" fails (`0` is a.s. a cone time of `Ẑ`), and the claim can fail when `v_Ẑ(0) ∈ (α, a]`.

**Done: Corollary `prop-cone-limit-no-burger`** (`CondConeLimit.lean`, `cone_limit_no_burger`),
all four items, `𝒬 = ℚ`, no `sorry`, axioms propext/Classical.choice/Quot.sound.
Files: `CondDefs` (`extUp`, `Zhat`, `IsMeanderLaw`, `CondCoupling`, `tauValN`, cone-time
congruence lemmas), `CondTransfer` (`transfer_J`, `cond_transfer`), `FConvCoreK`
(`fconv_core_k` with margin `κ`, `fconv_lower`), `CondPaths` (`glueC`, `RcT`, measurable version
`ZhT` of `Ẑ`), `CondFConv` (`F_conv_cond`), `CondNear` (`Zfull_split`, `glue_split`, `Xf`,
`nearF`, `card_diff_le`, `near_flat_close`), `CondLaw` (`freeze`, `cond_few_F`, `coupling_err`,
`cond_conv_law`), `CondDet` (`cond_item4`, `cond_item4_ev`, `lower_step_c`, `cond_item2`).
* Item (1) **in law is proved** (`cond_conv_law`): no import beyond those of `no_burger_conv` and
  a Sheffield coupling; only the Skorokhod step is imported (`Imported.CondSkorokhod`).
* Item (3) **in probability is proved** (`F_conv_cond`) in any `CondCoupling`; the a.s. version
  uses `Imported.CondRecouple` (Skorokhod for countably many functionals).
* New a.s. path-property imports for `Ẑ` at negative times: `Imported.CondConeRegular` (H1–H4),
  `Imported.CondMaximalRegular` (M1–M5, `β < 0`, `q < 0` in M4).
ROUTE NOTE: the paper conditions on `X(−ζn, 0)` and invokes convergence of the conditional law
of the past (the false-as-stated `prop-cond-law-conv`). We instead (a) for the law of `Ẑⁿ`,
condition on the whole window `X(1−n, 0)` (the far word `X_{≤−n}` is independent of it) and use
`no_burger_conv` plus few `F`s; (b) for the stopping times, use the bounded-density transfer
`P(A | Jp n) ≤ q + P(A)/ρ` for events of `X_{≤ −ζn/2}` (from `prop-reverse-cond-regularity` and
`top_bound`), with truncation at `−ζ`.
FAITHFULNESS: conditioning `Jp n` (translate of `{J > n}` by one site, as in `no_burger_conv`);
item (2) for `β < 0` only; item (4) with `u_{Zⁿ}` in place of `φ_*`; cone-time data of `Ẑ` via
`extUp Ẑ` (equal on `(−∞,0]`).
§6 is complete. Remaining: Appendix A, then §2 (`thm-loop-limit`).

### Run 5 (cont.): **Appendix A**

* `AppAF.lean`: ancestor-free times `AF`, **Lemma `prop-I-af`** (`af_of_first`, with
  `order_appended`: an unfilled order of `X(a,j)` survives in every `X(k,j)`), the exact
  last-renewal identity `Σ_{i≤N} P(i AF) P(I > N−i) = 1` (`renewal_identity_AF`),
  `P(i AF) = P(P > i)` (`measure_AF`), and **`prop-P-reg-var` given `prop-I-reg-var`**
  (`P_reg_var_of_I`) through `Imported.RenewalTauberian` (already accepted; the convolution
  identity is symmetric, so the same import serves). Route note: the paper uses Dynkin–Lamperti
  and its converse; the Tauberian import has the same content.
* Remaining for Appendix A: `thm-no-order-conv` (the mirror of §4–§5 for `{X(1,n)` has no
  orders`}`: `prop-ancestor-symmetry`, `prop-ancestor-reg`, the cell argument), then
  `prop-I-reg-var` (mirror of `RVMain`), then `thm-cone-limit-forward`.

**Plan for `thm-no-order-conv` (mirror of §4–§5; decided autonomously).** No exact symmetry
reduces it to `no_burger_conv` (the time-reversed dual of `F` would be a "flexible burger", not a
letter of the model), so the chain is redone for `{I > n} = {X(1,n)` has no orders`}`, read
forward. Under `{I > n}` every `F` of `X(1,n)` is matched inside the window, so `Zⁿ|_{[0,1]}`
is a function of the window letters (the paper's "slightly easier"). Files (suffix `O`):
1. `AppExc`: pre-burger times, `φ̄`, laminarity (observation 3: nested, right endpoints may
   coincide), `P_n` (largest `k ≤ n` with `X(−k,−1)` free of orders), translation lemmas.
2. `AppSym*`: **`prop-ancestor-symmetry`** (counting lemma for pre-burger intervals; the walk event
   `Ga`, BM support, `prop-infinite-F` for orders).
3. `AppRegSub`: forward `prop-F-regularity-subsequence` (`a'_m(ε) = P(E'_m(ε) | I > m)`,
   `E'_m(ε)` = at least `ε√m` burgers of each type in `X(1,m)`).
4. `AppStack*`: forward stack words (`compA`/`noBurger_imp`/`cO_comb` mirrors: a future word
   with at most `h_b` orders of type `b` keeps `X(1,n)` order-free, etc.), transfers for positive
   times (imports applied to the permuted Brownian family `B ∘ σ`, `σ = (0 2)(1 3)`, which turns
   positive times into negative ones), `pos_stack`/`top_bound`/`bottom_bound` mirrors.
5. `AppReg`: `prop-F-induct` mirror and **`prop-ancestor-reg`**.
6. `AppPos`, `AppUpper`, `AppInit`: mirrors of `FPos`, `UpperReg`, `InitialReg`.
7. `AppNB*`: the cell argument; **`thm-no-order-conv`**.
8. `AppRV`: **`prop-I-reg-var`** (mirror of `RVMain`), then `P_reg_var` unconditional.
9. `AppConeFwd`: **`thm-cone-limit-forward`**.
* `AppExc.lean`, `AppSym.lean`: **Lemma `prop-ancestor-symmetry`** (`ancestor_symmetry`), no new
  imports. Pre-burger intervals `AppB X i k` (`X_{k+1}` a burger, `X(k+1, i−1)` order-free, i.e.
  `i ≤ φ̄(k)`), laminarity from `order_appended`, the counting lemma `count_badB`, the
  time-reflected walk event (`PsiR`; positivity by the support theorem for `fPath ∘ neg`),
  `φ̄ < ∞` a.s. from `prop-infinite-F` for `F`s, no-order times from `infinite_noOrder`.
  Convention: `A_n(ε)` is stated with the pre-burger time `KinB X 0 n = −P_n − 1`.
* `AppKReg.lean`: `few_orders_small` (forward words rarely have `< c√m` orders of a type; via the
  walk bound `−D_b ≤ cO_b + cF`, few `F`s, and `Imported.MinCDFCont` for `Bs B`), `K_regB`
  (analogue of `prop-K-regularity`; the forward `incl_pastB` needs no condition on `F`s).
* `AppRegSub.lean`: `regSubB` (analogue of `prop-F-regularity-subsequence`): arbitrarily large `m`
  with `q₀ P(I > m) ≤ P(E_m(ε))`, `E_m(ε)` = `X(1,m)` order-free with `≥ ε√m` burgers of each
  type. Next: the analogue of `prop-F-induct` (needs forward `pos_stack`/`top_bound`/
  `bottom_bound` and the stack transfers for positive times) and **`prop-ancestor-reg`**.
  **Design for the remaining `prop-ancestor-reg` chain (forward stack argument).** Past word
  `X(1,m)` (no orders, `h_b` burgers of type `b`), future word `X(m+1,n)`:
  sufficient: `cO_b(fut) + cF(fut) ≤ h_b ∀b ⇒ X(1,n)` order-free (`XA.compB`); necessary:
  `X(1,n)` order-free `⇒ cO_b(fut) ≤ h_b` (`AO.noOrd_uv`); burgers of `X(1,n)` are
  `≥ h_b + cB_b(fut) − cO_b(fut) − cF(fut)` (`XA.foldC`). Walk: `cO_b(X(1,L)) ≤ −min_{j≤L} D_b(j)`
  `+ …` and `−D_b(j) ≤ cO_b + cF` (`AO.neg_dB_le`). Continuum statements for positive times come
  from the negative-time imports (`MeanderUniform`, `MinCDFCont`, `BMSupport`) applied to
  `XA.Bs B` (`XA.Zlimit_neg`, `AO.Bs_Bs`: the positive half of `Z(B)` is the negative half of
  `Z(Bs B)` reflected). Files to write: `AppStack` (forward analogues of `StackWords`,
  `StackCont` transfers `T1/T2` for windows `X(1,L)` and test functions on `[0,1]`, `StackCore`'s
  `core`), `AppPosStack` (`pos_stackB`, `top_boundB`, `bottom_boundB`), `AppReg` (`F_inductB`,
  **`ancestor_reg`**).
  Forward discrete events (window `w = X(1,L)`): `LowWB L a δ = {∀b, cO_b(w)+cF(w) ≤ a_b√L ∧
  δ√L ≤ cB_b(w) + a_b√L − cO_b(w) − cF(w)}`, `UpWB L a = {∀b, cO_b(w) ≤ a_b√L}`. Transfers
  `T1B`/`T2B` use the reflected path `refl (ZnPath L X 1)` (`refl γ = γ ∘ (t ↦ −t)`), the existing
  test functions `PhiLow`/`PhiUp` and continuum sets `Klow`/`K2` (negative times), and
  `nuZ P' (Bs B) p` in place of `nuZ P' B p` (`Zlimit_neg`). Needed walk facts: `cB_b(X) − cO_b(X)
  ≥ D_b(L)` (`cB_window_Y`, `cO_window_le_Y`), `−D_b(j) ≤ cO_b + cF` (`neg_dB_le`), and the forward
  Lindley bound `cO_b(X(1,L)) ≤ max_k (−D_b(k))⁺ + …` (to prove, via `cO_window_le_Y`).
* `AppStack.lean`: forward Lindley bound `lindleyO`, `cO_le_of_walk`, `cB_sub_cO_ge`, reflection
  `refl`/`reflT` with `integral_reflT` (positive half of `Z(B)` ↦ negative half of `Z(Bs B)`),
  events `LowWB`/`UpWB`, transfers **`T1B`** (`nuZ (Bs B) (Klow w δ κ) − η ≤ P(LowWB L (w+2κ) δ)`)
  and **`T2B`** (`P(UpWB L w) ≤ nuZ (Bs B) (K2 (w+2κ)) + η`). Next: `coreB` (copy of `PS.core`
  with `T1B`/`T2B` and the continuum lemmas of `StackCore` for `Bs B`), then `AppPosStack`.
* `AppCore.lean`: **`coreB`** (the uniform estimate for forward windows; mechanical copy of
  `PS.core` with `T1B'`, `T2B'` and the continuum lemmas applied to `Bs B`). Next:
  `AppPosStack.lean` = forward `lower_C`/`upper_C` (past `C` on `[1,m]` with `X(1,m) = r`
  order-free, future `X(m+1,n)` translated to `X(1,L)`, `L = n−m`, via `XA.compB`, `XA.foldC`,
  `AO.noOrd_uv`), then `pos_stackB`, `top_boundB`, `bottom_boundB` (copies of `PosStack` with
  `coreB`; the `T3` analogue for `{cO_b(X(1,L)) ≤ c√L}` needs a forward one-coordinate transfer),
  then `AppReg.lean` = `F_inductB`, **`ancestor_reg`** (copy of `FReg`).
* `AppPosStack.lean`: forward `lower_CO`/`upper_CO`, **`pos_stackB`**, **`top_boundB`**, the
  one-coordinate transfer `T3B`, **`bottom_boundB`** (no `F` condition on the past: it is
  order-free). Next: `AppReg.lean` = copy of `FReg.F_induct`/`F_regularity` with `JnO`, `EnO`,
  `EfO`, the cell decomposition by `X(1,m) = r` (mirror of `Rr`/`RS`/`sum_compare` for windows
  `X(1,m)`), `regSubB`, `pos_stackB`/`top_boundB`/`bottom_boundB`, `X_asymp_noOrder`
  (`P(I > n) ≥ c n^{−μ−ε}`); no few-`F` event is needed. Gives **`prop-ancestor-reg`**.
* `AppReg.lean`: `F_inductB` and **Proposition `prop-ancestor-reg`** (`ancestor_reg`): for every
  `q > 0` there is `ε₀` with `P(E_n(ε)) ≥ (1−q) P(I > n)` for `ε ≤ ε₀`, `n` large. Conditional on
  Shimura, `BMSupport`, `MeanderUniform`, `MinCDFCont` (no new imports). Next: the §5 cell
  argument for **`thm-no-order-conv`** (mirrors of `FPos`, `UpperReg`, `InitialReg`, `NB*`; the
  meander import for positive times via `Bs B`), then `prop-I-reg-var` (mirror of `RVMain`),
  then `P_reg_var` unconditional, then `thm-cone-limit-forward`.
* `AppICompare.lean`: **`I_compare`** (analogue of `prop-J-compare`: `P(I > Nn) ≥ (cN^{−μ} − η)
  P(I > n)`), via `ancestor_reg`, `lower_CO`, `T1_upB`, `u_lower` for `Bs B`. Next: `AppFPos`
  (mirror of `FPos`: `P(∃ i ∈ [n, Nn], X(−i,−1)` order-free`) ≥ b`, renewal identity for
  backward no-order times `Ev'_i ∩ Ev'_j = Ev'_i ∩ {X(−j,−i−1)` order-free`}` via `reduce_uv`),
  `AppUpper` (mirror of `UpperReg`, Sheffield's `wordlength`), `AppInit` (mirror of
  `InitialReg`), then the `NB*` cell argument.
* `AppFPos.lean`: **`F_posB`** (analogue of `prop-F-pos`: `P(∃ i ∈ [n, Nn], X(−i,−1)` order-free`)
  ≥ b`), the `F_pos` proof with `EvO`, `renewal_EvO`, `I_compare`, `X_asymp_noOrder`. Next:
  `AppUpper` (mirror of `UpperReg`), `AppInit` (mirror of `InitialReg`), then `NB*`.
* `AppUpper.lean`: **`upper_regB`** (analogue of `prop-upper-regularity-subsequence`), with the
  dual length inequality `length_reduce_le'` (`|𝓡(u)| ≤ |𝓡(uv)| + |𝓡(v)|`). Next: `AppInit`
  (mirror of `InitialReg`), then the `NB*` cell argument for `thm-no-order-conv`.
* `AppInit.lean`: **`initial_regB`** (analogue of `prop-initial-reg`, with `GmO m ζ n` = `I > m` and
  `|X(1,j)| ≤ ζ√n` for `j ≤ m`), the `initial_reg` proof with `upper_regB`, `ancestor_reg`,
  `lower_CO`, `T1_upB` and `u_lower` for `Bs B`. Next: the `NB*` cell argument for
  `thm-no-order-conv`. Route: condition on the near word `X(1,m)` (no orders, so no few-`F`
  condition is needed); the far word `X(m+1,n)` is `tr m X` on `[1, n−m]`; sandwich
  `LowWB L g 0 ⊆ {I > n} ⊆ UpWB L (g + 2d)` (F slack on the far side, killed by `tendsto_bad` as in
  `T1B`); test function `F ∘ negHalf ∘ refl` on `Zⁿ`, so that the limit is the meander of `Bs B`.
* **Theorem `thm-no-order-conv`** (`AppNBThm.lean`, `no_order_conv`), conditional on the
  imports of `thm-no-burger-conv` minus `BMNotAtMin` (not needed forward), with
  `Imported.MeanderLimit` applied to `Bs B`. Files:
  - `AppRevCond`: `reverse_cond_regB` (Bayes with `top_boundB`/`bottom_boundB`; no few-`F` event).
  - `AppNBPath`: `Zn_splitO` (split of `refl Zⁿ` at `−m/n`), `Dm_boundsO` (on `X(1,m)` order-free,
    `D_b(m) = cB_b` exactly), `past_boundO`, `path_compareO` (error `3ζ + d + 7/√n`, no `cF` term).
  - `AppNBIPath`: **route decision.** Forward, the path of the far word `τ_m X` depends on the near
    word through those `F`s of the far word that are unmatched inside it (they are resolved by
    near burgers), so it is not independent of the cell. We compare with the **intrinsic path**
    `IPath L X` (linear interpolation of the net counts `cB − cO` of `X(1,k)`, `k ≤ L`), which
    depends only on `X_1..X_L`; on `[−1,0]` it is within `max_k cF(X(1,k))/√L = cF(X(1,L))/√L` of
    `refl Zᴸ` (`IPath_close`, `cF_window_mono`), small off `BadF` (`tendsto_BadF`). Also
    `integral_indep_fin` (finite-coordinate independence for integrals), `ThetaF_close`,
    `negOnly_ThetaF`.
  - `AppNBTransfer`: weighted transfers `WT_lowerB`/`WT_upperB` for `IPath` (via `burger_limit` for
    `reflT (Φχ)`, `incl_lowB`/`incl_upB`, `IPath_close` off `BadF`).
  - `AppNBCell`: sandwich `I_of_far`/`far_of_I`, `integral_futureO`, `cell_estimateB` (extra error
    `κ + η` from `BadF`, independent of the cell).
  - `AppNBThm`: `nb_keyB`, **`no_order_conv`**: `E[F(negHalf (refl Zⁿ)) | X(1,n)` order-free`] →
    ∫ F dM̂` for bounded 1-Lipschitz `F`. FAITHFULNESS: stated for the reflected path on `[−1,0]`
    (= `Zⁿ|_{[0,1]}` read backward), so `M̂` is the meander law of `Bs B`.
  Next: `prop-I-reg-var` (`AppRVPre`, `AppRVRatio`, `AppRVMain`: mirrors of `RVBasic`/`RVCells`,
  `RVRatio`, `RVLimit`/`RVMain`; the endpoint is exact forward, so no few-`F` step), then
  `P_reg_var` unconditional, then `thm-cone-limit-forward`.
* **Lemma `prop-I-reg-var`** (`AppRVMain.lean`, `I_reg_var`): `P(I > ca)/P(I > a) → c^{−μ}`.
  Files: `AppRVPre` (`no_order_conv_cont` via portmanteau; `lower_cellO`/`upper_cellO` with the
  far word `τ_n X`; `endpointO`: `√n (refl Zⁿ)_b(−1) = cB_b(X(1,n))` exactly; `tail_boundO`),
  `AppRVRatio` (`ratio_keyB`, no few-`F` step since the endpoint is exact), `AppRVMain`
  (`ratio_limitB`, multiplicativity, `f_lowerO` from `I_compare`, `f_upperB` from `upper_regB` and
  independence of `X(1,M)` and `X(M+1,KM)`, `u_upper` for `Bs B`).
* **Lemma `prop-P-reg-var` (unconditional on `prop-I-reg-var`)** (`AppRVMain.lean`, `P_reg_var`):
  `P(P > ca)/P(P > a) → c^{μ−1}`, from `I_reg_var` and `P_reg_var_of_I` (`RenewalTauberian`).
  Standard axioms only.
  Next: **`thm-cone-limit-forward`**. Plan (decided autonomously):
  - Continuum side by reflection `R Z (s) = Z(−s)`: forward cone times of `Z` are cone times of
    `R Z` at `−t`, `v̄_Z(t) = −v_{RZ}(−t)`, `ū_Z(t) = −u_{RZ}(−t)`, `τ̄^{a,r}(Z) = −τ^{−a,r}(RZ)`,
    and `R (ZB B) = ZB (Bs B)` a.s., so `ConeTimeExists`, `ConeRegular`, `MaximalRegular` applied
    to `Bs B` give the forward path properties (no new imports).
  - Discrete side: pre-burger times `i` with `φ̄(i) − i ≥ rn − 1` (`IsetB`, window events, so
    they depend only on `X_{>i}`); `ῑₙ^{a,r}` its greatest element `≤ an`.
  - `F_convB` (forward `prop-F-conv`): backward scan from `an`; the approximate forward cone
    condition at `j` is stated with window net counts of `X(j+1, ·)` (finitely many coordinates
    after `j`), so the stopping events and the "late burger" event before `j` are independent
    (`indep_inter`, no strong Markov); a global few-`F` event (all windows in `[−Kn, Kn]` have
    `cF ≤ n^ν`, from `few_F_of_shimura` and a union bound) relates window counts and `Zⁿ`.
    `late_B`: renewal for no-order indices backward, with `I_reg_var` in place of `J_reg_var`.
  - Joint coupling through `Imported.Recouple` with the backward and forward functionals; items
    (6)–(8) by the arguments of `cone_limit_2`, `cone_limit_4` with `laminarB`, the forward
    analogue of `cone_discrete`, and `prop-cone-conv` applied to `R Zⁿ → R Z`.
* `thm-cone-limit-forward` in progress. Files so far:
  - `AppLateB` (compiles): `Bt` (B-indices), renewal, **`late_B`** (analogue of `prop-late-F`,
    from `I_reg_var` and the generic `Wsum` lemmas of `LateF`).
  - `AppLateBB` (compiles): `burgers_many` (no `F` correction backward: `cB ≥ −D_b` exactly),
    `LBe`, **`lateB_burgers`** (observation 1 forward).
  - `AppFConvB1` (compiles): `reflZ`, `coneRB`, `tauSetB`, `tauZB = −tauZ (reflZ Z) (−a) r`,
    `IsetB`, `tauCloseB`, `condW` (window net counts after `j`, finitely many letters), `SjB`,
    `walk_net`, `condW_of_IsetB`, `cO_le_of_walk_shift`, `orders_prefix_gen`, `excursion_ext`.
  - `AppFConvB2` (compiles): **`fconv_coreB`** (deterministic core, continuum in reflected
    coordinates `Z' = reflZ Z` so `Mf`/`ZbarProp` are reused).
  - `AppFewG` (compiling): `FewGe`, **`fewG`** (all windows in `[−Kn,Kn]` have `cF ≤ n^ν` whp).
  - `AppFConvB3` (written, not compiled): `ae_ZB_Bs` (`ZB (Bs B) = reflZ (ZB B)` a.s.),
    `markovB` (finite-coordinate independence of `SjB` and the shifted `LBe`), **`F_convB`**.
  - `AppConeFwd8` (written, not compiled): `IsConeTimeB`, `vZB`, `uZB` (by reflection),
    `pre_burger_cone`, **`cone_limit_8`** (item (8), generic `prop-cone-conv` lemmas on reflected
    paths, `ConeRegular` for `Bs B`).
  Remaining: item (6) (`AppConeFwd6`: maximal pre-burger times via `laminarB`, `tMaxB`,
  `lower_stepB`, `cone_limit_6` with `MaximalRegular` for `Bs B` on reflected intervals), the
  joint coupling (`Recouple` with backward `tauVal` and forward `tauValB` functionals, interleaved
  by parity) and the assembly `thm_cone_limit_forward` (items (1)–(4) as in `thm_cone_limit`, plus
  (6)–(8)).
  - Update: `AppFewG` and `AppFConvB3` compile: **`F_convB`** (forward `prop-F-conv`) done.
    Written: `AppConeFwd8` (item 8), `AppConeFwd6a` (`FTB`, laminarity, `exit_coord`,
    `vZB_bounds`, `IsMaxFTB`, `maxB_tie`, `tMaxB` = least tied maximal time), `AppConeFwd6b`
    (`lower_stepB`), `AppConeFwd6c` (`cone_limit_6`), `AppConeFwd` (`tauValB`, joint re-coupling
    `cone_limit_137` with backward/forward functionals interleaved by parity, `cone_limit_7`,
    **`thm_cone_limit_forward`**). Compiling in order.
* **Theorem `thm-cone-limit-forward`** (`AppConeFwd.lean`, `thm_cone_limit_forward`): one
  coupling satisfying items (1)–(4) of `thm-cone-limit` and (6)–(8). Conditional on exactly the
  imports of `thm_cone_limit` (the forward continuum facts come from `ConeTimeExists`,
  `ConeRegular`, `MaximalRegular` applied to `Bs B`, whose path is a.s. the reflection of `Z`).
  Full `lake build` clean, no `sorry`, standard axioms only.
  FAITHFULNESS: forward cone data are defined by reflection (`IsConeTimeB`, `vZB` = v̄, `uZB` = ū,
  `IsMaximalConeTimeB`), as the paper's Definitions `def-cone-time-forward`/`def-maximal-forward`
  state; items (6)–(8) are stated with v̄, ū (the paper writes v, u, evidently meaning v̄, ū);
  `t̄ₙ` takes the least of possibly tied maximal pre-burger times (ties share φ̄, `maxB_tie`);
  `τ̄ₙ` uses the junk value `a + 1` instead of `−∞`; item (8)'s `liminf > 0` is read as
  "eventually `≥ δ > 0`".
**Appendix A is complete.** Remaining: §2 (`thm-loop-limit`), deferred: it needs FK planar-map
infrastructure (maps, loops, the bijection with words) that exists neither in Mathlib nor in the
Sheffield library.

## §2: `thm-loop-limit` (started 2026-12-01)

Route (decided autonomously). Two layers.
* **Layer A (word side, §2.4).** Every object of `thm-loop-limit` is defined directly from the word
  `X`, using the characterizations of Lemmas `prop-cone-loops-discrete`–`prop-discrete-components`:
  - the root chain: `F`-times `i` with `φ(i) ≤ 0 ≤ i`;
  - the switch times `ιⱼ`: the last element of a run of equal directions. Each is followed by
    `θⱼ`, the first element of the next run, and `θ̃ⱼ = φ(θⱼ)`;
  - `Iⱼ` and `Θⱼ`: maximal `F`-times in `(θ̃ⱼ, θⱼ)`, classified by whether `φ_*(i) < θ̃ⱼ`;
  - areas `i − φ(i)` and lengths `|X(φ(i), i)| + 1`;
  - `Area(M^∞) = θ − θ̃ − Σ_{Iⱼ}(i − φ(i))` and `Area(M^in)`.
  The probabilistic content (Lemmas `prop-inner-conv`, `prop-outer-conv`, `prop-all-bubble-conv`,
  `prop-bubble-sum` and the proof of the theorem) is then proved from `thm_cone_limit`.
  - Continuum side: the root chain of cone times `t` with `v(t) < 0 < t`. A run start `σ` is a
    root cone time whose predecessor in the chain `τ` exists and has the opposite direction.
  - The paper's ordered sequence `{σⱼ}_{j∈ℤ}` is taken as a hypothesis: any strictly increasing
    `σ : ℤ → ℝ` onto the run starts.
  - Brownian path facts the paper uses without proof become `Imported.LoopRegular`:
    - Lebesgue-a.e. point of a cone interval lies in a maximal sub-cone interval;
    - distinct cone times have distinct lengths `t − v(t)`;
    - `u(t) ≠ v(s)`.
* **Layer B (map side, §2.1–2.3).**
  - Construct the planar map from the word, in the mating-of-trees form:
    - the edges of `Q` are `ℤ`, so `λ = id`;
    - the primal and dual vertices are the contour classes of the hamburger and cheeseburger
      stacks;
    - the quadrilaterals are the matched pairs;
    - `S` and `S*` are determined by the burger type and the `F` replacements.
  - Define FK loops, simple cycles and complementary components on it.
  - Prove Lemmas 2.2–2.7, which identify them with the Layer A objects.
* **Layer A done** (2026-12-01): **`thm_loop_limit_word`** (`LoopThm.lean`). For any coupling
  satisfying the conclusion of `thm-cone-limit`, a.s., for every enumeration `σ : ℤ → ℝ` of the
  run starts there is an index shift `bⁿ` such that, for each `j`:
  - `eqn-component-conv` holds for the `k`-th component, for every `k < #Σⱼ`;
  - `eqn-full-conv` and `eqn-in-conv` hold.

  `thm_loop_limit_word'` combines it with the coupling of `thm_cone_limit`. Standard axioms only.

  Imports added: `Imported.LoopRegular` (`runs`, `cover`, `lengths`, `u_ne_v`; see `LoopCont`).

  Files:
  - `LoopDefs`, `LoopCont`: definitions and continuum lemmas;
  - `LoopWord`: walk lemmas, `|X(φ(i), i)| = d_c(φ(i)) − d_c(i − 1)`, the walk at `φ_*`;
  - `LoopGood`: per-realization bundle; directions, `φ_*/n → u`, lengths;
  - `LoopInner`, `LoopShift`: `prop-inner-conv`, `prop-outer-conv`, index shift;
  - `LoopBubble`: `prop-all-bubble-conv`, approximation and covering;
  - `LoopSum`: `prop-bubble-sum`;
  - `LoopArea`: `eqn-full-conv`, `eqn-in-conv`;
  - `LoopComp`: `eqn-component-conv`;
  - `LoopThm`: assembly.

  Route notes.
  - `prop-inner-conv` and `prop-outer-conv` are proved in one step.
    - The maximal `F`-time `Iₙ` around `0` in a rational interval approximating `τⱼ` (item 2)
      and the stopping time `ιₙ^{0,r}` with `σⱼ = τ^{0,r}` (item 3) are, eventually, a switch
      time and its successor in the root chain.
    - Consecutive switch times are eventually consecutive. A switch time in between would
      converge to a direction change inside the run `[σⱼ, τⱼ₊₁]`, contradicting `runs`.
  - The area sums use the sandwich of `LoopSum`. The covering of the paper's proof is replaced
    by `HasSum` of the maximal lengths.

  FAITHFULNESS.
  - `Σⱼ^in` is the set of elements of `Σⱼ` in the direction opposite to `σⱼ`. The paper's §1.3
    says "same direction", which contradicts Lemma `prop-discrete-components` and the formula
    for `M^{in}` in its own proof.
  - `Σⱼ` and `Tⱼ` use the open interval `(v(σⱼ), σⱼ)`, as in §2.4. §1.3 writes the closed
    interval, under which `Σⱼ = ∅`.
  - The ordered sequence `{σⱼ}` is a hypothesis: any strictly increasing enumeration of the run
    starts.
  - `k` is counted from `0`, and the statement is made for `k < #Σⱼ` (the paper implicitly
    assumes `Σⱼ` is infinite).
  - `bⁿ` is the number of switch times before the approximant of `τ₀`. The paper only asserts
    existence and gives a specific choice.
  - The discrete objects (`ιⱼ`, `θⱼ`, `Iⱼ`, `Θⱼ`, `Area(M^∞)`, `Area(M^in)`, `U_{j,k}`, `Len`) are
    the paper's word characterizations of Lemmas
    `prop-cone-loops-discrete`–`prop-discrete-components`.
  - The indexing `ℓⱼ ↔ ιⱼ` is the enumeration of switch times from `0`, without the parity
    convention for `ℓ₁` (absorbed by `bⁿ`).
  - Layer B, which constructs the FK map and identifies these objects with the map objects, is
    next.

### §2 Layer B blueprint (decided autonomously, 2026-12-01)
The infinite-volume map is built from the word, as the inverse of Sheffield's bijection
(the paper's §2.1 and [chen-fk, Prop. 9]). The theorem only uses "the map corresponding to `Xⁿ`",
so this is faithful. Its identification with the Benjamini–Schramm limit is not needed.
Assume P2 (`AllM X`) and that every `F` is resolved.
* **Q-edges** are `ℤ`, with `λ = id`.
* **Triangles** of the λ-triangulation are `ℤ`: triangle `k` lies between Q-edges `k−1` and `k`
  and carries the symbol `X_k`.
* **Quadrilaterals** are the matched pairs `(m, o)`, indexed by the burger `m`.
  - Type: `btype X m`.
  - Fictional: `X_o = F`.
  - `S`-quad: `(H, not F)` or `(C, F)`. Otherwise it is an `S*`-quad.
* **Vertices.**
  - The primal vertex of Q-edge `k` is the contour class of `k` for the walk `d_H`:
    `k ~ k'` iff `d_H(k) = d_H(k')` and `d_H ≥ d_H(k)` between them.
  - The dual vertex is the same with `d_C`.
* **Primal edge of a quad** (each quad is one edge of `M` and one of `M*`).
  - `H`-quad: the primal ends are `p(m−1)`, `p(m)`; the dual ends are `d(m)`, `d(o)`.
  - `C`-quad: the dual ends are `d(m−1)`, `d(m)`; the primal ends are `p(m)`, `p(o)`.
* **Loops** are the orbits of `π` on Q-edges.
  - Normally `π(k−1) = k`.
  - For a fictional quad `(m, o)`: `π(m−1) = o` and `π(o−1) = m`.
  - FK loops are the finite orbits.
* **Regions.**
  - For a simple cycle `C` of `S`-quads, `U(C)` is the set of Q-edges whose dual vertex lies in a
    finite component of `M*` minus the dual edges of `C`.
  - Symmetrically for `S*`-cycles, using primal vertices.
  - A loop `ℓ` disconnects the Q-edge `e` from `∞` iff `e ∈ ℓ`, or both endpoints of `e` lie in
    finite components of `Q` minus `ℓ`.
* **Lemmas to prove:**
  - 2.2, `prop-cone-loops-discrete`. The bubble `[φ(i), i−1]` equals `U(C)` for the cycle `C`
    formed by the quads of the outer orders plus the `F`-quad. Its dual classes are closed,
    because the excursion of `d_c` stays above its endpoints. The outside is connected through
    `λ` and the shared corner `d(m−1) = d(i)`.
  - 2.3–2.8 as in the paper.
  - The map-form `thm_loop_limit` then follows from Layer A.
* **Layer B refined design** (replaces the region definitions above). Everything is indexed by
  `ℤ`.
  - True triangle `t(k)` has the Q-edges `k` and `π(k)`. Its quadrilateral is the one of
    `k + 1`. Its partner triangle across the diagonal is `t(partner k)`, where
    `partner k = mate(k+1) − 1`.
  - Loop permutation: `loopNext k = mate(k+1)` if `k + 1` is an `F` or the burger of a fictional
    quad, and `k + 1` otherwise.
  - FK loops are the finite forward orbits.
  - **Complement of a loop `ℓ`:** the graph on `ℤ ∖ ℓ` with edges `k — π k` and
    `k — partner k`, i.e. adjacency of the true triangles off `ℓ` through a shared edge.
  - **Bounded complementary components** are its finite components. This is the literal meaning
    of the paper's "complementary connected component". Lemma `prop-discrete-components` says
    the paper's cycle-based Definition `def-fk-component` gives the same sets. FAITHFULNESS
    note.
  - `Area(U) = #U` and `Len(∂U) = #{k ∈ U | partner k ∈ ℓ}`, the boundary diagonals.
  - A component is primal iff its boundary quads are `S`-quads.
  - `M^∞ = ℓ ∪` the finite components.
  - `ℓ` surrounds a primal cluster iff its infinite component meets `ℓ` through an `S*`
    diagonal. `M^in` is `M^∞` minus the finite components of the opposite type.
  - **`ℓ` surrounds `𝔢₀`** iff `0 ∈ M^in(ℓ)`. "Surround" in the theorem means the interior. With
    the `M^∞` reading, loops whose dual "fjord" components contain `0` would count as well, and
    Lemma `prop-discrete-outer` would fail.

    Checked on the word `H C H c F F`: there `L(o)` encloses the bubble of the inner `F` on its
    dual side.
  - The loops surrounding `𝔢₀` are ordered by their greatest Q-edge (nesting order).
  - Bridging facts:
    - every finite orbit is `L(o) = [φ(o), o−1] ∖ ⋃_{maximal sub-bubbles}` for an `F`-time `o`;
    - the finite components of `L(o)` are the `Θ`-bubbles;
    - the infinite component is the outside together with the `I`-bubbles;
    - the loops surrounding `𝔢₀` are the `L(θ_J)`, up to at most 2 exceptional small loops
      (the minimal root element, and the case `X₀ = F`). These are absorbed in `bⁿ`.
* **Layer B progress** (2026-12-01). These files compile with no `sorry`:
  - `MapDefs`: the definitions.
  - `MapLoop`: `π` is injective; `orbit_eq_top` (`L(o)` = top-level set);
    `orbit_finite_iff` (every finite orbit is an `L(o)`).
  - `MapComp1`: bubble and outside connectivity; closure.
  - `MapComp2`:
    - `comp_finite_iff` (bounded components = bubbles without low outer orders);
    - `lowOuter_iff`, i.e. low outer order ⟺ `InI` (`φ_* < θ̃`), via the decreasing matches of
      outer orders.
  - `MapArea`: `card_Icc_decomp`; `Minf_eq`; `card_Minf` (= `areaInf`).
  - `MapArea2`: `link_cases`; `isPrimalComp_iff`; `surrPrimal_iff` (`⟺ fdir o = H`); `Mins_eq`;
    `card_Mins` (= `areaIn`).

  Remaining:
  - `MapLen`: `bdryLen (L o) (bub i) = lenD X i` for `i ∈ Θ(o)`. The boundary consists of `i − 1`
    and the `q − 1` for outer orders `q`, and `|X(φ(i), i)|` is the number of outer orders by P3
    with the segIdx counting lemmas.
  - `MapSurr`:
    - the loops surrounding the root are the `L(θ_J)`, up to at most 2 exceptions (the minimal
      root element; the successor of `0` when `X₀ = F`);
    - `loopSeq (j + b'ⁿ) = L(θ_{j+bⁿ})` eventually;
    - `compSeq (L θ) k = bub (compD X J k)`, through `isBddComp` = bubbles of `ThetaSet`, with the
      same lex ranking.
  - `MapThm`: the map form of `thm-loop-limit` from `LoopThm` (`Good.loop`).
* **§2 complete** (2026-12-01): **`thm_loop_limit`** (`MapThm.lean`), the map form of
  Theorem `thm-loop-limit`. `thm_loop_limit'` combines it with the coupling of `thm_cone_limit`.
  Full `lake build` clean, no `sorry`, standard axioms only. The imports are those of
  `thm_cone_limit` plus `Imported.LoopRegular`.

  Layer B files:
  - `MapDefs`: the FK map encoded by the word;
  - `MapLoop`: FK loops are the `L(o)`;
  - `MapComp1/2`: complementary components; `I` vs `Θ` via `φ_*`;
  - `MapArea/2`: `M^∞`, `M^in`, cluster types;
  - `MapLen`: `Len(∂U) = |X(φ(i), i)| + 1`;
  - `MapSurr/2`: loops surrounding the root, indexing;
  - `MapRank`: component ranks; the identification with Layer A.

  FAITHFULNESS (Layer B).
  - The infinite-volume map is the one encoded by the word, through the inverse of Sheffield's
    bijection. Q-edges are `ℤ`; true triangles, the loop permutation and the `F`-quadrilaterals
    are as in §2.1. Its identification with the Benjamini–Schramm limit [chen-fk, blr] is not
    needed, because the theorem only refers to "the map corresponding to `Xⁿ`".
  - Bounded complementary components are the finite connected components of the complement of
    the loop's triangles. These are exactly the paper's components by
    Lemma `prop-discrete-components`; Definition `def-fk-component` via maximal cycles is not
    formalized separately.
  - "Surround" is `0 ∈ M^in(ℓ)`, the interior. With the `M^∞` reading, Lemma
    `prop-discrete-outer` fails; the counterexample word is `H C H c F F`, recorded above.
  - Loops are ordered by their greatest Q-edge (nesting order). There are at most two exceptional
    small loops (the minimal root element; the successor of `0` when `X₀ = F`); they are absorbed
    in the index shift.
  - Ties between components of equal area are broken by the greatest Q-edge; the paper leaves
    this arbitrary.
  - `Len(∂U)` is the number of diagonals shared by `U` and `ℓ`, i.e. the edges of the boundary
    cycle.

### Run: closing the `prop-X-asymp` / `prop-few-F` gaps (2026-12-05)

The user asked to close the two remaining GMS gaps.

* `FewFCond.lean`: **Lemma `prop-few-F`, conditional form** (`few_F_cond`).
  * For `C ≥ 1`, `ν > μ'`, `k`: there is `D` with
    `P(∃ i ≥ n, N_F(X(1,i)) ≥ i^ν | X(1,n') has no burgers) ≤ D n^{−k}` for all `n ≥ 1` and
    `n' ∈ [n, Cn]`.
  * The proof is the paper's: `P(A|B) ≤ P(A)/P(B)`, using `few_F_of_shimura` with `k + 2` and
    `X_asymp_noBurger` with `ε = 1`.
* `XAsympReg.lean`: **Lemmas `prop-X-asymp` and `prop-X-asymp'` with the regularity conditions.**
  * `X_asymp_R`: the full event `R_n(C)` (`RA`). No burgers, at least `C⁻¹√n` orders of each type,
    at most `C√n` orders in total (`F` included).
  * `X_asymp_RStar`: the full event `R_n^*(C)` (`RB`).
  * `X_asymp'_R`: items 1 and 3 of `R'_n(C)` (`RC`). Every `X(1,i)` has a burger, and
    `|X(1,n)| ≤ C√n`.
  * Route: the block events also bound the total count by `K√L`. The test functional becomes
    `NPU` / `NMU`: it adds `‖γ∘ρ‖ − K`, the sup of the path over the block's time range, which
    `G(C)` bounds by `C`. Walk bounds come from `cO_le_cB_add`, `cB_le_cO_add`,
    `cB_le_of_walk` and `cO_le_of_walk`. The recursion event carries `2K√N`, which is preserved
    because `K√L + 2K√M ≤ 2K√N` when `M ≤ N/4`. The block is set to `∅` for `δ > 1/4`, so
    `assemble` applies unchanged. Base words use cancelling pairs `H h`
    (`baseA`, `baseB`, `baseC`) to keep the count at `O(√N)`.
  * FAITHFULNESS:
    * The constant is "for every `C ≥ C₀`", not "for every `C > 4`". The paper's proof gives
      `R_n(4C+4)` (resp. `R'_n(8C)`) for the `C` of Lemma `prop-bm-cone-asymp`, which holds only
      for large `C` (`GZ_empty`).
    * For `R_n`, `R_n^*` the bound is for all large `n` (`∀ᶠ n`), the meaning of `n^{−μ+o(1)}`.
      `R_1(C) = ∅`, so it cannot hold for all `n`. For `RC` it holds for all `n ≥ 1`.
  * **Finding: item 2 of `R'_n(C)`.** The paper's argument for "`X(1,n)` contains at least
    `C⁻¹√n` orders of each type" has a gap. It needs a walk event with
    `inf (d(i) − d(·)) ≤ −C⁻¹(δ^{k−1}n)^{1/2}` for both coordinates (`item-nonempty-orders'`) and
    asserts its probability is `⪰ δ^{μ'}` "by `eqn-bm-cone-asymp'`". But `eqn-bm-cone-asymp'`
    (and `G(C)`) only constrain the sup and the endpoint, not the running infima. Closed by a
    different route in the follow-up run below.
* Full `lake build` clean, no `sorry`; `few_F_cond`, `X_asymp_R`, `X_asymp_RStar`,
  `X_asymp'_R` depend only on `propext`, `Classical.choice`, `Quot.sound` (conditional on
  `Imported.Shimura43`, `Imported.Shimura2` as explicit premises).

### Run: item 2 of `R'_n(C)` and `(R'_n)^*(C)` (2026-12-05, continued)

The user asked to formalize everything that was left.

* `XAsympReg2.lean`: **`X_asymp'_full`**, all three conditions of `R'_n(C)` (`RCfull`).
  * ROUTE (not the paper's): keep the multi-scale event of `X_asymp'_R` on `[1, ⌊n/2⌋]`
    (`X_asymp'_Q`), then add one block `TDip` on the rest.
  * On `TDip` the path stays near the `3π/2`-cone, so every prefix keeps a burger (`SC θ 1 L`,
    composed by `stepC_incl`). It ends in the first quadrant, and each coordinate dips below `−A` at
    times `1/3`, `2/3` (`NDip`).
  * The dips create `≥ A√L` orders of each type. Only `≤ 2K√M` of them can be matched by the
    prefix's burgers (`cO_uv_ge`).
  * `P(TDip) ≥ q > 0` (`blockDip`), from Theorem `prop-burger-limit` and the support theorem
    (`Imported.BMSupport`, already a premise in Appendix A), applied to the explicit path `fDip`.
* `XAsympRegStar.lean`, `XAsympRegStar2.lean`: **`X_asymp'_star`**, eq. `eqn-X-order-asymp'`, the
  full event `(R'_n)^*(C)` (`RCS`, on `X(−j,−1)`).
  * Moved to `X(1,n)` by stationarity (`measure_RCS`).
  * Multi-scale part (`QS`, `SS`, `stepS_incl`, base words `baseS`, `X_asymp'_QS`): block first,
    recursion after, so the small scales are near `−1`.
  * Block estimate (`blockSU`) on the negative side, from `prop-bm-cone-asymp` with `σ = −1` for
    `B ∘ σ` (as for `R_n`).
  * Condition 2's lower bound uses a negative-time dip block (`TDipS`, `blockDipS`, path `gDip`),
    with the support theorem again.
  * **Finding.** The reversed argument needs few `F`'s in *every* suffix window `X(1−j, 0)`,
    `j ≤ L`, not just in the whole block: an unmatched `F` of a suffix is resolved by `Y` against a
    burger outside it. The paper's "proven similarly" does not address this.
  * Closed with `tendsto_badS`: a union bound over `j` using `few_F_of_shimura` with `k = 4` and
    `ν = (μ' + 1/2)/2 < 1/2` (`coneMu'_lt_half`). The bad event is `O(1/L)`. This uses a variant of
    the block lemma with a general bad event (`block_of_limit_bad`).
* FAITHFULNESS (both): for every `C ≥ C₀` and all large `n`, as in `X_asymp'_R`. Both events are
  empty for `n = 1`.
* Full `lake build` clean, no `sorry`. `X_asymp'_full` and `X_asymp'_star` depend only on `propext`,
  `Classical.choice`, `Quot.sound`. They are conditional on `Imported.Shimura43`,
  `Imported.Shimura2` and `Imported.BMSupport` as explicit premises.
* GMS status: every numbered result of arXiv:1502.00546 is now formalized, including all
  regularity conditions. The cited results remain explicit `Imported.*` premises.

## 2026-12-08 (fix: false premise `Imported.ConeRegular`)
* **Bug.** `ConeReg Z` (H1–H4 of Lemma `prop-cone-conv`, `ConeLimit4b.lean`) stated the level
  avoidance condition H4 for *all* `t`: if `s < t`, `U(s) = U(t)` and `U ≥ U(t)` on `[s, t]`, then
  `U < U(t)` in every left neighbourhood of `s` (and the same for `V`). This is a.s. false for
  Brownian motion: take `s` = argmin of `U` on `[0, 1]` and `t` = first return of `U` to `U(s)`
  after time `1`. Then the hypotheses hold but `U ≥ U(s)` just left of `s`. So
  `Imported.ConeRegular` (a.s. `ConeReg (ZB B p ω)`) and `Imported.CondConeRegular` (a.s.
  `ConeReg (extUp Ẑ)`) were false premises, and every theorem assuming them was vacuous.
* **Fix.** Both H4 conjuncts of `ConeReg` now carry `IsConeTime Z t →` after `∀ t,`, exactly as in
  `FV.fva_ConeRegCone` (gms-fk2-lean). Names are unchanged (`ConeReg`, `Imported.ConeRegular`,
  `Imported.CondConeRegular`), and the docstrings explain the correction. The corrected premise is
  true for the correlated Brownian motion: H1 is cone strictness, H2 non-return, H3 recurrence, and
  H4 at cone times is level avoidance (FV Lemmas 7–9).
* **Repairs.** Every use of H4 was at a cone time:
  * `PS.cone_limit_4` (`ConeLimit4b.lean`), `AO.cone_limit_8` (`AppConeFwd8.lean`) and
    `PS.cond_item4` (`CondDet.lean`) feed H4 to
    `uZ_tendsto_left/right` (GMS I Lemma 6.6) at the limit time `t`, which is already proved to be
    a cone time (`hct`). They now pass `hct`.
  * `LP.reg_H4` (`LoopGood.lean`, used for `Good.reg` in Lemmas 2.10–2.13) takes an extra
    `IsConeTime Z t` argument. Its one use (`phiStar` limit) is at the cone time `t` (`htc`).
  * `Good.reg : ConeReg Z` is corrected automatically.
* No statement of a main theorem changed. Their hypotheses are now weaker (true) premises. No new
  `Imported` premise.

## 2027-01-01 (three results the main proofs bypassed)
* `GMSConeTimes/MissingRenewal.lean`: **Lemma `prop-renewal-moment`** (`Renewal.renewal_moment`,
  with `renewal_moment_upper`/`renewal_moment_lower`). Under either hypothesis of
  `prop-few-renewal`, for all `α > 0`: `∀ ε > 0, ∃ C, E(M_n^k) ≤ C n^{k(1−α)+ε}`. The proof differs
  from the paper. Submultiplicativity `P(S_{a+b} ≤ n) ≤ P(S_a ≤ n)P(S_b ≤ n)` with `P(S_r ≤ n) ≤ 1/2`
  gives `E M_n^k ≤ C_k r^k`. Choose `r` by Markov (upper hypothesis) or by `P(Y ≤ n)^r` (lower
  hypothesis). For `α > 1` both hypotheses are shown to be unsatisfiable. No premises.
* `GMSConeTimes/MissingTight.lean`: **Lemma `prop-no-burger-tight`** (`PS.no_burger_tight`,
  Mathlib `IsTightMeasureSet`). Derived from `no_burger_conv` together with Mathlib's
  `isTightMeasureSet_of_isCompact_closure`: a convergent sequence and its limit form a compact set.
  Same premises as `no_burger_conv`. The conditioning event is `X(1−n,0)` burger-free, the
  library's convention.
* `GMSConeTimes/MissingMeander.lean`: **Lemma `prop-bm-meander`, uniqueness half**
  (`PS.bm_meander_unique`). Every law `ν` satisfying the characterization
  `gmsm_IsQuadrantMeander` equals the meander law `M̂` (`IsMeanderLaw`). The characterization is
  stated in reversed time and has four parts: (S) constant on `[0,1]`; (0) `γ(0) = 0`;
  (1) positivity at fixed times; (2) the Markov property as a test-function identity with the
  conditioned-BM kernel `gmsm_Q`, which is shown to be measurable. Same premises as
  `no_burger_conv` (the key one is `MeanderLimit`). No new premise.
  * **Finding.** The uniqueness claim as printed omits `Z̃(0) = 0` and is false without it: BM from
    `(1,1)` conditioned to stay in the quadrant satisfies 1–2. The proof uses it implicitly
    ("by continuity, `|Z̃(ζ)| ≤ ε`"). The counterexample is not formalized, because it needs the
    path-level Markov property of BM.
  * **Not formalized:** the existence half, i.e. that `M̂` satisfies (1)–(2). It needs the BM
    Markov property at the path level, continuity of the kernel in the starting point, and a
    boundary estimate. Until it is proved, `bm_meander_unique` could in principle be vacuous.
* `#print axioms` for all three main theorems: `propext, Classical.choice, Quot.sound`. Full
  `lake build` clean.

## 2027-01-01 — Map form linked to genuine planar maps (GMSConeTimes/MapLink*.lean)

- Finite volume (`WinEnc`, MapLinkFin1/2): on a closed window X(a..b) encoded by Sheffield's bijection, the labelling
  `lab k = tour^[k+1−a] r` carries loopNext → tour, partner → α, InS ↔ T, FictB ↔ flippedAt; GMS loops/components/
  bdryLen/primal/SurrPrimal/Minf/Mins = intrinsic objects of (M, T). `gmsl_winEnc_exists`: every closed window has an
  encoding map.
- Infinite volume (MapLinkInf1–3): `wordMap X : CombMap ℤ` (α = partner, σ from the word, paper §2.1); all MapDefs
  objects equal their intrinsic counterparts; `thm_loop_limit_map` = thm-loop-limit stated purely for the maps;
  `gmsl_window_iso`: wordMap agrees with Sheffield's finite encoded map on every closed window. Not proved: wordMap is
  the Benjamini–Schramm limit; planarity only on closed windows (IsPlanar needs finitely many darts).
- Paper lemmas in map language (MapLinkPaper): prop-discrete-components, every FK loop is some L(o),
  prop-cone-loops-discrete (components part), prop-max-cycle (component form). Remaining: simple-cycle versions and
  prop-L-nest (in progress).
- Conventions: Q-edge k = Sheffield dart d_{k+1−a}; GMS root edge 0 is the dart after Sheffield's root.
- `#print axioms` (6 main theorems): [propext, Classical.choice, Quot.sound].

## 2027-01-01 (Lemma `prop-bm-meander`, existence half)
* New files `GMSConeTimes/MissingMeander2{Defs,Split,Decomp,Cont,Bound,Edge,Limit,Exist,Main}.lean`.
* **Main theorems.** `PS.bm_meander_exists`: every `IsMeanderLaw p Mhat` satisfies
  `gmsm_IsQuadrantMeander (nuZ P' B p) Mhat`, i.e. (S), (0), condition 1 (positivity at every fixed
  `t ∈ [−1,0)`) and condition 2 (the Markov identity with kernel `gmsm_Q`). `PS.bm_meander`:
  existence together with uniqueness (`bm_meander_unique`). So the uniqueness theorem is not vacuous.
  The premises are those of `no_burger_conv` plus `Imported.BMMarkovScale`.
* **New premise `Imported.BMMarkovScale` (flagged for review).** For `c ∈ (0,1)`, under `W = law of Zlimit B p 1`,
  `W.map (w ↦ (gmsm_scD c w, gmsm_inc c w)) = W⁻ ⊗ W⁻` with `W⁻ = W.map negHalf`. Here
  `gmsm_scD c w (v) = c^{-1/2} w(c·min(v,0))` and
  `gmsm_inc c w (v) = (1−c)^{-1/2}(w(−c+(1−c)min(v,0)) − w(−c))`. This is the classical simple Markov
  property (independent increments) plus stationarity and Brownian scaling of the negative half
  `Z(−r) = L(B₂(αr), B₃(r))`. On `[0,1]` both sides are a.s. `0`. It is true for every `p`.
  `gmsm_recon_scD_inc` proves that `negHalf w` is recovered exactly from the two pieces.
* **Route.** Let `Λ_k` be the law of `negHalf(Γ_{z_k,s_k} w)` under `W(·|stayZ z_k s_k)`, with
  `z_k = (a_k,a_k)`, `s_k = a_k = 1/(k+4)`.
  (1) `Λ_k → M̂` weakly, from `MeanderLimit` and `gmsm_meanderLaw_eq` via Portmanteau.
  (2) (S) and (0) pass to the limit through a continuous test function.
  (3) `gmsm_decomp` splits the conditioned path at `−ζ`, using `BMMarkovScale` and Fubini. This
  gives the Markov identity for `Λ_k` (`gmsm_markov_int`).
  (4) `Q` is continuous at paths with `γ(−ζ)` in the open quadrant (`gmsm_continuousAt_Q`), from
  `MinCDFCont` and dominated convergence.
  (5) Uniform boundary estimates `gmsm_bdry` (time `−ζ`) and `gmsm_bdry_end` (time `−1`) follow
  from `MinCDFCont`, `MeanderUniform`, `BMSupport` and the decomposition. They give condition 1.
  So the paper's "clear from the density [Shi, Eq. 3.2]" is **proved** here, with no density premise.
  (6) Condition 2 in the limit uses a continuous cutoff `χ_δ` vanishing near the boundary
  (`gmsm_markov_limit`).
* **Not done.** The counterexample to the printed statement without (0): BM from `(1,1)`
  conditioned on the quadrant. It needs a second decomposition for paths without the `Γ` prefix
  (`s = 0`), plus its own positivity argument. It is not cheap, so it was skipped.
* `#print axioms PS.bm_meander` / `PS.bm_meander_exists`: `propext, Classical.choice, Quot.sound`.
  Because of a concurrent agent, the files were compiled individually with `lake env lean … -o`
  (no `lake build`).

## 2027-01-01 — Simple cycles in maps: prop-cone-loops-discrete, prop-max-cycle, prop-L-nest (MapLink2*.lean)

- `IsSimpleCycle` (bond formulation: cut along C, inside/outside nonempty and connected, each C-edge separates);
  equivalence with simple cycles via planar duality not formalized. `IsMaxSimpleCycle` read with C' ≠ C (paper's
  definition is contradictory with C' = C).
- For `wordMap X`: `gmsl_cone_loops_discrete` (∂P(i) is a simple cycle in S / S*, inside = P(i), area, boundary length,
  φ_*(i)); `gmsl_max_cycle` (every maximal simple cycle bounds some P(i)); `gmsl_L_nest` (same-type hypothesis not
  needed). Not done: Benjamini–Schramm limit (needs Chen/BLR convergence, not in the libraries); finite-map versions;
  non-vacuity of `IsMaxSimpleCycle`.
- `#print axioms`: [propext, Classical.choice, Quot.sound].

## 2027-01-01 — Maximal cycles: literal definition refuted, correction, converse; finite-map versions (MapLink3*.lean)

- `gmsl_maxLit_never`: the paper's literal def-max-cycle (fk-planar-map.tex l.98) is never satisfied (witness C' = C).
  `gmsl_max_correction`: corrected definition = literal with C' ≠ C.
- `gmsl_bdry_maximal`, `gmsl_max_cycle_char`: ∂P(i) is maximal if no other same-type F-time bubble contains P(i);
  iff-characterization under that condition. `gmsl_cf_maximal`: deterministic witness (word ⋯CFCF⋯) that the corrected
  definition is satisfiable. OPEN: a.s. existence of maximal cycles for the random word (in progress, MapLink5*).
- `gmsl_window_cone_loops`, `gmsl_window_L_nest`: prop-cone-loops-discrete and prop-L-nest on Sheffield's finite maps.
- `#print axioms`: [propext, Classical.choice, Quot.sound].

## 2027-01-01 — prop-max-cycle is not vacuous (MapLink5Max.lean)

- `gmsl_ae_max_exists`: for p > 0, μ_p-a.s. there are infinitely many F-times i with ∂P(i) a (corrected) maximal simple
  cycle (pattern X(2j)=C, X(2j+1)=F; independence + second Borel–Cantelli). `gmsl_unit_bubble_max`: burger followed by
  F gives a maximal one-edge bubble (deterministic). `gmsl_max_necessary`: necessary condition via prop-L-nest.
- The earlier worry (a.s. vacuity) applied only to the strong sufficient condition of `gmsl_bdry_maximal`.
- Open: full iff characterization of maximal ∂P(i); the paper's "boundary of a complementary component of an FK loop is
  maximal" (l.101, l.223) not formalized in bond language.
- `#print axioms`: [propext, Classical.choice, Quot.sound].

## 2027-01-02 — Bond cycles = genuine simple cycles (MapLink4*.lean)

- `IsGenCycle` (closed walk, distinct vertices/edges; loops and 2-cycles of parallel edges allowed), dual via `M.dual`.
- Finite planar maps: `gmse_cycle_iff_primal` / `gmse_cycle_iff_dual` — IsSimpleCycle (rootBd) ↔ genuine simple
  cycle in S / S*; core `gmse_core` = planar bond–cycle duality from Sheffield's `euler_pair`.
- Infinite wordMap: ⇒ unconditional (`gmse_inf_primal_fwd`, `gmse_inf_dual_fwd`, via closure words + Sheffield's
  `encodes_surjective`); ⇔ under `gmse_Cross X` (every finite interval straddled by a match), expected a.s., in
  progress.
- Paper lemmas with genuine cycles: `gmse_paper_cone_loops`, `gmse_paper_L_nest` (unconditional),
  `gmse_paper_max_cycle` (under `gmse_Cross`).
- `#print axioms`: [propext, Classical.choice, Quot.sound].

## 2027-01-02 — gmse_Cross holds a.s. (MapLink6Cross.lean)

- `gmse6_ae_cross`: μ_p-a.s. every finite interval is straddled by a match (from `Sheffield.infinite_stacks_ae` +
  `ae_allM`). Hence a.s. versions without hypothesis: `gmse6_ae_inf_primal`, `gmse6_ae_inf_dual`,
  `gmse6_ae_paper_max_cycle`, `gmse6_ae_simple_iff_gc`, `gmse6_ae_max_iff`. No new premises.
- `#print axioms`: [propext, Classical.choice, Quot.sound].
