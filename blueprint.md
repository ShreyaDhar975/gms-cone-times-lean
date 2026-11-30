# Blueprint: Gwynne–Mao–Sun, "Scaling limits for the critical Fortuin–Kasteleyn model on a random planar map I: cone times"

arXiv:1502.00546v3 (Ann. Inst. H. Poincaré Probab. Statist. 55 (2019) 1–60). Source in `source/arxiv/x/`.
Builds on the Lean formalization of Sheffield, "Quantum gravity and inventory accumulation"
(`../sheffield-hamburger-lean`, imported as the Lake package `SheffieldHamburger`).
External input: M. Shimura, "Excursions in a cone for two-dimensional Brownian motion",
J. Math. Kyoto Univ. 25 (1985) 433–443 ("[Shi]").

Labels are the paper's `\label`s. Status: ☐ not started, ◐ statement in Lean, ● proved.

## 0. Reused from the Sheffield formalization (no new work)
| Paper object | Lean (namespace `Sheffield`) |
|---|---|
| Θ, symbol law (1.3) | `Sym`, `symLaw p`, `mu p` |
| 𝓡(x), X(a,b) | `reduce`, `window X a b` |
| φ(i) | `phi X i` (a.s. total: `allmatched`) |
| Y | `Y X` |
| d, d* (Notation 1.2) | `Sym.hVal`, `Sym.cVal` summed along `Y`; d = (𝒞+𝒟)/2, d* = (𝒞−𝒟)/2 with `Cwalk`, `Dwalk` |
| [Shef, Thm 2.5] | `Sheffield.brownianlimit` (T1) |
| [Shef, Lemma 3.7] (few F's) | `Sheffield.flex_count_small` |
| [Shef, Prop 2.2] | `Sheffield.allmatched` |
| Sheffield's bijection, loops | `CombMap`, `Encodes`, `numLoops` (finite volume only) |

## 1. New foundations (Lean files `GMSConeTimes/…`)
* **F1 `Walk.lean`**: d, d*, D(t), Zⁿ(t) = n^{-1/2} D(nt) (two-sided, linear interpolation), via Sheffield's `walk`/`linInterp`.
* **F2 `CorrBM.lean`**: correlated 2D Brownian motion Z with Var U = Var V = (1−p)/2·|t|, Cov = p/2·|t| (1.4), two-sided. Built from Sheffield's limit: U = (B_𝒞 + B_𝒟)/2, V = (B_𝒞 − B_𝒟)/2. Whitening matrix A (3.2) with AZ standard.
* **F3 `ConeTime.lean`** (deterministic, about continuous paths ℝ → ℝ²): weak, strict, left/right π/2-cone times, v_Z, u_Z (Def `def-cone-time`, `def-strict-cone-time`), maximal cone times (`def-maximal`), forward versions (`def-cone-time-forward`, `def-maximal-forward`).
* **F4 `Discrete.lean`**: φ_* (Notation `def-match-function`), N_θ counts, maximal flexible-order times, J, J̃, K^F, I, P, pre-burger times, ancestor-free times.
* **F5 `Exponents.lean`**: μ = π/(2(π − arctan(√(1−2p)/p))) = κ/8, μ' = κ/(4(κ−2)), with p ↔ κ relation (1.5). Pure real analysis.
* **F6 `Renewal.lean`**: renewal processes, regular variation (not in Mathlib).
* **F7 `Shimura.lean`**: Brownian motion in a planar cone of angle θ:
  (S1) P_z(T_cone > t) ≍ (|z|/√t)^{π/θ} (via the harmonic function r^{π/θ} sin(πφ/θ) and optional stopping, plus scaling);
  (S2) [Shi, Thm 2]: the conditioned law converges (Brownian meander in a cone), with the density (3.4);
  (S3) [Shi, Eq. 4.3]: δ^μ P(Z̃[0,δ⁻¹] + z ⊂ F_p) → c ∈ (0,∞).
  This is the largest piece of missing infrastructure.

## 2. Results of the paper (dependency order)

### §1 Introduction
| Label | Content | Depends on | Difficulty |
|---|---|---|---|
| `prop-burger-limit` | Zⁿ → Z in law, uniformly on compacts | Sheffield T1 (global form), F1, F2 | easy–medium |
| `obs-cone-discrete` (l.169, unnumbered) | if X_i = F and i − φ(i) ≥ 2 then i/n, (i−1)/n are cone times for Zⁿ, v = φ(i)/n, u = … | F1, F3, F4 | medium (combinatorial) |
| `prop-late-F` | lim_δ liminf_n P(𝓔ₙ(δ)) = 1 | §5–6 | hard. ● (`LateF.lean`, `late_F`; renewal argument from `prop-J-reg-var`, no Dynkin–Lamperti) |
| `thm-cone-limit` | MAIN THEOREM: coupling, (1)–(4) | everything | hard. ● (`ConeLimit.lean`, `thm_cone_limit`; conditional on coupling and Brownian-path imports, see `PROGRESS_LOG.md`) |
| `thm-loop-limit` | FK loop areas/lengths → cone excursions | `thm-cone-limit`, §2 | hard (infinite-volume bijection) |

### §2 FK planar maps (needs an infinite-volume version of Sheffield's bijection, not in the Sheffield formalization)
`prop-cone-loops-discrete`, `prop-max-cycle`, `prop-L-nest`, `prop-discrete-inner`, `prop-discrete-outer`, `prop-extra-bubbles-discrete`, `prop-discrete-components`, `prop-inner-conv`, `prop-outer-conv`, `prop-all-bubble-conv`, `prop-bubble-sum`. Deterministic combinatorics on the infinite map plus convergence from `thm-cone-limit`.

### §3 Probability estimates
| Label | Content | Depends on | Difficulty |
|---|---|---|---|
| `prop-bm-meander` | characterization of BM conditioned to stay in quadrant | F7 (S2) | hard |
| `prop-bm-cone-asymp` | P(E_δ ∩ G(C)) ≍ P(E_δ) ≍ δ^μ; same with μ' | F7 (S1, S2) | hard. ● both parts (for `C ≥ C₀`), conditional on `Imported.Shimura43`, `Imported.Shimura2` (`Shimura.lean`, `ShimuraMeander.lean`); statement wrong for `C⁴ < 2` |
| `prop-X-asymp` | P(Rₙ(C)) ≥ n^{−μ+o(1)}, P(Rₙ*(C)) ≥ … | `prop-burger-limit`, `prop-bm-cone-asymp`, Sheffield L3.7 | medium. ● lower bounds for the no-burger / no-order events, conditional on Shimura (`XAsymp.lean`: `X_asymp_noBurger`, `X_asymp_noOrder`); regularity conditions of Rₙ(C) not included |
| `prop-infinite-F` | a.s. infinitely many no-burger / no-order times and F's | `prop-X-asymp`, F6 | medium. ● conditional only on Shimura (`InfiniteF.lean`, `XAsymp.lean`: `infinite_*_of_shimura`) |
| `prop-X-asymp'` | 3π/2-cone analogue, exponent μ' | as `prop-X-asymp` | medium. ● lower bound for {X(1,i) has a burger ∀ i ≤ n}, conditional on Shimura (`X_asymp'`) |
| `prop-renewal-relation` | P(∩E_{i_k}) = ∏P(E_{i_k − i_{k−1}}) | F6 only | easy–medium |
| `prop-renewal-moment` | E M_n^k ≤ n^{k(1−α)+o(1)} | `prop-renewal-relation` | medium |
| `prop-few-renewal` | P(∃ i ≥ n, M_i ≥ i^ν) = o^∞(n) | `prop-renewal-moment` | medium |
| `prop-few-F` | few F's in X(1,i) | `prop-few-renewal`, `prop-X-asymp'` | medium. ● unconditional form, conditional only on Shimura (`FewF.lean`, `few_F_of_shimura`) |

### §4 F-regularity (`prop-F-regularity`, `prop-F-regularity-subsequence`, `prop-F-symmetry`, `prop-K-regularity`, `prop-Z-cond-limit`, `prop-pos-stack`, `prop-empty-burger-ratio`, `prop-F-induct`): hard; conditional-law arguments.
● **§4 done.** `prop-F-symmetry` (`FSymMain.lean`, corrected counting), `prop-K-regularity` (`KReg.lean`), `prop-F-regularity-subsequence` (`FRegSub.lean`), `prop-pos-stack` (`PosStack.lean`, `pos_stack`), `prop-F-induct` (`FReg.lean`, `F_induct`, simplified proof), **`prop-F-regularity`** (`FReg.lean`, `F_regularity`), conditional on Shimura + `BMSupport` + `BMNotAtMin` + `MeanderUniform` + `MinCDFCont`. `prop-Z-cond-limit` is replaced by its event-level content (`StackCore.core`: uniform comparison of the conditioned walk with Brownian motion started at any point of the quadrant); `prop-empty-burger-ratio` is not stated separately (its two bounds are `PS.top_bound`, `PS.bottom_bound`).

### §5 Conditioning on no burgers — ● `prop-J-compare` (`JCompare.lean`), `prop-F-pos` (`FPos.lean`), `prop-upper-regularity-subsequence` (`UpperReg.lean`), `prop-initial-reg` (`InitialReg.lean`), `prop-reverse-cond-regularity` (`RevCond.lean`), `prop-reverse-length` (`Words.lean`). **`thm-no-burger-conv` ●** (`NBThm.lean`, `no_burger_conv`, conditional also on `Imported.MeanderLimit`; direct proof without tightness). Not needed for it and not formalized: (, `prop-F-pos`, `prop-J-compare`, `prop-reverse-length` (easy, deterministic), `prop-upper-regularity-subsequence`, `prop-initial-reg`, `prop-reverse-cond-regularity`, `prop-no-burger-tight`, `prop-cond-law-conv` (general measure theory, medium; **false as stated**, counterexample in `CondLawCounterexample.lean`)).

### §6 Cone convergence (`prop-J-reg-var`, `prop-few-F-optimal`, `prop-K-reg-var`, `prop-cone-conv` (deterministic path statement, medium), `prop-F-conv`, `prop-cone-limit-no-burger`).
● `prop-J-reg-var`, first statement (`RVMain.lean`, `J_reg_var`: `P(J > ca)/P(J > a) → c^{−μ}`), conditional on the same imports as `thm-no-burger-conv` (no new ones). ● `prop-late-F` (`LateF.lean`). ● `prop-J-reg-var` second statement (`JTilde.lean`, `Jt_reg_var`). ● `prop-few-F-optimal` (`FewFOpt.lean`, no new imports). ● `prop-K-reg-var` (`KRegVar.lean`, conditional also on `Imported.RenewalTauberian`). ● `prop-cone-conv` (Stage B). ● `prop-F-conv` (`FConv.lean`, `F_conv`; relative to a given coupling, conditional also on `Imported.ConeTimeExists`). ● `thm-cone-limit` (all items; `ConeLimit13.lean`, `ConeLimit4b.lean`, `ConeLimit2c.lean`, `ConeLimit.lean`). ● `prop-cone-limit-no-burger` (`CondConeLimit.lean`, `cone_limit_no_burger`; item (1) in law `cond_conv_law` (`CondLaw.lean`, proved from `no_burger_conv`), item (3) `F_conv_cond` (`CondFConv.lean`, via the bounded-density transfer `cond_transfer`), items (2), (4) pathwise (`CondDet.lean`); conditional also on `Imported.CondSkorokhod`, `CondRecouple`, `CondConeRegular`, `CondMaximalRegular`; item (2) for `β < 0`).

### Appendix A (`thm-no-order-conv`, `prop-ancestor-reg`, `prop-ancestor-symmetry`, `prop-I-reg-var`, `prop-I-af`, `prop-P-reg-var`, `thm-cone-limit-forward`).

## 2b. Stage C design (Brownian motion in a cone)
Mathlib (v4.36) has: `IsBrownianReal` (finite-dimensional laws, a.s. continuity, scaling, Markov
shift), discrete-index martingales and optional sampling for countable-range stopping times,
hitting times, harmonic functions and the mean-value property, the Poisson kernel. It has no strong
Markov property for Brownian motion, no continuous-time optional stopping, no Itô calculus, no
Bessel functions.

Targets, in order:
* **C1 (linear algebra)** whitening matrix `A` (3.2): `AZ` has identity covariance; `A` maps the
  closed quadrant onto the closed cone of opening `θ_p = π − arctan(√(1−2p)/p)`; μ = π/(2θ_p).
* **C2 (planar BM)** standard planar BM `W = AZ` (independent coordinates), Brownian scaling
  `c^{-1/2} W(c·)` has the law of `W`.
* **C3 (cone survival, the core of [Shi])** for the open cone `K_θ` of opening `θ` and
  `h(z) = r^{π/θ} sin(πφ/θ)`: `P_z(W[0,t] ⊂ K_θ) ≍ h(z) t^{−π/(2θ)}` for `|z| ≤ √t`. Plan:
  (a) `h` is harmonic on `K_θ`, vanishes on `∂K_θ` (Mathlib harmonic API, via `Im(z^{π/θ})`);
  (b) a dyadic-time optional stopping argument for `h(W_{t∧τ})` using a.s. continuity;
  (c) upper bound from `h(W_{t∧τ}) ≥ 0`, lower bound via scaling + a one-step estimate.
  This gives `P(E_δ) ≍ δ^μ` (Lemma `prop-bm-cone-asymp`, second part).
* **C4 (conditioned process)** [Shi, Thm 2]: weak convergence of the law of `W|[0,1]` given
  `W[0,1] ⊂ K_θ^δ` as `δ → 0`; then `G(C)` estimates and Lemma `prop-bm-meander`. Hardest; may need
  a tightness argument plus identification by the Markov property.
* **C5** a.s. properties of `Z` used as hypotheses H1–H4 of `prop-cone-conv`.

## 3. Plan of work (staged; respect the 90% weekly usage cap)
1. **Stage A (this run):** F1–F5 definitions; Lean statements of the main results; prove the self-contained pieces: F5 exponent identities, whitening matrix, `prop-reverse-length`, renewal lemmas (`prop-renewal-relation`, `prop-renewal-moment`, `prop-few-renewal`), `prop-burger-limit` from Sheffield T1.
2. **Stage B:** F3 deterministic cone-time theory, `prop-cone-conv`, discrete observation l.169, `prop-cond-law-conv`.
3. **Stage C:** F7 (Shimura) — cone exit asymptotics and the conditioned process; `prop-bm-cone-asymp`, `prop-bm-meander`.
4. **Stage D:** §3 lower bounds, §5, §4, §6, Appendix; `prop-late-F`; `thm-cone-limit`.
5. **Stage E:** infinite-volume bijection and §2; `thm-loop-limit`.

Known risks: Skorokhod representation and regular variation are not in Mathlib (check); conditioned
Brownian motion in a cone requires substantial new probability theory; §4's conditional arguments
are written loosely in the paper and will need careful repair (record each as a FAITHFULNESS NOTE).
