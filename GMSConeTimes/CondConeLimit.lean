import GMSConeTimes.CondLaw
import GMSConeTimes.CondFConv
import GMSConeTimes.CondDet

/-!
# **Corollary `prop-cone-limit-no-burger`**

Theorem `thm-cone-limit` for the words conditioned on `Jp n = {X(1−n, 0)` has no burgers`}` and
negative times: there is a coupling (`CondCoupling`) of the conditioned words `Xⁿ` with
`Ẑ = Zhat M (ZB B p)` (Brownian motion conditioned to stay in the quadrant on `[−1, 0]` run
backward) such that a.s. (with `𝒬 = ℚ`):
1. `Zⁿ → Ẑ` uniformly on every `[−T, 0]`;
2. for rationals `α < a < β < 0`, with `t` the maximal cone time of `Ẑ` in `I = (α, β)` with
   `a ∈ [v(t), t]`, the maximal flexible order times `tₙ` converge to `t`;
3. `τ̂ₙ^{a,r} → τ̂^{a,r}` for rational `a < 0`, `r > 0` (`τ̂ₙ = tauValN`, `τ̂ = tauZ (extUp Ẑ)`);
4. for `F`-times `i_{n_k} ≤ 0` with `i_{n_k}/n_k → t` and `liminf (i − φ(i))/n_k > 0`, `t` is a cone
   time of `Ẑ` in the same direction and `φ/n → v_Ẑ(t)`, `u_{Zⁿ}((i−1)/n) → u_Ẑ(t)`.

Cone-time data of `Ẑ` are those of `extUp Ẑ` (equal to `Ẑ` on `(−∞, 0]`; `cone_congr`).

**Imported hypotheses** (the conditioned analogues of `SheffieldCoupling`, `Recouple`,
`ConeRegular`, `MaximalRegular`):
* `Imported.CondSkorokhod`: Skorokhod's representation theorem (with the transfer of the words):
  convergence in law of `Zⁿ|_{(−∞,0]}` given `Jp n` to the law of `Ẑ` (proved here,
  `cond_conv_law`) gives a `CondCoupling`.
* `Imported.CondRecouple`: Skorokhod for countably many functionals converging in probability.
* `Imported.CondConeRegular`, `Imported.CondMaximalRegular`: a.s. path properties of `Ẑ` at negative
  times (H1–H4 of `prop-cone-conv`; M1–M5 with `β < 0`, rational `q < 0` in M4).

FAITHFULNESS: item (2) is restricted to `β < 0` (see `PROGRESS_LOG.md`: for `β = 0` the step
"endpoints of `I` are not cone times" fails since `0` is a cone time of `Ẑ`). Item (4) is stated
with `u_{Zⁿ}((i−1)/n)` in place of `φ_*(i)/n` (as in `thm_cone_limit`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace GMS

namespace Imported

/-- Skorokhod's representation theorem for the conditioned words. -/
def CondSkorokhod : Prop :=
  ∀ (p : unitInterval) (C0 : Coupling p) (Mhat : Measure XA.PathT), PS.IsMeanderLaw p Mhat →
    (∀ (T : ℝ) (hT : 0 ≤ T) (F : C(Icc (-T) T, ℝ × ℝ) →ᵇ ℝ), LipschitzWith 1 F →
      Tendsto (fun n => ∫ X, F (PS.RcT hT (ZnPath n X T)) ∂(mu p)[|PS.Jp n]) atTop
        (𝓝 (∫ γ, (∫ ω, F (PS.RcT hT (PS.glueC hT (γ, Zlimit C0.B p T ω))) ∂C0.P) ∂Mhat))) →
    Nonempty (CondCoupling p)

/-- Skorokhod for countably many functionals of the conditioned words. -/
def CondRecouple : Prop :=
  ∀ (p : unitInterval) (C : CondCoupling p) (F : ℕ → ℕ → Seq → ℝ) (G : ℕ → (ℝ → ℝ × ℝ) → ℝ),
    (∀ k n, Measurable (F k n)) →
    (∀ k, ∀ ε > 0, Tendsto (fun n => C.P {ω | ε < |F k n (C.Xs n ω) - G k (C.Zh ω)|})
      atTop (𝓝 0)) →
    ∃ C' : CondCoupling p, ∀ᵐ ω ∂C'.P, ∀ k,
      Tendsto (fun n => F k n (C'.Xs n ω)) atTop (𝓝 (G k (C'.Zh ω)))

/-- A.s. H1–H4 of `prop-cone-conv` for `Ẑ` at negative times. -/
def CondConeRegular : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ C : CondCoupling p,
    ∀ᵐ ω ∂C.P, ConeReg (PS.extUp (C.Zh ω))

/-- A.s. regularity of maximal cone times of `Ẑ` in intervals `(α, β)`, `β < 0`. -/
def CondMaximalRegular : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ C : CondCoupling p, ∀ᵐ ω ∂C.P,
    let Z := PS.extUp (C.Zh ω)
    (∀ α a β : ℚ, α < a → a < β → β < 0 → ∃ t, IsMaximalConeTime Z (Ioo (α : ℝ) β) t ∧
        (vZ Z t < a ∧ (a : ℝ) < t) ∧
        (∀ t', IsMaximalConeTime Z (Ioo (α : ℝ) β) t' → (a : ℝ) ∈ Icc (vZ Z t') t' → t' = t) ∧
        ∀ ε > 0, ∃ r : ℚ, 0 < r ∧ PS.tauZ Z a r ≤ t ∧ t ≤ PS.tauZ Z a r + ε ∧
          vZ Z (PS.tauZ Z a r) - ε ≤ vZ Z t ∧ vZ Z t ≤ vZ Z (PS.tauZ Z a r)) ∧
    (∀ s, IsConeTime Z s → ∀ q : ℚ, q < 0 → s ≠ q ∧ vZ Z s ≠ q) ∧
    (∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s')

end Imported

namespace PS

open XA FS KR Sheffield.Proved.IS

lemma CondCoupling.ae_word {p : unitInterval} (C : CondCoupling p) :
    ∀ᵐ ω ∂C.P, ∀ n, (∀ k, Y (C.Xs n ω) k ≠ .flex) ∧
      ∀ i, C.Xs n ω i = .flex → ∃ m, phi (C.Xs n ω) i = some m ∧ IsMatch (C.Xs n ω) m i := by
  rw [ae_all_iff]
  intro n
  have h := (ae_noflex p).and (ae_flex_match p)
  have h' : ∀ᵐ X ∂(mu p)[|Jp n], (∀ k, Y X k ≠ .flex) ∧
      ∀ i, X i = .flex → ∃ m, phi X i = some m ∧ IsMatch X m i :=
    cond_absolutelyContinuous.ae_le h
  rw [← C.hlaw n] at h'
  exact ae_of_ae_map (C.hXm n).aemeasurable h'

set_option maxHeartbeats 4000000 in
/-- **Corollary `prop-cone-limit-no-burger`** (conditional on the imported results). -/
theorem cone_limit_no_burger (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (SC : Imported.SheffieldCoupling)
    (CS : Imported.CondSkorokhod) (CRc : Imported.CondRecouple) (CCR : Imported.CondConeRegular)
    (CMR : Imported.CondMaximalRegular) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∃ C : CondCoupling p, ∀ᵐ ω ∂C.P,
      -- (1)
      (∀ T : ℝ, TendstoUniformlyOn (fun n => Zfull n (C.Xs n ω)) (C.Zh ω) atTop (Icc (-T) 0)) ∧
      -- (2)
      (∀ α a β : ℚ, α < a → a < β → β < 0 → ∀ t,
        IsMaximalConeTime (extUp (C.Zh ω)) (Ioo (α : ℝ) β) t →
        (a : ℝ) ∈ Icc (vZ (extUp (C.Zh ω)) t) t →
        Tendsto (fun n => tMax n (C.Xs n ω) α β a) atTop (𝓝 t)) ∧
      -- (3)
      (∀ a r : ℚ, a < 0 → 0 < r →
        Tendsto (fun n => tauValN n (C.Xs n ω) a r) atTop (𝓝 (tauZ (extUp (C.Zh ω)) a r))) ∧
      -- (4)
      (∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk → (∀ k, ik k ≤ 0) →
        (∀ k, C.Xs (nk k) ω (ik k) = .flex) → (∀ k, IsMatch (C.Xs (nk k) ω) (mk k) (ik k)) →
        Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
        (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
        IsConeTime (extUp (C.Zh ω)) t ∧
        Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (extUp (C.Zh ω)) t)) ∧
        (IsLeftConeTime (extUp (C.Zh ω)) t → ∀ᶠ k in atTop,
          IsLeftConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        (IsRightConeTime (extUp (C.Zh ω)) t → ∀ᶠ k in atTop,
          IsRightConeTime (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
        Tendsto (fun k => uZ (Zfull (nk k) (C.Xs (nk k) ω)) (((ik k - 1 : ℤ) : ℝ) / nk k))
          atTop (𝓝 (uZ (extUp (C.Zh ω)) t))) := by
  classical
  -- the meander law and a first conditioned coupling
  obtain ⟨C0⟩ := SC p hp0 hp
  obtain ⟨Mhat, hM⟩ := exists_meanderLaw Shi Shi2 Sup NotMin MU MC ML C0.B C0.hB C0.hind p hp0 hp
  obtain ⟨C1⟩ := CS p C0 Mhat hM fun T hT F hF => cond_conv_law Shi Shi2 hp0 hp C0 hM hT F hF
  -- item (3) in probability, then a.s. by recoupling
  set e : ℕ → ℚ × ℚ := fun k => Denumerable.ofNat (ℚ × ℚ) k
  set Fk : ℕ → ℕ → Seq → ℝ := fun k n X =>
    if (e k).1 < 0 ∧ 0 < (e k).2 then tauValN n X (e k).1 (e k).2 else 0
  set Gk : ℕ → (ℝ → ℝ × ℝ) → ℝ := fun k Z =>
    if (e k).1 < 0 ∧ 0 < (e k).2 then tauZ (extUp Z) (e k).1 (e k).2 else 0
  have hFm : ∀ k n, Measurable (Fk k n) := fun k n => by
    simp only [Fk]
    split_ifs
    · exact measurable_tauValN n _ _
    · exact measurable_const
  have hprob : ∀ k, ∀ ε > 0, Tendsto (fun n => C1.P {ω | ε < |Fk k n (C1.Xs n ω) -
      Gk k (C1.Zh ω)|}) atTop (𝓝 0) := by
    intro k ε hε
    by_cases har : (e k).1 < 0 ∧ 0 < (e k).2
    · have hFc := F_conv_cond Shi Shi2 Sup NotMin MU MC ML hp0 hp C1
        (a := (e k).1) (r := (e k).2) (by exact_mod_cast har.1) (by exact_mod_cast har.2) hε
      refine hFc.congr fun n => ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Fk, Gk, if_pos har]
    · have : ∀ n, {ω | ε < |Fk k n (C1.Xs n ω) - Gk k (C1.Zh ω)|} = ∅ := fun n => by
        ext ω; simp only [Fk, Gk, if_neg har, sub_zero, abs_zero, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_lt]; exact hε.le
      simp only [this, measure_empty, tendsto_const_nhds]
  obtain ⟨C, hC⟩ := CRc p C1 Fk Gk hFm hprob
  refine ⟨C, ?_⟩
  filter_upwards [C.hconv, hC, CCR p hp0 hp C, CMR p hp0 hp C, C.ae_continuous_Zh,
    CondCoupling.ae_word C] with ω h1 h3 hreg hMR hZc hword
  set Z := C.Zh ω
  set X := fun n => C.Xs n ω
  have hnoflex : ∀ n k, Y (X n) k ≠ .flex := fun n => (hword n).1
  have hmatch : ∀ n i, X n i = .flex → ∃ m, phi (X n) i = some m ∧ IsMatch (X n) m i :=
    fun n => (hword n).2
  have hconv := tendstoLocallyUniformly_extUp h1
  -- item (3)
  have item3 : ∀ a r : ℚ, a < 0 → 0 < r →
      Tendsto (fun n => tauValN n (X n) a r) atTop (𝓝 (tauZ (extUp Z) a r)) := by
    intro a r ha hr
    obtain ⟨k, hk⟩ : ∃ k, e k = (a, r) :=
      ⟨Denumerable.eqv (ℚ × ℚ) (a, r), (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, r)⟩
    have hlim := h3 k
    have har : (e k).1 < 0 ∧ 0 < (e k).2 := by rw [hk]; exact ⟨ha, hr⟩
    simp only [Fk, Gk, if_pos har, hk] at hlim
    exact hlim
  -- item (4)
  have item4 := cond_item4 hZc hreg hnoflex hconv
  have item4ev := cond_item4_ev hZc hreg hnoflex hconv
  -- item (2)
  obtain ⟨hM1, hM4, hM5⟩ := hMR
  have item2 := cond_item2 (Z := extUp Z) (X := X) hmatch
    (fun a r hr hτ ε hε => by
      have hτa : a < 0 := by
        by_contra ha
        push Not at ha
        have hne : (tauSet (extUp Z) a r).Nonempty := by
          by_contra hne
          have : tauZ (extUp Z) a r = 0 := by
            simp only [tauZ, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
          linarith
        have hmem := tauZ_mem (continuous_extUp hZc) (by exact_mod_cast hr.le) hne
        have : (a : ℝ) ≤ tauZ (extUp Z) a r := hmem.1
        have : (0 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      exact tauClose_of_tauValN hτ (item3 a r hτa hr) ε hε)
    item4ev hM1 hM4 hM5
  exact ⟨h1, item2, item3, item4⟩

end PS
end GMS
