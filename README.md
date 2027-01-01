# Lean formalization of Gwynne–Mao–Sun, FK planar maps I: cone times (arXiv 1502.00546)

By **Shreya Dhar** (University of Chicago), with Claude (Anthropic's AI model). Every proof is checked by Lean.

Lean 4 (v4.36) / Mathlib formalization of E. Gwynne, C. Mao and X. Sun, *Scaling limits for the critical
Fortuin–Kasteleyn model on a random planar map I: cone times*. It builds on the formalization of Sheffield's
*Quantum gravity and inventory accumulation* (github.com/ShreyaDhar975/sheffield-hamburger-lean).

- Main results: `GMS.PS.thm_cone_limit` (thm-cone-limit), `GMS.LP.thm_loop_limit_word` and `GMS.FK.thm_loop_limit`
  (thm-loop-limit, word and map forms), `GMS.MapLink.thm_loop_limit_map` (map form stated for genuine combinatorial
  maps), Appendix A, and `GMS.PS.bm_meander` (prop-bm-meander).
- No `sorry`, `admit`, `axiom` or `native_decide`; main theorems depend only on `propext`, `Classical.choice`,
  `Quot.sound`. Results the paper cites but does not prove are explicit `GMS.Imported.*` hypotheses.
- `PROGRESS_LOG.md`: every result, premise, deviation and correction to the paper.

Build: `lake exe cache get && lake build`.
