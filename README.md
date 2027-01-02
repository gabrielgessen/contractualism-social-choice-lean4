# Contractualism, Fairness & Social Choice in Lean 4 (`contractualism-social-choice-lean4`)

[![Formal Verification CI](https://github.com/gabrielgessen/contractualism-social-choice-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/gabrielgessen/contractualism-social-choice-lean4/actions/workflows/verify.yml)

Machine-checked formal verification of **Rawlsian Leximin**, **Convex-Shortfall Sufficientarian Floors**, **Scanlonian Contractualism**, and **Amartya Sen's 1970 Liberal Paradox** in **Lean 4** (`leanprover/lean4:v4.37.1`).

- **12 pure-kernel theorems** in [`lean/FairnessAndSocialChoice.lean`](lean/FairnessAndSocialChoice.lean) (`0 sorry`, `0` custom axioms, `0 native_decide`)
- **Compiled LaTeX paper:** [`paper/fairness_social_choice_lean4.pdf`](paper/fairness_social_choice_lean4.pdf)

## Key Results

1. **Genuine Rawlsian Leximin (`LeximinBetter`) vs. Crude Maximin (Rawls 1971, §§11, 13, 46):**
   - `rawls_maximin_blocks_utility_monster`, `rawls_maximin_blocks_organ_harvest`, and `rawls_maximin_blocks_repugnant_conclusion` (proved by induction over arbitrary population lists `(n + 1, k + 1)`) show Leximin defeats all three Utilitarian pathologies.
   - `rawls_leximin_passes_noncoercive_triage` proves genuine Leximin resolves crude Maximin's `0 = 0` tie at the 2nd worst-off coordinate and cleanly passes 5-vs-1 non-coercive rescue (`[0, 100, 100, 100, 100, 100]` beats `[0, 0, 0, 0, 0, 100]`).
   - `leximin_thriving_world_edge_case` proves pure Leximin still chooses `[81, 81]` over `[80, 1000]` when everyone is already thriving.
2. **Convex-Shortfall Sufficientarian Floor `F = 50` (`SuffShortfallBetter`, Frankfurt 1987, pp. 21–43):**
   - `sufficientarian_floor_solves_all_three` blocks Utility Monster `[5, 500]`, blocks Parfit's Repugnant Conclusion (`1 :: List.replicate k 1` for all `k`), and chooses `[80, 1000]` over `[81, 81]` once everyone is above `F`.
   - `sufficientarian_shortfall_immune_to_incurable_bystander` proves that even with an unaffected `w = 0` incurable bystander, Convex Squared Shortfall still blocks BOTH the Utility Monster (`[0, 50, 50]` beats `[0, 5, 500]`) and Parfit's Repugnant Conclusion (`[0, 50, 50]` beats `0 :: List.replicate k 1` for all `k`).
3. **Scanlonian Contractualism (Scalar Proxy; Scanlon 1998, Ch. 5, pp. 229–241):**
   - `scanlon_blocks_coercive_organ_harvest` and `scanlon_saves_five_in_symmetric_rescue` formalize Scanlon's individualist anti-aggregation and symmetric tie-breaking via a scalar minimax-complaint proxy.
4. **Amartya Sen's 1970 Liberal Paradox (Sen 1970, pp. 152–157):**
   - `sen_liberal_paradox_impossibility` proves **Unrestricted Domain + Weak Pareto + Minimal Liberty** forces a strict 3-cycle (`False` for any acyclic social choice).
   - `sen_paradox_resolved_under_non_meddlesome_domain` provides a single-profile consistency witness with symmetric liberty clauses for both Prude and Lewd.
   - `fairness_and_social_choice_consistent` couples `SuffShortfallBetter 50` directly onto a shared `SenState` welfare interpretation and proves the induced social choice relation simultaneously satisfies acyclicity, Weak Pareto, and symmetric Minimal Liberty.

## Reproduction

```bash
python scripts/run_audit.py
```
