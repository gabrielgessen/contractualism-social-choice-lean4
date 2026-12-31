# Contractualism, Fairness & Social Choice in Lean 4 (`contractualism-social-choice-lean4`)

[![Formal Verification CI](https://github.com/gabrielgessen/contractualism-social-choice-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/gabrielgessen/contractualism-social-choice-lean4/actions/workflows/verify.yml)

Machine-checked formal verification of **Rawlsian Maximin**, **Sufficientarian Floor `F`**, **Scanlonian Contractualism**, and **Amartya Sen's 1970 Liberal Paradox** in **Lean 4** (`leanprover/lean4:v4.37.1`).

- **10 pure-kernel theorems** in [`lean/FairnessAndSocialChoice.lean`](lean/FairnessAndSocialChoice.lean) (`0 sorry`, `0` custom axioms, `0 native_decide`)
- **Compiled LaTeX paper:** [`paper/fairness_social_choice_lean4.pdf`](paper/fairness_social_choice_lean4.pdf)

## Key Results

1. **Rawlsian Maximin vs. Sufficientarian Floor `F = 50`:**
   - `rawls_maximin_blocks_utility_monster`, `rawls_maximin_blocks_organ_harvest`, and `rawls_maximin_blocks_repugnant_conclusion` prove Maximin defeats all three Utilitarian pathologies.
   - `leximin_thriving_world_edge_case` exposes Pure Maximin's edge case: preferring `(81, 81)` over `(80, 1000)` when everyone is already thriving.
   - `sufficientarian_floor_solves_all_three` proves our **Sufficientarian Floor `F = 50`** blocks Utility Monster `(5, 500)`, blocks Parfit's Repugnant Conclusion (`1, 1, ..., 1` for all `k`), **AND** chooses `(80, 1000)` over `(81, 81)` once everyone is safely above `F`!
2. **Scanlonian Contractualism:**
   - `scanlon_blocks_coercive_organ_harvest` blocks coercive sacrifice via maximum individual complaint; `scanlon_saves_five_in_symmetric_rescue` breaks symmetric ties to save 5 over 1.
3. **Amartya Sen's 1970 Liberal Paradox:**
   - `sen_liberal_paradox_impossibility` proves **Unrestricted Domain + Weak Pareto + Minimal Liberty** forces a strict 3-cycle (`False` for any acyclic social choice!).
   - `sen_paradox_resolved_under_non_meddlesome_domain` proves restricting Pareto to non-meddlesome (rights-respecting) preferences restores acyclic social choice cleanly.

## Reproduction

```bash
python scripts/run_audit.py
```
