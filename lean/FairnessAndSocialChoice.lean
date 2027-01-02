/-
  FairnessAndSocialChoice.lean — Formal Verification of Fairness, Contractualism,
  and Social Choice Impossibility (Rawls 1971, Frankfurt 1987, Scanlon 1998, Sen 1970).

  Proves 12 pure-kernel theorems (0 sorry, 0 custom axioms, 0 native_decide):
    1. Rawlsian Leximin / Maximin blocks Nozick's Utility Monster.
    2. Rawlsian Leximin / Maximin blocks Involuntary Organ Harvesting.
    3. Rawlsian Leximin / Maximin universally blocks Parfit's Repugnant Conclusion
       over arbitrary population sizes `(n + 1, k + 1)` by induction.
    4. Genuine Rawlsian Leximin PASSES Non-Coercive 5-vs-1 Triage (resolving crude
       Maximin's `0 = 0` tie at the 2nd worst-off coordinate!).
    5. Pure Leximin's Thriving-World Edge Case (`[81, 81]` beats `[80, 1000]`).
    6. Convex-Shortfall Sufficientarian Floor `F = 50` (`SuffShortfallBetter`) solves
       Utility Monster, Repugnant Conclusion (all `k`), and the thriving-world edge case.
    7. Convex-Shortfall Immunity to an Incurable Bystander (`w = 0`): still blocks BOTH
       Utility Monster (`[0, 50, 50]` beats `[0, 5, 500]`) and Parfit's Repugnant Conclusion
       (`[0, 50, 50]` beats `0 :: List.replicate k 1` for ALL `k`).
    8. Scanlonian Contractualism (scalar minimax-complaint proxy) blocks coercive 1-vs-5 sacrifice.
    9. Scanlonian Tie-Breaking saves 5 over 1 in non-coercive symmetric rescue.
   10. AMARTYA SEN'S 1970 LIBERAL PARADOX (Impossibility of a Paretian Liberal):
       Unrestricted Domain + Weak Pareto + Minimal Liberty => Strict 3-Cycle (`False`).
   11. Single-Profile Consistency Witness for Non-Meddlesome (Rights-Constrained) Domain
       with symmetric liberty clauses for both Prude and Lewd.
   12. Joint Consistency Witness coupling `SuffShortfallBetter 50` and Rights-Constrained
       Social Choice on a shared `SenState` outcome interpretation.
-/

namespace ContractualismAudit.FairnessAndSocialChoice

-- ============================================================================
-- 1. Rawlsian Maximin, Genuine Leximin, and Convex-Shortfall Sufficientarianism
-- ============================================================================

/-- Minimum welfare of a non-empty list of sentient individuals. -/
def minWelfare : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, x :: xs => minWelfare (Nat.min acc x) xs

/-- Total impartial welfare of a finite list of individuals. -/
def sumWelfare : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumWelfare xs

/-- Insert `x` into an ascending sorted `List Nat`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort on `List Nat` (ascending: worst-off individual first). -/
def sortAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortAsc xs)

/-- Strict lexicographic ordering on ascending-sorted welfare lists (`xs < ys`). -/
def lexLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLt xs ys)

/-- Genuine Rawlsian Leximin preference (`LeximinBetter wA wB`):
    sort both distributions ascending (worst-off first) and prefer `wA` over `wB`
    iff `sortAsc wB` is lexicographically strictly worse than `sortAsc wA`. -/
def LeximinBetter (wA wB : List Nat) : Prop :=
  lexLt (sortAsc wB) (sortAsc wA)

/-- Convex squared shortfall below dignity floor `F`: penalizes individuals further below `F`
    strictly more severely, and contributes `0` once `w ≥ F` (no priority above `F`). -/
def shortfallSq (F : Nat) (ws : List Nat) : Nat :=
  (ws.map (fun w => let d := F - w; d * d)).sum

/-- Convex-Shortfall Sufficientarian preference (`SuffShortfallBetter F wA wB`):
    1. Strictly minimize total squared shortfall below dignity floor `F`.
    2. When shortfalls tie (e.g., everyone is ≥ `F`, or an incurable bystander contributes the
       same fixed baseline shortfall in both worlds), maximize total impartial well-being. -/
def SuffShortfallBetter (F : Nat) (wA wB : List Nat) : Prop :=
  shortfallSq F wA < shortfallSq F wB ∨
  (shortfallSq F wA = shortfallSq F wB ∧ sumWelfare wB < sumWelfare wA)

/-- Helper: sorting a constant population `List.replicate m v` returns `List.replicate m v`
    (0 custom axioms). -/
private theorem sortAsc_replicate (m v : Nat) :
    sortAsc (List.replicate m v) = List.replicate m v := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, sortAsc, ih]
    cases k with
    | zero => rfl
    | succ j => simp [List.replicate, insertSorted]

/-- Helper: minimum welfare of a constant population `v :: List.replicate m v` is `v`
    (0 custom axioms). -/
private theorem minWelfare_replicate (m v : Nat) :
    minWelfare v (List.replicate m v) = v := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simpa [List.replicate, minWelfare] using ih

/-- THEOREM 1 — RAWLS LEXIMIN / MAXIMIN BLOCKS NOZICK'S UTILITY MONSTER (0 axioms):
    Fair `[50, 50]` strictly beats Utility Monster `[5, 500]` under both Leximin and Maximin. -/
theorem rawls_maximin_blocks_utility_monster :
    LeximinBetter [50, 50] [5, 500] ∧ minWelfare 5 [500] < minWelfare 50 [50] := by
  exact ⟨Or.inl (by decide), by decide⟩

/-- THEOREM 2 — RAWLS LEXIMIN / MAXIMIN BLOCKS INVOLUNTARY ORGAN HARVEST (0 axioms):
    Refraining (healthy visitor at `100`, 5 patients in palliative care at `20`) yields sorted
    minimum `20`, strictly beating Harvesting (visitor killed -> `0`, 5 patients -> `100`). -/
theorem rawls_maximin_blocks_organ_harvest :
    LeximinBetter [100, 20, 20, 20, 20, 20] [0, 100, 100, 100, 100, 100] ∧
    minWelfare 0 [100, 100, 100, 100, 100] < minWelfare 100 [20, 20, 20, 20, 20] := by
  exact ⟨Or.inl (by decide), by decide⟩

/-- THEOREM 3 — RAWLS LEXIMIN & MAXIMIN UNIVERSALLY BLOCK PARFIT'S REPUGNANT CONCLUSION
    (0 custom axioms):
    For ANY thriving population of size `n + 1` at welfare `H ≥ 2` and ANY barely-worth-living
    population of size `k + 1` at welfare `1`, genuine Leximin AND Maximin over the actual
    population lists strictly prefer the thriving population! -/
theorem rawls_maximin_blocks_repugnant_conclusion (n k H : Nat) (hH : 2 ≤ H) :
    LeximinBetter (H :: List.replicate n H) (1 :: List.replicate k 1) ∧
    minWelfare 1 (List.replicate k 1) < minWelfare H (List.replicate n H) := by
  have h1H : 1 < H := Nat.lt_of_lt_of_le (by decide : 1 < 2) hH
  constructor
  · unfold LeximinBetter
    have hA : sortAsc (H :: List.replicate n H) = H :: List.replicate n H := by
      simpa [List.replicate] using sortAsc_replicate (n + 1) H
    have hB : sortAsc (1 :: List.replicate k 1) = 1 :: List.replicate k 1 := by
      simpa [List.replicate] using sortAsc_replicate (k + 1) 1
    rw [hA, hB]
    exact Or.inl h1H
  · rw [minWelfare_replicate k 1, minWelfare_replicate n H]
    exact h1H

/-- THEOREM 4 — GENUINE RAWLSIAN LEXIMIN PASSES NON-COERCIVE 5-VS-1 TRIAGE (0 axioms):
    Crude single-coordinate Maximin ties (`min = 0` in both outcomes), whereas genuine Rawlsian
    Leximin inspects the 2nd worst-off coordinate (`0 < 100`) and cleanly saves 5 over 1! -/
theorem rawls_leximin_passes_noncoercive_triage :
    minWelfare 0 [100, 100, 100, 100, 100] = minWelfare 0 [0, 0, 0, 0, 100] ∧
    LeximinBetter [0, 100, 100, 100, 100, 100] [0, 0, 0, 0, 0, 100] := by
  exact ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩

/-- THEOREM 5 — PURE LEXIMIN THRIVING-WORLD EDGE CASE (0 axioms):
    Even genuine Leximin strictly chooses `[81, 81]` over `[80, 1000]` (`80 < 81`), sacrificing
    `+919` total welfare for Bob just to raise already-thriving Alice from `80` to `81`. -/
theorem leximin_thriving_world_edge_case :
    LeximinBetter [81, 81] [80, 1000] ∧
    sumWelfare [81, 81] < sumWelfare [80, 1000] := by
  exact ⟨Or.inl (by decide), by decide⟩

/-- THEOREM 6 — CONVEX-SHORTFALL SUFFICIENTARIAN FLOOR `F = 50` SOLVES ALL THREE CASES (0 axioms):
    1. Blocks Utility Monster: `[50, 50]` strictly beats `[5, 500]` (`shortfall 0 < 2025`).
    2. Blocks Repugnant Conclusion: `[50, 50]` strictly beats `1 :: List.replicate k 1` for ALL `k`.
    3. Fixes Leximin's thriving edge case: `[80, 1000]` strictly beats `[81, 81]` once everyone ≥ `50`. -/
theorem sufficientarian_floor_solves_all_three :
    SuffShortfallBetter 50 [50, 50] [5, 500] ∧
    (∀ k : Nat, SuffShortfallBetter 50 [50, 50] (1 :: List.replicate k 1)) ∧
    SuffShortfallBetter 50 [80, 1000] [81, 81] := by
  refine ⟨Or.inl (by decide), ?_, Or.inr ⟨rfl, by decide⟩⟩
  intro k
  left
  have hZero : shortfallSq 50 [50, 50] = 0 := by decide
  rw [hZero]
  unfold shortfallSq
  simp only [List.map_cons, List.sum_cons]
  exact Nat.lt_of_lt_of_le (by decide : 0 < (50 - 1) * (50 - 1)) (Nat.le_add_right _ _)

/-- THEOREM 7 — CONVEX SHORTFALL IS IMMUNE TO AN INCURABLE BYSTANDER (0 custom axioms):
    A naive `minWelfare`-capped floor collapses when an unaffected `w = 0` bystander pins the
    global minimum to `0` in every outcome. Convex squared shortfall (`shortfallSq 50`) remains
    strictly sensitive to every remaining deficit below `F = 50`, blocking BOTH:
      1. Utility Monster with incurable bystander (`[0, 50, 50]` beats `[0, 5, 500]`), AND
      2. Parfit's Repugnant Conclusion with incurable bystander (`[0, 50, 50]` beats
         `0 :: List.replicate k 1` for ALL `k : Nat`, including `k = 0`). -/
theorem sufficientarian_shortfall_immune_to_incurable_bystander :
    SuffShortfallBetter 50 [0, 50, 50] [0, 5, 500] ∧
    (∀ k : Nat, SuffShortfallBetter 50 [0, 50, 50] (0 :: List.replicate k 1)) := by
  constructor
  · exact Or.inl (by decide)
  · intro k
    cases k with
    | zero =>
      exact Or.inr ⟨by decide, by decide⟩
    | succ m =>
      left
      have hL : shortfallSq 50 [0, 50, 50] = 2500 := by decide
      rw [hL]
      unfold shortfallSq
      simp only [List.replicate, List.map_cons, List.sum_cons]
      omega

-- ============================================================================
-- 2. Scanlonian Contractualism (Scalar Individual-Complaint Proxy)
-- ============================================================================

/-- Scalar minimax-complaint proxy for Scanlonian contractualism (Scanlon 1998, Ch. 5,
    pp. 229–241): prefers the action with the smallest maximum individual complaint, breaking
    symmetric-complaint ties by saving more individuals.
    Caveat: Full Scanlonian contractualism evaluates general principles for reasonable
    rejectability across generic standpoints rather than reducing every judgment to a single
    numeric complaint score; this proxy isolates Scanlon's anti-aggregation and tie-breaking
    structure. -/
def ScanlonBetter (maxCompA countSavedA maxCompB countSavedB : Nat) : Prop :=
  maxCompA < maxCompB ∨ (maxCompA = maxCompB ∧ countSavedB < countSavedA)

/-- THEOREM 8 — SCANLONIAN CONTRACTUALISM BLOCKS COERCIVE 1-VS-5 SACRIFICE (0 axioms):
    The innocent victim's complaint against being killed (`100`) strictly exceeds each dying
    patient's complaint against not receiving stolen organs (`80`), so Refraining beats Harvesting. -/
theorem scanlon_blocks_coercive_organ_harvest :
    ScanlonBetter 80 1 100 5 :=
  Or.inl (by decide)

/-- THEOREM 9 — SCANLONIAN TIE-BREAKING SAVES 5 IN SYMMETRIC NON-COERCIVE RESCUE (0 axioms):
    When all stranded victims have equal individual complaint (`100`) and nobody is coerced,
    tie-breaking symmetric complaints cleanly rescues 5 over 1. -/
theorem scanlon_saves_five_in_symmetric_rescue :
    ScanlonBetter 100 5 100 1 :=
  Or.inr ⟨rfl, by decide⟩

-- ============================================================================
-- 3. Amartya Sen's 1970 Liberal Paradox (Impossibility of a Paretian Liberal)
-- ============================================================================

/-- Three social states from Sen (1970, pp. 152–157) "Lady Chatterley's Lover":
    `x` = Prude reads the book, `y` = Lewd reads the book, `z` = Nobody reads the book. -/
inductive SenState where
  | x | y | z
  deriving DecidableEq

/-- Two agents: Prude (`P`) and Lewd (`L`). -/
inductive SenAgent where
  | P | L
  deriving DecidableEq

/-- Classic meddlesome preferences from Sen (1970):
    - Prude prefers: `z > x > y` (rather read it himself than let Lewd enjoy it).
    - Lewd prefers:  `x > y > z` (loves forcing Prude to read it, else reads it himself). -/
def senPref : SenAgent → SenState → SenState → Prop
  | .P, .z, .x => True
  | .P, .z, .y => True
  | .P, .x, .y => True
  | .L, .x, .y => True
  | .L, .x, .z => True
  | .L, .y, .z => True
  | _, _, _ => False

/-- Social choice relation satisfying Weak Pareto and Minimal Liberty on `SenState`. -/
structure ParetianLiberalChoice where
  SocialBetter : SenState → SenState → Prop
  /-- Weak Pareto: if every agent prefers `a` over `b`, society ranks `a` over `b`. -/
  weak_pareto : ∀ a b, (∀ ag, senPref ag a b) → SocialBetter a b
  /-- Minimal Liberty for Prude: Prude is decisive over `{z, x}` (whether Prude reads). -/
  liberty_P : (senPref .P .z .x → SocialBetter .z .x) ∧ (senPref .P .x .z → SocialBetter .x .z)
  /-- Minimal Liberty for Lewd: Lewd is decisive over `{y, z}` (whether Lewd reads). -/
  liberty_L : (senPref .L .y .z → SocialBetter .y .z) ∧ (senPref .L .z .y → SocialBetter .z .y)

/-- Acyclicity (no strict 3-cycle `a > b > c > a`, necessary for a non-empty choice set). -/
def NoThreeCycle (R : SenState → SenState → Prop) : Prop :=
  ∀ a b c, ¬ (R a b ∧ R b c ∧ R c a)

/-- THEOREM 10 — AMARTYA SEN'S 1970 LIBERAL PARADOX (0 custom axioms):
    NO acyclic social choice relation can simultaneously satisfy Weak Pareto and Minimal Liberty
    under unrestricted (meddlesome) preferences! Pure-kernel proof of `False`. -/
theorem sen_liberal_paradox_impossibility (S : ParetianLiberalChoice)
    (hAcyc : NoThreeCycle S.SocialBetter) :
    False := by
  have hxy : S.SocialBetter .x .y := S.weak_pareto .x .y (fun ag => by cases ag <;> trivial)
  have hyz : S.SocialBetter .y .z := S.liberty_L.1 trivial
  have hzx : S.SocialBetter .z .x := S.liberty_P.1 trivial
  exact hAcyc .x .y .z ⟨hxy, hyz, hzx⟩

-- ============================================================================
-- 4. Single-Profile Witness for Non-Meddlesome (Rights-Constrained) Domain
-- ============================================================================

/-- Non-meddlesome single-profile preference configuration:
    Prude prefers not reading (`z > x`, `y > x`); Lewd prefers reading (`y > z`, `y > x`),
    with neither agent trying to control the other's personal sphere. -/
def nonMeddlesomePref : SenAgent → SenState → SenState → Prop
  | .P, .z, .x => True
  | .P, .y, .x => True
  | .L, .y, .z => True
  | .L, .y, .x => True
  | _, _, _ => False

/-- THEOREM 11 — SINGLE-PROFILE CONSISTENCY WITNESS FOR NON-MEDDLESOME DOMAIN (0 custom axioms):
    Exhibits an acyclic social ordering (`y > z > x`) on `nonMeddlesomePref` satisfying Weak
    Pareto AND full symmetric Minimal Liberty for both Prude (`{z, x}`) and Lewd (`{y, z}`).
    Note: This is a single-profile consistency witness rather than a universal domain
    characterization theorem over all non-meddlesome profiles. -/
theorem sen_paradox_resolved_under_non_meddlesome_domain :
    ∃ R : SenState → SenState → Prop,
      NoThreeCycle R ∧
      (∀ a b, (∀ ag, nonMeddlesomePref ag a b) → R a b) ∧
      ((nonMeddlesomePref .P .z .x → R .z .x) ∧ (nonMeddlesomePref .P .x .z → R .x .z)) ∧
      ((nonMeddlesomePref .L .y .z → R .y .z) ∧ (nonMeddlesomePref .L .z .y → R .z .y)) := by
  let R : SenState → SenState → Prop
    | .y, .z => True
    | .y, .x => True
    | .z, .x => True
    | _, _ => False
  refine ⟨R, ?_, ?_, ⟨fun _ => trivial, False.elim⟩, ⟨fun _ => trivial, False.elim⟩⟩
  · intro a b c ⟨hab, hbc, hca⟩
    cases a <;> cases b <;> cases c <;> simp [R] at hab hbc hca
  · intro a b hAll
    have hP := hAll .P
    have hL := hAll .L
    cases a <;> cases b <;> simp [nonMeddlesomePref] at hP hL <;> trivial

/-- Shared welfare interpretation of `SenState` for Prude and Lewd:
    - `y` (Lewd reads voluntarily): `[60, 80]` (both above floor `F = 50`, total `140`)
    - `z` (Nobody reads):           `[60, 50]` (both at/above floor `F = 50`, total `110`)
    - `x` (Prude coerced to read):  `[40, 50]` (Prude drops below floor `F = 50`, shortfall `100`) -/
def senStateWelfare : SenState → List Nat
  | .y => [60, 80]
  | .z => [60, 50]
  | .x => [40, 50]

/-- THEOREM 12 — JOINT CONSISTENCY ON A SHARED OUTCOME SPACE (0 custom axioms):
    Directly defines the social choice relation on `SenState` via Convex-Shortfall Sufficientarianism
    `R a b := SuffShortfallBetter 50 (senStateWelfare a) (senStateWelfare b)` and proves that this
    SINGLE relation simultaneously satisfies `NoThreeCycle`, Weak Pareto, and symmetric Minimal
    Liberty for `nonMeddlesomePref`. -/
theorem fairness_and_social_choice_consistent :
    let R : SenState → SenState → Prop :=
      fun a b => SuffShortfallBetter 50 (senStateWelfare a) (senStateWelfare b)
    NoThreeCycle R ∧
    (∀ a b, (∀ ag, nonMeddlesomePref ag a b) → R a b) ∧
    ((nonMeddlesomePref .P .z .x → R .z .x) ∧ (nonMeddlesomePref .P .x .z → R .x .z)) ∧
    ((nonMeddlesomePref .L .y .z → R .y .z) ∧ (nonMeddlesomePref .L .z .y → R .z .y)) := by
  intro R
  have hyz : R .y .z := Or.inr ⟨by decide, by decide⟩
  have hzx : R .z .x := Or.inl (by decide)
  have hyx : R .y .x := Or.inl (by decide)
  refine ⟨?_, ?_, ⟨fun _ => hzx, False.elim⟩, ⟨fun _ => hyz, False.elim⟩⟩
  · intro a b c ⟨hab, hbc, hca⟩
    cases a <;> cases b <;> cases c <;>
      simp [R, SuffShortfallBetter, senStateWelfare, shortfallSq, sumWelfare] at hab hbc hca
  · intro a b hAll
    have hP := hAll .P
    have hL := hAll .L
    cases a <;> cases b <;> simp [nonMeddlesomePref] at hP hL
    exact hyx

end ContractualismAudit.FairnessAndSocialChoice
