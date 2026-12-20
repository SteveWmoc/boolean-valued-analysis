# Development Roadmap

This roadmap organizes the formalization by mathematical dependency and reusable API, rather than by the order of presentation in any one source.

The project remains exploratory. Experiments may be developed freely on working branches, but a component should enter the stable public library only through a focused roadmap milestone and review.

## Current baseline

The repository currently provides:

- raw Boolean-valued pre-sets as well-founded weighted trees;
- recursive Boolean truth values for equality and membership;
- reflexivity, symmetry, transitivity, and atomic substitution laws;
- extensional unary Boolean-valued predicates;
- bounded quantification over weighted children;
- canonical names for Mathlib ground-model pre-sets;
- generic Boolean-valued first-order structures and a lawful equality-sensitive layer;
- first-order formula semantics for the language of pure set theory;
- structural semantics for Mathlib-native relabeling, lifting, and syntactic substitution;
- Boolean-valued extensionality of bounded-formula and formula truth under free and bound assignments;
- syntactic set-bounded existential and universal quantifiers whose truth agrees with the weighted-child semantics;
- arbitrary indexed mixtures, Boolean partitions of arbitrary covered values, and the mixing lemma;
- a maximum principle for extensional Boolean-valued predicates and existential formula truth under an explicit Boolean-algebra smallness hypothesis;
- a separated Boolean-valued universe obtained by quotienting raw names by top-valued equality, with the full Boolean values of equality and membership descended to the quotient;
- a lawful set-theory structure on the separated carrier whose formula truth agrees exactly with the raw semantics after quotienting assignments;
- elementary descent of separated names by top-valued membership, with pointwise checked-name compatibility;
- ordinary `Prop`-valued semantics for the same pure set-theory syntax on Mathlib `PSet`, lawful under extensional pre-set equivalence;
- a Δ₀ predicate over the existing syntax and exact standard-name absoluteness for raw and separated canonical names, without a `Small` hypothesis;
- direct raw constructors for pairing and union, exact semantic specifications for empty/pair/union membership, and a characterization of Boolean equality by universal membership agreement;
- Boolean validity, on both raw and separated carriers, of ZF extensionality, empty set, pairing, and union;
- direct coefficient-restriction Separation for extensional predicates, formula-specialized Separation witnesses, and genuine first-order Separation-schema instances with arbitrary free parameters, all without a `Small` hypothesis;
- Boolean inclusion, size-free subset normalization, and a small-coded raw powerset constructor with exact membership semantics, together with raw and separated Boolean validity of the ZF powerset axiom under local `[Small.{u} 𝔹]`;
- direct von Neumann successor and a `ULift ℕ`-indexed Boolean-valued `ω`, with exact membership semantics and raw/separated Boolean validity of ZF Infinity without a `Small` hypothesis;
- a public size-free structural proof of ZF Foundation in which induction on raw names forces arbitrary membership truth below the truth value of having a membership-minimal member, with raw and separated Boolean validity and no rank or witness-selection machinery;
- genuine first-order Collection and total-functional Replacement schema
  instances with arbitrary finite parameter blocks, raw/separated Boolean
  validity, and the existing local `[Small.{u} 𝔹]` maximum-principle boundary;
- a project-owned bounded Hilbert calculus with classical logical/equality
  axioms, deterministic universal closure, and generic raw/separated
  Boolean-valued soundness;
- an explicit sentence theory containing exactly the currently validated fixed
  ZF axioms and universally closed Separation, Collection, and Replacement
  instances, together with raw and separated theorem-consequence Transfer
  Principles under local `[Small.{u} 𝔹]`;
- a genuine object-language Choice sentence proved raw/separated top-valued by
  a coherent first-member Boolean decomposition, and a separately named ZFC
  sentence theory extending the exact ZF package with corresponding raw and
  separated theorem-consequence Transfer Principles;
- canonical rational names, a checked Kuratowski-pair graph for strict rational
  order, Takeuti closed upper rational cuts, and separated internal reals with
  exact rational profile equations, all without a new `Small` or `Nontrivial`
  assumption;
- Hilbert-free real-indexed Boolean spectral families, Takeuti's rational-envelope
  construction, reconstruction of internal reals from rational restrictions,
  and a genuine equivalence `InternalReal 𝔹 ≃ SpectralFamily 𝔹`, again without
  a new `Small` or `Nontrivial` assumption.
- the full Hilbert-free M024 arithmetic/order layer on internal reals and
  spectral families: Boolean order/equality localization, addition, maximum,
  boundary-correct negation, absolute value, positivity, localized estimates,
  partition-of-unity mixing, and multiplication by Takeuti's sign-region
  decomposition, all without a new `Small` or `Nontrivial` assumption.
- the complete M025 definite-set/function layer: explicit definite
  presentations, general ordered pairs and functional graphs, the forward
  Proposition 1.4.1 realization, the two-direction Proposition 1.4.2
  correspondence with unique top-member recovery, and checked-natural
  sequence specializations. Ordinary `ℕ → InternalReal` sequences internalize
  under the local `[Small.{u} (SpectralFamily 𝔹)]` hypothesis needed only
  to collect the full internal-real codomain.

These components form the foundation for the milestones below.

## Milestone protocol

Each substantial milestone should have a specification in `docs/milestones/` containing:

1. **Purpose** — the mathematical capability being added.
2. **Dependencies** — existing project and Mathlib declarations used.
3. **Proposed API** — names and theorem shapes, prototyped with compiling signatures before proof work begins when practical.
4. **Acceptance tests** — examples or consequences that would expose a vacuous or incorrect definition.
5. **Non-goals** — nearby work deliberately excluded from the milestone.
6. **Review prompts** — the correctness, reuse, generality, API, and proof-quality questions most relevant to the change.

A milestone is complete when its public declarations are documented, its acceptance tests pass, it introduces no unexpected axioms or unfinished placeholders, and the main import file exports the intended API.

## R1. Structural formula semantics

### M001 — Relabeling, substitution, and formula extensionality — complete

Completed 2026-08-07.

Boolean truth is compatible with Mathlib's structural operations on terms and formulas:

- evaluation commutes with relabeling of free variables;
- truth is invariant under the corresponding relabeling of assignments;
- lifting of locally nameless bound variables has explicit semantics;
- syntactic substitution agrees with semantic substitution;
- formula truth is extensional in free and bound assignments with respect to Boolean-valued equality;
- ordinary pointwise Lean equality is available as a convenience corollary.

The implementation is generic over explicit Boolean-valued first-order structures where possible and uses `LawfulStructure` only for equality-sensitive extensionality. The acceptance suite is `Audit/M001Acceptance.lean`.

Specification and completion record: [`docs/milestones/001-formula-substitution.md`](docs/milestones/001-formula-substitution.md)

## R2. Syntactic set-bounded quantifiers

### M002 — Set-bounded formula constructors and semantics — complete

Completed 2026-08-08.

The set-theoretic formula layer now provides syntactic bounded existential and universal quantifiers built directly from Mathlib's locally nameless binders. Their direct truth values are the standard universe-wide quantifiers restricted by Boolean-valued membership, and M001 assignment transport proves that the formula body is extensional in the fresh bound variable. Consequently, the syntactic truth values agree with the existing weighted-child `BVSet.boundedExists` and `BVSet.boundedForall` definitions.

Mathlib-native free-variable substitution is compatible with the bounded quantifiers at the weighted semantic level: after substitution, the original bound term and body are evaluated under the induced semantic assignment from M001. Binder bookkeeping for free and pre-existing bound variables is covered by the executable acceptance suite `Audit/M002Acceptance.lean`.

Specification and completion record: [`docs/milestones/002-set-bounded-quantifiers.md`](docs/milestones/002-set-bounded-quantifiers.md)

## R3. Mixing

### M003 — Direct mixtures and the mixing lemma — complete

Completed 2026-08-10.

The public API now provides arbitrary indexed direct mixtures of Boolean-valued sets. The primitive theorem uses the strongest natural local hypothesis: if coefficient overlaps force corresponding components Boolean-equal, then every coefficient forces the direct mixture equal to its component to at least that coefficient.

A separate Boolean-algebraic predicate `IsPartitionOf a b` packages pairwise zero overlap together with the coverage equation `⨆ i, a i = b`; `IsPartitionOfUnity` is the case `b = ⊤`. Pairwise disjointness alone implies the primitive overlap compatibility, while the join condition records the Boolean region covered by the mixture. Consequently the standard mixing lemma is available both below an arbitrary Boolean value and in the textbook partition-of-unity form.

The arbitrary-index construction subsumes finite mixtures by specialization to `Fin n`. The executable acceptance suite is `Audit/M003Acceptance.lean`.

Specification and completion record: [`docs/milestones/003-mixing.md`](docs/milestones/003-mixing.md)

## R4. Maximum principle

### M004 — Maximum principle — complete

Completed 2026-08-12.

The public API now extracts a small disjoint witness partition from an arbitrary indexed Boolean supremum and uses M003 mixing to prove that every extensional unary Boolean-valued predicate attains its full supremum. M001 formula truth transport specializes formula bodies to such predicates, so `SetTheory.exists_maximum_truth` produces a Boolean-valued set whose body truth is exactly the truth value of the corresponding existential formula.

The implementation keeps two foundational assumptions visible rather than conflating them: `[Small.{u} 𝔹]` supplies the universe-size condition needed to reindex a selected witness antichain inside the `BVSet` immediate-child universe, while classical choice in Lean's metatheory supplies the maximal antichain through Zorn's lemma and the `Shrink` reindexing machinery. No equality between the name and Boolean-algebra universes is imposed, and no object-level choice axiom is added to the Boolean-valued universe.

The executable acceptance suite is `Audit/M004Acceptance.lean` and includes the generic witness-partition API, predicate maximization, formula-body extensionality, existential maximization, and bottom-valued edge cases.

Specification and completion record: [`docs/milestones/004-maximum-principle.md`](docs/milestones/004-maximum-principle.md)

## R5. Separated universe, ascent, and descent

### M005 — Separated Boolean-valued universe — complete

Completed 2026-08-14.

The public API now provides the extensional quotient of raw names by top-valued Boolean equality:

```text
BVSet.TopEq x y  :↔  BVSet.bvEq x y = ⊤.
```

`BVSet.Separated` is an ordinary Lean quotient by this relation. Exact representative-invariance theorems show that the full Boolean values of equality and membership are unchanged by top-equal replacement, so both relations descend to the quotient without collapsing intermediate truth values. Ordinary Lean equality on separated elements is characterized exactly by descended Boolean equality having value `⊤`.

Canonical ground-model names pass through the quotient by `BVSet.checkSeparated`, preserving and reflecting the existing extensional equality and membership results. Raw `BVSet` remains the recursive implementation layer; the quotient exposes no chosen representatives.

The implementation keeps the name and Boolean-algebra universes independent, adds no `[Small.{u} 𝔹]` assumption, and introduces no Zorn, `Shrink`, or representative-choice machinery. `Audit/M005Acceptance.lean` is compiled by pinned CI.

Specification and completion record: [`docs/milestones/005-separated-universe.md`](docs/milestones/005-separated-universe.md)

### M006 — Ascent/descent core and separated semantics bridge — complete

Completed 2026-08-17.

M006 turns the M005 quotient into the extensional semantic carrier needed by R6 while keeping recursive set construction on raw `BVSet` names.

`SetTheory.separatedStructure` interprets the existing Mathlib set-theory language directly on `BVSet.Separated` using descended equality and membership and satisfies the generic `LawfulStructure` interface. `SetTheory.separatedTruth_toSeparated` proves that applying `BVSet.toSeparated` pointwise to raw free and bound assignments preserves the **entire Boolean truth value** of every bounded formula; ordinary-formula and sentence corollaries follow.

The universal-quantifier case compares the infimum over the quotient carrier with the infimum over raw representatives by quotient induction. No representative-selection function, `Small` hypothesis, `Shrink`, Zorn argument, or equality of universes is introduced.

The final core operation is elementary descent:

```text
BVSet.Separated.descent x =
  { y | BVSet.Separated.mem y x = ⊤ }.
```

Over a nontrivial Boolean algebra, canonical names satisfy the expected pointwise compatibility

```text
checkSeparated x ∈ Separated.descent (checkSeparated y) ↔ x ∈ y.
```

No stronger image characterization is asserted: mixtures may have top-valued membership in a checked name without being Lean-equal to one fixed checked member. A general ascent of arbitrary external families of separated elements remains deliberately deferred because constructing a raw internal name from quotient elements raises representative-selection and size questions that should be answered only when a Transfer-facing use fixes the required interface.

`Audit/M006Acceptance.lean` covers the separated structure, reuse of M001 formula extensionality, exact raw/separated formula comparison, elementary descent, and checked-name compatibility in pinned CI.

Specification and completion record: [`docs/milestones/006-ascent-descent.md`](docs/milestones/006-ascent-descent.md)

## R6. Transfer and ZFC fragments

R6 is intentionally split into several layers rather than treating “Transfer” as a single theorem:

1. compare ordinary ground truth with Boolean-valued truth on canonical names;
2. prove selected ZF/ZFC axioms have Boolean value `⊤`;
3. isolate the logical soundness needed to pass from Boolean-valid axioms to Boolean-valid theorems;
4. later build typed ascent/descent interfaces for algebraic and analytic applications.

### M007 — Ground semantics and Δ₀ standard-name absoluteness — complete

Completed 2026-08-18.

M007 interprets the existing Mathlib set-theory syntax on `PSet` with ordinary `Prop` truth values through `SetTheory.groundStructure`, and proves that this structure is lawful with respect to `PSet.Equiv`. Ground formula wrappers reuse the generic M001 evaluator rather than introducing a parallel semantic engine.

`SetTheory.BoundedFormula.IsDelta0` is an inductive predicate over the existing syntax. It admits falsum, equality, membership, implication, and quantifiers introduced through the project’s `boundedExists` and `boundedForall` constructors; there is no constructor for unrestricted quantification.

The core theorem `SetTheory.truth_check_of_delta0` proves an exact comparison for independent universes `u`, `v`, and `w`:

```text
truth φ (check ∘ assignment) (check ∘ boundAssignment)
  = classicalValue (groundTruth φ assignment boundAssignment).
```

The bounded induction steps use M002’s weighted-child semantics. Ground bounded quantifiers are separately reduced to the actual `PSet` children of their bounding term, while `BVSet.boundedExists_check` and `BVSet.boundedForall_check` reduce the checked Boolean side to those same checked children. Atomic cases reuse the canonical-name `⊤`/`⊥` dichotomies, and Boolean implication is handled by the classical-value embedding.

`SetTheory.separatedTruth_checkSeparated_of_delta0` is then obtained through the exact M006 raw/separated truth bridge, so the downstream Transfer-facing carrier remains `BVSet.Separated`.

M007 introduces no `[Small.{u} 𝔹]`, no general ascent, no quotient representative selector, no `Shrink` or Zorn machinery, and no equality between universes. `Audit/M007Acceptance.lean` exercises the ground structure, bounded child semantics, atomic and nested bounded Δ₀ formulas, rejection of an unrestricted universal formula, and the exact raw and separated comparison theorems.

Specification and completion record: [`docs/milestones/007-delta0-absoluteness.md`](docs/milestones/007-delta0-absoluteness.md)
### M008 — First Boolean-valid ZF fragment — complete

Completed 2026-08-19.

M008 proves Boolean validity for the first four genuinely unbounded ZF axioms in the project: extensionality, empty set, pairing, and union. These are statements about arbitrary Boolean-valued names, not canonical-name consequences of M007.

The raw constructive layer provides `BVSet.pair` and `BVSet.union`, together with exact semantic equations for empty, pair, and union membership. The union construction flattens weighted grandchildren with coefficient `outer ∧ inner`, and `BVSet.mem_union` identifies its membership truth exactly with M002 weighted `boundedExists` semantics.

Extensionality is isolated semantically in `BVSet.extensionality_le_bvEq` and strengthened to the exact characterization `BVSet.bvEq_eq_iInf_mem_iff`: Boolean-valued equality is precisely universal Boolean agreement of membership.

`SetTheory.ZF.extensionality`, `.emptySet`, `.pairing`, and `.union` are actual closed sentences in the existing Mathlib syntax. The union sentence uses the project’s syntactic set-bounded existential for its inner quantifier. Their validity theorems are `ZF.isTrue_extensionality`, `ZF.isTrue_emptySet`, `ZF.isTrue_pairing`, and `ZF.isTrue_union`, with explicit witnesses for the three existential axioms.

`SetTheory.separatedIsTrue_of_isTrue` transports raw sentence validity through M006, yielding the corresponding four separated validity theorems without duplicating the constructive proofs.

M008 introduces no `[Small.{u} 𝔹]`, maximum-principle detour, `Shrink`, Zorn argument, general ascent, quotient representative selector, or equality between universes. `Audit/M008Acceptance.lean` checks the constructor equations, extensionality characterization, raw axiom validity, and separated validity in pinned CI.

Specification and completion record: [`docs/milestones/008-first-zf-fragment.md`](docs/milestones/008-first-zf-fragment.md)

### M009 — Boolean-valued Separation — complete

Completed 2026-08-20.

M009 adds Separation by a direct local construction on an existing raw name. `BVSet.separate x φ` keeps the source index and children and replaces each coefficient `x.weight i` by `x.weight i ⊓ φ (x.child i)`. For arbitrary `φ`, membership is exactly the corresponding weighted existential over source children; for extensional `φ`, this sharpens to

```text
BVSet.mem z (BVSet.separate x φ) = BVSet.mem z x ⊓ φ z.
```

The formula-specialized witness `SetTheory.separateFormula` uses the lawful-layer theorem `truth_snoc_extensional_core`, which was moved out of the maximum-principle dependency path so Separation imports no Zorn or `Small` machinery.

`SetTheory.ZF.separationInstance φ` packages the result as a genuine formula in the existing Mathlib locally nameless syntax. For a one-bound-variable formula body `φ(z)` with arbitrary free parameters, it encodes

```text
∀ x, ∃ y, ∀ z, z ∈ y ↔ (z ∈ x ∧ φ z).
```

`ZF.formulaTruth_separationInstance_top` proves that every such instance has value `⊤` under every raw assignment. `ZF.separatedFormulaTruth_separationInstance_top` transports the same value to assignments obtained by quotienting raw parameters through M006; it does not select quotient representatives.

M009 preserves independent name and Boolean-algebra universes and requires no `[Small.{u} 𝔹]`, maximum-principle witness extraction, `Shrink`, Zorn argument, general ascent, quotient representative selector, or second formula syntax. `Audit/M009Acceptance.lean` checks the direct constructor, exact semantic equations, formula specialization, semantic schema validity, genuine first-order schema packaging, and raw/separated top-valued results in pinned CI.

Specification and completion record: [`docs/milestones/009-separation.md`](docs/milestones/009-separation.md)

### M010 — Powerset size boundary and implementation design — complete

Completed 2026-08-22.

M010 resolves the first explicit size boundary encountered by the direct ZF constructors. Boolean inclusion should reuse M002 weighted bounded universal semantics,

```text
subsetValue z x := boundedForall z (fun y => mem y x),
```

with its exact unrestricted form `⨅ y, mem y z ⇨ mem y x`. M009 then normalizes every potential subset `z` to `separate x (fun y => mem y z)` and M008 extensionality gives the key lower bound

```text
subsetValue z x ≤ bvEq z (normalizeSubset x z).
```

The raw powerset witness only needs to collect coefficient restrictions of the existing children of `x`. The family of all coefficient assignments has shape `x.Index → 𝔹`, which need not lie in `Type u`; M010 therefore chooses the local interface `[Small.{u} 𝔹]` and internally reindexes coefficients through `Shrink.{u} 𝔹`. This preserves independent name/coefficient universes and does not globalize smallness to the size-free semantics or earlier ZF fragments.

`docs/probes/M010PowersetDesign.lean` is an executable feasibility proof rather than a signature-only sketch. It constructs the proposed small-coded powerset shape and proves the exact candidate equation

```text
mem z (powersetShape x) = subsetValue z x.
```

The probe imports the direct constructor/Separation path plus `Mathlib.Logic.Small.Basic`; it does not use the M004 maximum-principle/Zorn route or select quotient representatives. Representation-sensitive coefficient restrictions and `Shrink` codes are intentionally implementation details rather than the proposed semantic public API.

Specification and completion record: [`docs/milestones/010-powerset-design.md`](docs/milestones/010-powerset-design.md)

### M011 — Powerset constructor and Boolean validity — complete

Completed 2026-08-22.

M011 promotes the M010 feasibility proof into the public set-theory API. `BVSet.subsetValue` is definitionally the M002 weighted bounded universal and `BVSet.subsetValue_eq_iInf_mem` gives the exact unrestricted first-order inclusion semantics. The size-free normalization

```text
BVSet.normalizeSubset x z := BVSet.separate x (fun y => BVSet.mem y z)
```

satisfies

```text
BVSet.subsetValue z x ≤ BVSet.bvEq z (BVSet.normalizeSubset x z).
```

Under the local hypothesis `[Small.{u} 𝔹]`, `BVSet.powerset x` collects the internally coded coefficient restrictions while keeping all `Shrink` and raw representation machinery private. Its principal theorem is exact:

```text
BVSet.mem z (BVSet.powerset x) = BVSet.subsetValue z x.
```

`SetTheory.ZF.powerset` is the genuine closed sentence `∀ x, ∃ p, ∀ z, z ∈ p ↔ ∀ y, y ∈ z → y ∈ x`. `ZF.sentenceTruth_powerset` reduces it to the public inclusion semantics, `ZF.isTrue_powerset` uses the explicit raw powerset witness, and `SetTheory.separatedIsTrue_powerset` transports validity through the exact M006 sentence bridge.

M011 confirms D009: inclusion and normalization remain size-free; `[Small.{u} 𝔹]` occurs only at the collection/validity boundary; independent universes are preserved; and the powerset path imports neither the M004 maximum-principle/Zorn machinery nor a quotient representative selector. `Audit/M011Acceptance.lean` checks exact membership semantics, the sentence packaging, raw/separated validity, and the empty-subset edge case without `Nontrivial 𝔹`.

Specification and completion record: [`docs/milestones/011-powerset.md`](docs/milestones/011-powerset.md)

### M012 — Boolean-valued Infinity — complete

Completed 2026-08-24.

M012 proves Infinity by a direct construction inside the Boolean-valued universe. `BVSet.succ x` is the von Neumann successor with exact semantics

```text
BVSet.mem z (BVSet.succ x) = BVSet.mem z x ⊔ BVSet.bvEq z x.
```

Boolean equality is preserved from below by successor, so iterating `succ` from `∅` gives finite von Neumann names that interact correctly with arbitrary Boolean-valued approximations. `BVSet.omega` collects these names over `ULift.{u} ℕ`, with every coefficient equal to `⊤`, and satisfies

```text
BVSet.mem z BVSet.omega = ⨆ n : ℕ, BVSet.bvEq z (BVSet.natName n).
```

In particular, `∅` belongs to `omega` with value `⊤`, and arbitrary membership is successor-closed at the same Boolean degree:

```text
BVSet.mem z BVSet.omega ≤ BVSet.mem (BVSet.succ z) BVSet.omega.
```

`SetTheory.ZF.infinity` is a genuine closed sentence asserting the existence of a set containing an empty set and closed under von Neumann successor. The syntax is factored into typed locally nameless helper bodies for reviewability. `ZF.isTrue_infinity` is witnessed by direct `BVSet.omega`, while `SetTheory.separatedIsTrue_infinity` follows through the exact M006 sentence bridge.

M012 is size-free with respect to the Boolean algebra: it introduces no `[Small.{u} 𝔹]`, `Shrink`, maximum-principle/Zorn dependency, quotient representative selector, ground-model `PSet.omega` witness, universe equality, or `Nontrivial 𝔹` assumption. `Audit/M012Acceptance.lean` checks the exact successor and omega semantics, independent universes, arbitrary-degree closure, genuine sentence packaging, and raw/separated validity.

Specification and completion record: [`docs/milestones/012-infinity.md`](docs/milestones/012-infinity.md)

### M013 — Foundation proof design — complete

Completed 2026-08-24.

M013 resolves the representation question raised after Infinity. The standard minimal-member form

```text
∀ x,
  (∃ y, y ∈ x) →
    ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
```

admits a direct proof from the inductive raw-name representation. At the semantic level the executable probe defines the Boolean value that a candidate `y` is a minimal member of `x` and proves the stronger structural estimate

```text
BVSet.mem y x ≤ minimalSup x,
```

where `minimalSup x` is the supremum of the Boolean values contributed by membership-minimal members of `x`.

The proof is structural induction on `y`. On the Boolean region where `y` is already disjoint from `x`, `y` itself contributes to the minimal-member supremum. On the complementary region, Boolean De Morgan laws expose a common member of `y` and `x`; unfolding membership in `y` reduces that overlap to an immediate child of `y`, atomic substitution transports the overlap to membership of that literal child in `x`, and the induction hypothesis descends.

Consequently the Boolean nonemptiness value of `x` is below its minimal-member value, so the Foundation implication is `⊤`. The same probe packages the genuine closed Foundation sentence in the existing Mathlib syntax and proves its exact reduction to this semantic value.

This route introduces no `[Small.{u} 𝔹]`, `Shrink`, rank object, least-rank selection, mixture, maximum-principle/Zorn dependency, ground-model reduction, quotient representative selector, universe equality, or `Nontrivial 𝔹` assumption. The design therefore confirms that the well-foundedness built into raw `BVSet` is visible semantically and is sufficient for Foundation.

The complete executable experiment is `docs/probes/M013FoundationDesign.lean`; it passed pinned CI and the then-active Tau Ceti architecture audit. The design record is [`docs/milestones/013-foundation-design.md`](docs/milestones/013-foundation-design.md).

### M014 — Boolean-valued Foundation — complete

Completed 2026-08-25.

M014 promotes the M013 design into the public module `BooleanValuedAnalysis.SetTheory.ZF.Foundation`. The raw API uses Foundation-prefixed semantic values and exposes the stronger structural theorem

```text
BVSet.mem_le_foundationMinimalSup :
  ∀ y x, BVSet.mem y x ≤ BVSet.foundationMinimalSup x.
```

Taking the supremum over candidate members gives

```text
BVSet.foundationNonemptyValue x ≤ BVSet.foundationMinimalSup x,
```

so the fixed-name implication `BVSet.foundationValue x` is always `⊤`.

`SetTheory.ZF.foundation` is the genuine closed minimal-member sentence

```text
∀ x,
  (∃ y, y ∈ x) →
    ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x.
```

`ZF.sentenceTruth_foundation` reduces its truth exactly to `⨅ x, BVSet.foundationValue x`, `ZF.isTrue_foundation` proves raw validity, and `SetTheory.separatedIsTrue_foundation` transports the same value through the exact M006 sentence bridge.

The focused Foundation module imports the direct `ZF.BasicAxioms` path, not the root aggregate. M014 therefore confirms D010 without introducing `[Small.{u} 𝔹]`, `Shrink`, rank minimization, mixing, maximum-principle/Zorn machinery, ascent, representative selection, universe equality, or `Nontrivial 𝔹`. `Audit/M014Acceptance.lean` imports that focused module directly and checks independent universes, the structural estimate, exact sentence semantics, and raw/separated validity.

Specification and completion record: [`docs/milestones/014-foundation.md`](docs/milestones/014-foundation.md)

### M015 — Replacement/Collection design — complete

Completed 2026-08-26.

For each literal child of a source name, M004 selects a maximizer for the formula-defined output predicate. The collecting name reuses the source's own index and coefficients, so the selected witness family already lies in `Type u`. The executable probe proves the weighted-child Collection kernel. This requires the existing local `[Small.{u} 𝔹]` maximum-principle boundary and metatheoretic classical selection, but no additional rank bound, `Shrink`, reindexing, universe equality, or object-language Choice.

Collection is the preferred primary schema because functionality is unnecessary for the direct construction. Replacement should be derived from Collection, a functionality antecedent, and M009 Separation of the collected codomain by the range predicate.

Design record: [`docs/milestones/015-replacement-collection-design.md`](docs/milestones/015-replacement-collection-design.md)

### M016 — Boolean-valued Collection and Replacement — complete

Completed 2026-08-28.
The public collecting name applies M004 independently to every literal child of the source and reuses that source's index type and coefficients. The resulting weighted Collection kernel is packaged as a genuine schema instance with exact raw semantics and raw/separated value `⊤` under local `[Small.{u} 𝔹]`.

Replacement is derived through the planned route: totality supplies the selected witnesses, functionality forces every competing output equal to the corresponding selected witness on its Boolean region, and M009 Separation cuts the collecting superset down to the exact semantic range. The standard total-functional Replacement schema is encoded in the existing Mathlib syntax and is raw/separated top-valued under the same local boundary.

M016 adds no global `Small` hypothesis, new rank or reindexing construction, general ascent, quotient representative selector, `Nontrivial 𝔹`, universe equality, or object-language Choice.

Completion record: [`docs/milestones/016-collection-replacement.md`](docs/milestones/016-collection-replacement.md)

### M017 — Boolean-valued logical soundness design — complete

Completed 2026-08-28.

Mathlib `v4.32.1` provides the project's locally nameless formulas and ordinary semantic theory consequence, but no syntactic derivation object. M017 therefore chooses a small project-owned bounded Hilbert kernel parameterized by an axiom family and closed under modus ponens, free-variable substitution, and universal generalization. Its soundness invariant is value `⊤` uniformly over every free- and bound-variable assignment.

The executable probe also constructs newest-bound-variable instantiation from native `toFormula`, substitution, and relabeling; proves the universal-instantiation and quantifier-distribution axioms top-valued; isolates `LawfulStructure` as exactly the equality-axiom boundary; and validates deterministic closure of bounded judgments to sentences. The logical kernel needs no `Small`, nonemptiness, ultrafilter, `Nontrivial 𝔹`, universe-equality, representative-choice, or ascent assumption.

Design record: [`docs/milestones/017-logical-soundness-design.md`](docs/milestones/017-logical-soundness-design.md)

### M018 — Boolean-valued logical soundness — complete

Completed 2026-08-29.

The public `FirstOrder.Soundness` module implements the bounded Hilbert derivation kernel, a conventional classical propositional and quantifier axiom basis, equality axioms controlled exactly by `LawfulStructure`, exact newest-variable instantiation, generic soundness by derivation induction, and deterministic universal closure for `Fin n`-parameter formulas. The derivation invariant is uniform value `⊤` for every free- and bound-variable assignment.

`SetTheory.LogicalSoundness` specializes the result to raw Boolean-valued names and transports provable consequences to the separated universe through the exact M006 sentence bridge. The logic layer contains no `Small`; any later size assumption enters only through whichever Boolean-valid set-theory axioms are selected. M018 adds no completeness theorem, object-language Choice, general ascent, or typed ascent, and continues to reserve the Transfer name for precise theory packaging.

Completion record: [`docs/milestones/018-logical-soundness.md`](docs/milestones/018-logical-soundness.md)

### M019 — Boolean-valid ZF theory packaging and Transfer — complete

Completed 2026-08-30.

`ZF.IsAxiom` now specifies the exact selected theory by cases: extensionality,
empty set, pairing, union, powerset, Infinity, Foundation, and every
deterministically closed `Fin k`-parameter instance of Separation, Collection,
and total-functional Replacement.  `ZF.theory` is the corresponding Mathlib
sentence set and is purely syntactic, with no size assumption.  Collection is
retained alongside Replacement because both belong to the validated M016
fragment; no Choice sentence is included.

The schema sentence constructors reuse M018's
`FirstOrder.Formula.universalClosure`.  Closed Separation remains size-free,
while closed Collection and Replacement retain the established local
`[Small.{u} 𝔹]` boundary.  A complete case split proves every theory member raw
top-valued, and the exact M006 sentence bridge gives separated memberwise
validity without representatives.  Full selected-theory validity needs
`Small` precisely because powerset, Collection, and Replacement are members.

`ZF.transfer` and `ZF.separatedTransfer` combine that concrete theory validity
with M018 soundness.  They state that an explicit M018 derivation from
`ZF.theory` yields raw or separated Boolean truth value `⊤`.  These are the
first results assigned the **Transfer Principle** name.  They assert syntactic
theorem consequence, not logical completeness or semantic consequence.

M019 adds no new ZF axiom proof, object-language Choice, completeness theorem,
general ascent, or typed ascent.  General ascent of arbitrary separated
families and typed ascents of functions, relations, homomorphisms, vector
spaces, operators, and other structures remain deferred until a concrete R7
application specifies the necessary size, extensionality, and functorial
requirements.

Completion record: [`docs/milestones/019-zf-theory-transfer.md`](docs/milestones/019-zf-theory-transfer.md)

## R7. Applications

### M020 — Takeuti Part I formalization design — complete

Completed 2026-08-31.

M020 selects Gaisi Takeuti's *Two Applications of Logic to Mathematics*, Part I,
as the first concrete R7 application. The design maps Chapters 1–2 onto the
existing foundation, identifies object-language Choice as the first missing
set-theoretic ingredient, and freezes a Hilbert-free Boolean spectral-family
layer between internal reals and later self-adjoint-operator realization.

The first concrete typed-ascent consumer is Takeuti §1.4: definite internal
sets and functions. This resolves the question of what should drive the first
typed ascent interface without introducing a speculative universal structure
transport mechanism. Chapter 2 will reuse Mathlib `AEEqFun` on the function
side and will introduce a focused measure-algebra quotient only when M031
requires it.

Specification and design record: [`docs/milestones/020-takeuti-part-i-design.md`](docs/milestones/020-takeuti-part-i-design.md)

### M021 — Boolean-valued Choice and ZFC Transfer — complete

Completed 2026-09-03.

M021 proves a genuine object-language Axiom of Choice in the standard
disjoint-family/choice-set form. A fixed metatheoretic well-order cuts each raw
membership value into disjoint first-member Boolean pieces. These pieces cover
the full nonemptiness value and are local under Boolean equality of source
sets, which supplies the coherence missing from naive independent raw-witness
selection.

Only nonzero first-member pieces are collected into the canonical raw choice
set. Their coefficients inject into `𝔹`, so the existing local
`[Small.{u} 𝔹]` boundary permits reindexing through `Shrink.{u}`. The core
cross-family overlap estimate is size-free; `Small` enters only when the support
is collected into one `BVSet` node.

`ZF.choice` is a closed first-order sentence in the existing pure set-theory
syntax. Its exact semantic reduction and the canonical choice-set theorem give
raw and separated truth value `⊤` under `[Small.{u} 𝔹]`.

M021 leaves the exact M019 `ZF.theory` unchanged. `ZFC.IsAxiom` instead embeds
every `ZF.IsAxiom` and adds one Choice case; `ZFC.theory` is the resulting
sentence set. Memberwise raw/separated validity plus M018 soundness provide
`ZFC.transfer` and `ZFC.separatedTransfer` with the same syntactic-derivability
meaning as M019.

The proof keeps the metatheoretic classical-choice boundary explicit: the fixed
well-order and support coding construct a raw Boolean-valued witness, while the
internal object-language Choice sentence is separately proved top-valued.

Completion record: [`docs/milestones/021-choice-zfc-transfer.md`](docs/milestones/021-choice-zfc-transfer.md)

### M022 — Internal arithmetic and Dedekind reals — complete

Completed 2026-09-08.

M022 reuses M012's finite von Neumann names and proves they agree exactly with
the corresponding checked `PSet.ofNat` ordinals. Ground rationals are coded
behind the public `BVSet.ratName`/`BVSet.rationals` API; checked rational
equality is exactly classical equality embedded in the coefficient Boolean
algebra.

Strict rational order is represented by a genuine checked set-theoretic graph
of Kuratowski ordered pairs. Membership of `BVSet.ratPairName q r` in
`BVSet.ratLtGraph` is exactly `classicalValue (q < r)`, so the concrete rational
coding remains absent from downstream statements.

Takeuti's Chapter 1 convention is implemented by the closed upper rational cut
`{q : ℚ | x ≤ q}`. Checked classical cuts are Boolean-included in the rational
carrier and have the exact profile `classicalValue (x ≤ q)`. On separated
names, `BVSet.Separated.upperCutValue` requires rational inclusion together with
empty total intersection, full total union, and rational right-continuity.
`InternalReal` packages a separated name with a proof that this value is `⊤`.
Every classical real has a checked `InternalReal`, and the three profile
equations are public for arbitrary internal reals.

`SetTheory.InternalRealSyntax.upperCutFormula` separately exposes the same
Chapter 1 cut conditions as a genuine formula in the existing pure-set-theory
syntax. Rational order is expanded through Kuratowski-pair membership in the
supplied relation graph, and `upperCutFormula_isDelta0` certifies that every
quantifier is set-bounded.

M022 introduces no new global `Small.{u} 𝔹` or `Nontrivial 𝔹` assumption and
keeps name and coefficient universes independent. `Audit/M022Acceptance.lean`
checks the complete public surface in pinned CI.

Completion record: [`docs/milestones/022-internal-arithmetic-dedekind-reals.md`](docs/milestones/022-internal-arithmetic-dedekind-reals.md)

### M023 — Internal reals and Boolean spectral families — complete

Completed 2026-09-10.

M023 introduces the Hilbert-free `SpectralFamily 𝔹`: an increasing real-indexed
Boolean family with total intersection `⊥`, total union `⊤`, and right-continuity.
Takeuti's rational-envelope construction extends an M022 rational truth profile
by

```text
E λ = ⨅ q : {q : ℚ // λ < (q : ℝ)}, P q.
```

For every internal real this envelope satisfies the spectral-family axioms and
recovers the original profile exactly at rational indices. Conversely, an
arbitrary spectral family is restricted to the rationals and represented by a
Boolean-valued rational-subset name with exact checked-rational membership.
Rational restrictions inherit the M022 endpoint and right-continuity equations,
so they reconstruct genuine `InternalReal` values.

The difficult inverse is proved extensionally on the separated carrier rather
than by choosing quotient representatives. A top-valued rational subset has the
exact support expansion

```text
mem z x = ⨆ q : ℚ, bvEq z (ratName q) ⊓ profile x q,
```

so two such subsets with equal rational profiles are equal as separated names.
This yields both round trips as ordinary Lean equalities and packages the result
as

```text
internalRealEquivSpectralFamily : InternalReal 𝔹 ≃ SpectralFamily 𝔹.
```

M023 adds no Hilbert-space structure, `[Small.{u} 𝔹]`, or `Nontrivial 𝔹`
assumption. `Audit/M023Acceptance.lean` checks the spectral axioms, rational
restriction/reconstruction, support expansion, both inverse laws, and the
packaged equivalence in pinned CI.

Completion record: [`docs/milestones/023-spectral-families.md`](docs/milestones/023-spectral-families.md)

### M024 — Spectral arithmetic, order, localization, and mixing — complete

Completed 2026-09-20.

M024 now supplies the Hilbert-free Boolean/spectral content of Takeuti §1.3
through Proposition 1.3.12: exact Boolean order truth, reverse spectral order,
localization and equality on arbitrary Boolean regions, addition, maximum,
boundary-correct negation, absolute value, positivity, localized absolute
estimates, partition-of-unity mixing, and multiplication by the nine sign
regions. The implementation requires only `CompleteBooleanAlgebra 𝔹` and
introduces no new `Small`, `Nontrivial`, representative-selection, or
operator-theoretic boundary.

Completion record:
[`docs/milestones/024-spectral-arithmetic-order-localization.md`](docs/milestones/024-spectral-arithmetic-order-localization.md)

### M025–M035 — Takeuti Part I / Chapter 2 implementation sequence

**M025 is complete.** Its public definite presentations, extensional maps,
function-graph semantics, and recovery theorem implement the Hilbert-free
content of Takeuti Propositions 1.4.1–1.4.2. The generic reverse direction
recovers unique external maps into the full top-valued member carrier;
checked-natural sequences have both directions as well. The ordinary
internal-real sequence interface has a forward realization theorem, with the
size hypothesis localized to collecting the canonical internal-real codomain.

An internal function into that canonical codomain is not yet known to recover
an `InternalReal`-typed sequence: the upper-cut closure of arbitrary
top-valued real-codomain members under Boolean mixing remains to be proved
before such a reverse theorem can be stated. M025 introduces no universal
ascent mechanism or public quotient representative selector.

M026–M029 develop the operator, convergence, semigroup,
Banach-projection, simultaneous-spectrum, and functional-calculus layers of
Chapter 1. **M026a–M026b are implemented.** The Hilbert-space boundary is now
explicit and public: an abstract `SpectralFamily 𝔹` is realized only after
choosing a faithful complete representation of `𝔹` by closed Hilbert
subspaces/orthogonal projections, producing a right-continuous Hilbert
spectral resolution with pairwise commuting threshold projections. M026c is complete: half-open spectral increments, finite real-weighted
self-adjoint step sums, refinement monotonicity, exact interval splitting,
finite Pythagorean norm identities, and a fixed finite-family Cauchy estimate
are public. These provide the control layer needed for bounded spectral
integration. M026d is now underway with explicit symmetric support witnesses
for bounded resolutions, deliberately avoiding any hidden choice of a preferred
bound. The canonical right-endpoint dyadic grid and its finite self-adjoint
spectral step approximants are now public, with exact endpoint calibration and
pairwise separation/commutation of distinct cells. Exact level-to-level dyadic
refinement is also public: every coarse interval and common-weight term splits
into its two children at the next level. The subsequent slices establish quantitative refinement control, the bounded
self-adjoint norm limit, local interval estimates, exact jump eigenspaces,
and convergence of general finite tagged partitions whose projections
exhaust the identity and whose widths tend to zero. Radius independence
now follows by applying the finite tagged error estimate to the dyadic grid
of any other valid radius and using uniqueness of norm limits. The shifted integral
splits into two orthogonal positive candidates; the above-threshold candidate's
kernel is exactly the supplied spectral subspace. Both candidates are now
identified with the intrinsic CFC parts. Bounded integrals determine the resolution
and, for a fixed faithful representation, the Boolean spectral family.
Next comes unbounded self-adjoint `LinearPMap`
realization and transport of M024's operator-facing theorems.

M027 takes the convergence and Bolzano–Weierstrass interpretations and can
address the real-typed recovery boundary when required. M030 isolates the
orthomodular quantum-logic boundary. M031–M035 cover the measure-algebra side
of Chapter 2.

M025 specification and completion record:
[`docs/milestones/025-definite-sets-typed-functions.md`](docs/milestones/025-definite-sets-typed-functions.md)

M026 specification:
[`docs/milestones/026-projection-operator-realization.md`](docs/milestones/026-projection-operator-realization.md)

## Review rubric

Every library-facing pull request should be examined under the following headings:

- **Mathematical correctness:** Does the Lean statement express the intended standard notion, and could it be true for accidental or vacuous reasons?
- **Representation sanity:** Does the implementation support the later induction and extensionality principles without exposing unnecessary internals?
- **Reuse:** Are existing Mathlib and project abstractions used rather than duplicated?
- **Generality:** Are assumptions no stronger than the natural proof requires, without making the API unusably abstract?
- **API quality:** Can downstream files use the result without unfolding implementation details?
- **Proof quality:** Are proofs understandable, stable under modest refactoring, and supported by appropriately scoped helper lemmas?

The pull request template turns these questions into a lightweight recurring review pass.
