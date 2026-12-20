# Boolean-Valued Analysis

[![CI](https://github.com/SteveWmoc/boolean-valued-analysis/actions/workflows/ci.yml/badge.svg)](https://github.com/SteveWmoc/boolean-valued-analysis/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22696492.svg)](https://doi.org/10.5281/zenodo.22696492)

AI tools are used extensively in the development of this project, including in code, proofs, documentation, and review. The work should be judged on its mathematical and technical merits. If you object in principle to AI-assisted research or software development, we respectfully suggest that this is not the project for you.

An experimental Lean 4 formalization of the foundations of Boolean-valued set theory and Boolean-valued analysis.

> **Project status:** active research. The foundational API, structural first-order formula semantics, syntactic set-bounded quantifiers, mixing lemma, maximum principle, separated Boolean-valued universe, intrinsic formula semantics on the separated universe, elementary descent, ordinary ground semantics, Δ₀ standard-name absoluteness, the Boolean-valid ZF/ZFC axiom and schema constructions, generic Boolean-valued logical soundness, concrete ZF and ZFC sentence theories with raw/separated theorem-consequence Transfer Principles, the Takeuti internal-real/Boolean-spectral-family layer, Hilbert-free spectral arithmetic (M024), the definite-set/function correspondence with checked-natural sequences (M025), and bounded spectral integration with tagged-partition convergence and radius independence (M026d, in progress) are usable. The APIs may change as applications are developed.

## Mathematical overview

For a complete Boolean algebra `𝔹`, the project represents a Boolean-valued set as a well-founded tree whose immediate children carry coefficients in `𝔹`. It defines recursive Boolean truth values for equality and membership, proves their basic logical laws, embeds Mathlib ground-model pre-sets as canonical names, and interprets first-order formulas in the language of set theory.

The current development establishes that:

- Boolean-valued equality is reflexive, symmetric, and transitive;
- equality may be substituted into equality and both arguments of membership;
- unary Boolean-valued predicates can be packaged by an extensionality condition;
- bounded existential and universal quantifiers agree with universe-wide quantification restricted by Boolean-valued membership;
- canonical names preserve and, over a nontrivial Boolean algebra, reflect ground-model extensional equality and membership;
- equality and membership between canonical names take only the classical values `⊤` and `⊥`;
- first-order set-theoretic formulas have Boolean truth values, with logical connectives and quantifiers interpreted by the corresponding complete Boolean-algebra operations;
- Boolean-valued first-order semantics is generic over explicit structure objects, with equality-sensitive congruence isolated in `LawfulStructure`;
- term and formula semantics commute with Mathlib-native relabeling, bound-variable lifting, and capture-avoiding syntactic substitution;
- a project-owned bounded Hilbert calculus has a conventional classical logical and equality basis, with every derivation from a top-valued sentence theory uniformly top-valued and no logic-level `Small` assumption;
- bounded-formula and formula truth are extensional under pointwise Boolean-valued equality of assignments, with ordinary pointwise Lean equality available as a simpler corollary;
- syntactic set-bounded existential and universal quantifiers use Mathlib's locally nameless binders, have the standard restricted Boolean semantics, and agree with the existing weighted-child bounded quantifiers;
- free-variable substitution through syntactic set-bounded quantifiers agrees with M001 semantic substitution at the weighted-child level;
- direct sigma-family mixtures are available for arbitrary index types, with overlap-compatible coefficients forcing the expected component equalities;
- Boolean partitions of arbitrary values `b` and partitions of unity give the standard mixing lemma, while coverage is kept logically separate from overlap compatibility;
- under the explicit smallness hypothesis `[Small.{u} 𝔹]`, arbitrary indexed Boolean suprema admit small disjoint witness partitions, every extensional Boolean-valued predicate attains its full supremum, and every set-theoretic existential truth value is attained by a Boolean-valued witness;
- raw names admit a separated quotient by top-valued Boolean equality, while the full Boolean values of equality and membership descend unchanged to the quotient;
- ordinary Lean equality on separated names is exactly the `⊤` fiber of descended Boolean-valued equality, and canonical names retain their preservation/reflection properties after separation;
- the separated quotient carries its own lawful Boolean-valued first-order set-theory structure using descended equality and membership;
- quotienting raw assignments preserves the **entire Boolean truth value** of every bounded formula, ordinary formula, and closed sentence, with universal quantification compared by quotient induction rather than representative selection;
- elementary descent sends a separated name `x` to the external set of separated `y` with membership value `⊤`, and checked ground-model membership is exactly membership of `checkSeparated x` in the descent of `checkSeparated y`;
- the same pure set-theory syntax has an ordinary `Prop`-valued interpretation on Mathlib `PSet`, lawful with respect to `PSet.Equiv`, and set-bounded ground quantifiers reduce to the actual children of the interpreted bounding pre-set;
- the Δ₀ fragment is represented by a predicate over the existing syntax, and every Δ₀ formula evaluated on canonical names has exactly the classical Boolean value `⊤` or `⊥` of its ground truth; the same statement holds intrinsically on separated checked names through the M006 bridge;
- direct raw pairing and union names satisfy exact Boolean membership equations, while Boolean-valued equality is exactly universal agreement of membership;
- ZF extensionality, empty set, pairing, and union are encoded as genuine closed sentences and have Boolean truth value `⊤` for arbitrary raw names and, through the M006 bridge, on the separated carrier, without a `Small` hypothesis;
- direct coefficient restriction gives a raw Separation constructor with exact membership semantics for every extensional predicate, and first-order Separation-schema instances with arbitrary free parameters have Boolean truth value `⊤` on both raw assignments and their separated images, again without a `Small` hypothesis;
- Boolean inclusion `BVSet.subsetValue` is the M002 weighted bounded universal and agrees exactly with unrestricted first-order inclusion; M009 normalization gives a size-free representative theorem, while under local `[Small.{u} 𝔹]` the public `BVSet.powerset` constructor satisfies `BVSet.mem z (BVSet.powerset x) = BVSet.subsetValue z x` exactly;
- the ZF powerset axiom is a genuine closed sentence and has Boolean truth value `⊤` on raw and separated names under that same local smallness hypothesis, without using the maximum-principle/Zorn path or selecting quotient representatives;
- direct von Neumann successor satisfies `BVSet.mem z (BVSet.succ x) = BVSet.mem z x ⊔ BVSet.bvEq z x`, finite von Neumann names iterate this successor from `∅`, and a size-free `ULift ℕ`-indexed `BVSet.omega` has exact membership `⨆ n, BVSet.bvEq z (BVSet.natName n)`;
- membership in direct `omega` is closed under successor at the same Boolean degree, so the genuine ZF Infinity sentence has Boolean truth value `⊤` on raw and separated names without `Small`, `Nontrivial`, maximum-principle, or quotient-representative assumptions;
- structural induction on raw names proves `BVSet.mem y x ≤ BVSet.foundationMinimalSup x`; consequently the genuine minimal-member ZF Foundation sentence has Boolean truth value `⊤` on raw and separated names without `Small`, `Shrink`, rank minimization, mixing, maximum-principle, Zorn, `Nontrivial`, or representative-selection machinery;
- per-source-child maximizers give genuine first-order Collection instances, while functionality and Separation give exact total-functional Replacement instances; both schema families are raw/separated top-valued under the existing local `[Small.{u} 𝔹]` boundary;
- `ZF.IsAxiom` packages extensionality, empty set, pairing, union, powerset, Infinity, Foundation, and every deterministically closed finite-parameter Separation, Collection, and Replacement instance as the explicit assumption-free sentence set `ZF.theory`;
- every member of `ZF.theory` is raw and separated top-valued under `[Small.{u} 𝔹]`, and M018 syntactic soundness yields `ZF.transfer` and `ZF.separatedTransfer`: any sentence with an explicit project-calculus derivation from that exact theory has Boolean value `⊤` on the corresponding carrier;
- `ZF.choice` is a genuine closed first-order Choice sentence in the disjoint-family/choice-set form, and a direct first-member Boolean decomposition proves raw and separated truth value `⊤` under the same local `[Small.{u} 𝔹]` boundary;
- `ZFC.IsAxiom` extends the exact M019 ZF package by one additional Choice case, so `ZFC.theory`, `ZFC.transfer`, and `ZFC.separatedTransfer` provide the corresponding raw/separated theorem-consequence package without mutating `ZF.theory`;
- M022 reuses the existing finite von Neumann naturals, exposes canonical rational names and a genuine checked Kuratowski-pair graph for rational strict order, and proves exact checked equality/order semantics without adding `Small` or `Nontrivial` assumptions;
- Takeuti's Chapter 1 closed upper cut `{q : ℚ | x ≤ q}` gives a checked Boolean-valued rational subset whose profile has infimum `⊥`, supremum `⊤`, and the rational right-continuity equation `P r = ⨅ s : {s // r < s}, P s`;
- `InternalReal` packages a separated rational subset satisfying those upper-cut conditions at value `⊤`, every classical `x : ℝ` has a checked internal real with exact profile `classicalValue (x ≤ q)`, and a genuine pure-set-theory Δ₀ upper-cut formula is available for Transfer-facing syntax;
- M023 defines a Hilbert-free `SpectralFamily 𝔹` as an increasing, right-continuous real-indexed resolution of the identity in an arbitrary complete Boolean algebra and extends each internal-real rational profile by Takeuti's rational envelope;
- restriction of an arbitrary spectral family to rational thresholds reconstructs an internal real, rational-subset support and extensionality recover the separated name from its profile, and the two constructions are inverse as Lean equalities, yielding `internalRealEquivSpectralFamily : InternalReal 𝔹 ≃ SpectralFamily 𝔹` without new `Small` or `Nontrivial` assumptions;
- M024 transfers Hilbert-free arithmetic to the spectral-family side, including order and localization, addition, maximum, left-limit negation, absolute value, positivity, localized estimates, partition-of-unity mixing, and sign-region multiplication;
- M025 gives definite presentations, Boolean-extensional maps, functional graph realization, and both directions of Takeuti's Proposition 1.4.2, including unique recovery of an external map into top-valued codomain members;
- checked-natural sequence specializations support both general directions on `ω`, while ordinary `ℕ → InternalReal` sequences have forward internal realizations under a local `Small` assumption for the complete canonical real codomain.

Thus the project proves Boolean validity of its explicit ZFC sentence theory under `[Small.{u} 𝔹]` and has entered Takeuti's analytic layer through internal reals, spectral arithmetic, and definite-function correspondence. The Transfer Principles remain explicit syntactic theorem-consequence results; they do not assert logical completeness or semantic consequence. M025 does not yet recover an `InternalReal`-typed sequence from every function with values in the canonical real codomain.

## Repository layout

| Module | Contents |
| --- | --- |
| `BooleanValuedAnalysis.Basic` | Raw Boolean-valued pre-sets, projections, the empty name, and weighted singletons |
| `BooleanValuedAnalysis.Semantics` | Recursive Boolean-valued equality and membership |
| `BooleanValuedAnalysis.FirstOrder.Structure` | Generic Boolean-valued first-order structures and term/formula semantics |
| `BooleanValuedAnalysis.FirstOrder.Relabel` | Generic relabeling semantics |
| `BooleanValuedAnalysis.FirstOrder.Lift` | Generic locally nameless bound-variable lifting semantics |
| `BooleanValuedAnalysis.FirstOrder.Substitution` | Generic syntactic substitution semantics |
| `BooleanValuedAnalysis.FirstOrder.Lawful` | Equality and congruence laws for generic structures |
| `BooleanValuedAnalysis.FirstOrder.Soundness` | Bounded Hilbert calculus, logical/equality axioms, deterministic closure, and generic Boolean-valued soundness |
| `BooleanValuedAnalysis.FirstOrder.Extensional` | Boolean-valued assignment extensionality for formula truth |
| `BooleanValuedAnalysis.FirstOrder.Structural` | Structural convenience corollaries, including pointwise Lean equality |
| `BooleanValuedAnalysis.Formula` | Pure set-theory language and Boolean-valued set-theoretic formula semantics |
| `BooleanValuedAnalysis.SetTheory.*` | Set-theory specializations of structural semantics plus syntactic bounded quantifiers and their weighted semantics |
| `BooleanValuedAnalysis.SetTheory.Ground` | Ordinary `Prop`-valued semantics on Mathlib `PSet`, extensionality, and bounded-quantifier child semantics |
| `BooleanValuedAnalysis.SetTheory.SeparatedSemantics` | Lawful set-theory semantics on separated names and exact raw/separated truth comparison |
| `BooleanValuedAnalysis.SetTheory.LogicalSoundness` | Raw and separated consequences of derivations from top-valued set-theory sentence theories |
| `BooleanValuedAnalysis.SetTheory.Delta0` | Δ₀ syntax predicate, classical Boolean values, and exact raw/separated standard-name absoluteness |
| `BooleanValuedAnalysis.SetTheory.InternalArithmetic` | Hidden ground rational coding, canonical rational names, checked Kuratowski-pair strict-order graph, and checked classical upper cuts |
| `BooleanValuedAnalysis.SetTheory.InternalReal` | Separated rational inclusion, semantic upper-cut predicate, typed internal reals, and rational profile equations |
| `BooleanValuedAnalysis.SetTheory.InternalRealSyntax` | Genuine pure-set-theory upper-Dedekind-cut formula and its Δ₀ certificate |
| `BooleanValuedAnalysis.SetTheory.SpectralFamily` | Hilbert-free Boolean spectral families, rational envelopes, and the internal-real-to-spectral-family construction |
| `BooleanValuedAnalysis.SetTheory.SpectralFamilyCorrespondence` | Spectral-family reconstruction, rational-support extensionality, both inverse laws, and `InternalReal ≃ SpectralFamily` |
| `BooleanValuedAnalysis.SetTheory.SpectralOrderLocalization` / `.SpectralLocalization` | Boolean order truth, reverse spectral order, zero family, localization, and full Boolean order/equality localization laws |
| `BooleanValuedAnalysis.SetTheory.SpectralAddition` / `.SpectralMaximum` / `.SpectralNegation` | Takeuti spectral addition, maximum, and boundary-correct negation |
| `BooleanValuedAnalysis.SetTheory.SpectralAbsolutePositivity` / `.SpectralAbsoluteEstimate` | Subtraction, absolute value, positivity, and localized absolute-difference estimates |
| `BooleanValuedAnalysis.SetTheory.SpectralMixing` / `.SpectralPositiveMultiplication` / `.SpectralMultiplication` | Partition-of-unity mixing, positive product kernel, and full nine-sign-region multiplication |
| `BooleanValuedAnalysis.SetTheory.Definite` / `.OrderedPair` | Explicit definite presentations, top-valued displayed membership, and general Kuratowski-pair semantics |
| `BooleanValuedAnalysis.SetTheory.DefiniteFunction` / `.InternalFunction` | Boolean-extensional displayed maps, raw functional graphs, and Takeuti Proposition 1.4.1 |
| `BooleanValuedAnalysis.SetTheory.TopMemberFunction` / `.TopMemberFunctionRecovery` | Proposition 1.4.2 forward and reverse correspondence with unique top-member recovery |
| `BooleanValuedAnalysis.SetTheory.NaturalSequence` / `.InternalRealSequence` | Checked-natural sequence correspondence and ordinary internal-real sequence realization with local codomain smallness |
| `BooleanValuedAnalysis.SetTheory.ZF.Constructors` | Direct empty/pair/union semantic constructors and Boolean extensionality characterization |
| `BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms` | Closed ZF extensionality, empty-set, pairing, and union sentences with raw/separated Boolean validity |
| `BooleanValuedAnalysis.SetTheory.ZF.Separation` | Direct raw Separation constructor, exact membership semantics, formula-specialized witnesses, and separated compatibility |
| `BooleanValuedAnalysis.SetTheory.ZF.SeparationSchema` | First-order Separation-schema instances and raw/separated top-valued validity |
| `BooleanValuedAnalysis.SetTheory.ZF.Powerset` | Boolean inclusion, size-free subset normalization, small-coded powerset construction, and exact membership semantics |
| `BooleanValuedAnalysis.SetTheory.ZF.PowersetAxiom` | Closed ZF powerset sentence with raw/separated Boolean validity under local `Small` |
| `BooleanValuedAnalysis.SetTheory.ZF.Infinity` | Direct von Neumann successor and omega names, exact successor/omega semantics, and raw/separated Boolean validity of ZF Infinity |
| `BooleanValuedAnalysis.SetTheory.ZF.Foundation` | Structural minimal-member semantics and raw/separated Boolean validity of ZF Foundation |
| `BooleanValuedAnalysis.SetTheory.ZF.Collection` / `.CollectionSchema` | Per-source-child collecting names plus genuine raw/separated Collection-schema validity under local `Small` |
| `BooleanValuedAnalysis.SetTheory.ZF.Replacement` / `.ReplacementSchema` | Exact functional ranges derived by Separation plus genuine raw/separated Replacement-schema validity under local `Small` |
| `BooleanValuedAnalysis.SetTheory.ZF.Transfer` | Exact selected ZF sentence theory, deterministic schema closure, memberwise raw/separated validity, and both Transfer Principles |
| `BooleanValuedAnalysis.SetTheory.ZF.Choice` | First-member Boolean decomposition, small support coding, choice-set construction, and the semantic Choice theorem |
| `BooleanValuedAnalysis.SetTheory.ZF.ChoiceAxiom` | Genuine closed Choice sentence with exact semantics and raw/separated Boolean validity |
| `BooleanValuedAnalysis.SetTheory.ZFC.Transfer` | Separate ZFC sentence theory extending exact `ZF.theory` by Choice, with raw/separated memberwise validity and Transfer |
| `BooleanValuedAnalysis.Equality` | Equivalence laws and atomic substitution |
| `BooleanValuedAnalysis.Extensional` | Extensional unary Boolean-valued predicates |
| `BooleanValuedAnalysis.Bounded` | Weighted-child bounded existential and universal quantification |
| `BooleanValuedAnalysis.Canonical` | Canonical ground-model names and preservation/reflection theorems |
| `BooleanValuedAnalysis.Mixing` | Direct mixtures, Boolean partitions, compatibility estimates, and mixing lemmas |
| `BooleanValuedAnalysis.Maximum` | Small witness partitions, predicate maximization, formula-body extensionality, and the existential maximum principle |
| `BooleanValuedAnalysis.Separated` | Top-valued equality quotient, full descended Boolean equality/membership, and separated canonical names |
| `BooleanValuedAnalysis.Descent` | Elementary descent by top-valued separated membership and checked-name compatibility |
| `BooleanValuedAnalysis` | Main import file exporting the complete public development |

## Quick start

The exact Lean and Mathlib versions are pinned by `lean-toolchain`,
`lakefile.toml`, and `lake-manifest.json`. The planned v0.2.0 release pins
**Lean v4.34.1** and **Mathlib v4.34.1** (commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`).

For a task-oriented introduction to imports, Boolean-valued notation, raw and
separated names, formula semantics, and the module map, see the [API user
guide](docs/API_GUIDE.md).

```sh
git clone https://github.com/SteveWmoc/boolean-valued-analysis.git
cd boolean-valued-analysis
lake build
```

To use the whole library from another file:

```lean
import BooleanValuedAnalysis

open BooleanValued
open BooleanValued.BVSet
open scoped BooleanValued.BVSet
```

The scoped notations are:

```lean
x =ᴮ y
x ∈ᴮ y
```
Both expressions denote elements of the coefficient Boolean algebra, not Lean propositions.

## Roadmap

1. **Structural formula semantics (M001): complete.** Relabeling, lifting, syntactic substitution, and formula extensionality are in the public API and covered by an executable acceptance probe.
2. **Syntactic set-bounded quantifiers (M002): complete.** Bounded existential and universal formulas agree with the weighted-child semantics and are covered by an executable substitution/binder acceptance probe.
3. **Mixing (M003): complete.** Arbitrary indexed mixtures, partitions of arbitrary Boolean values, and the partition-of-unity mixing lemma are public and covered by an executable acceptance suite.
4. **Maximum principle (M004): complete.** Small witness partitions, maximization of extensional Boolean-valued predicates, and realization of existential formula truth are public and covered by an executable acceptance suite.
5. **Separated Boolean-valued universe (M005): complete.** Raw names are quotiented by top-valued equality while full Boolean equality and membership descend to the quotient; canonical names pass through separation.
6. **Ascent/descent core and separated semantics bridge (M006): complete.** The lawful separated set-theory structure, exact raw/separated formula-truth bridge, elementary descent, and checked-name compatibility are implemented. General ascent remains deliberately deferred until a Transfer-facing use fixes its size and representation requirements.
7. **Ground semantics and Δ₀ standard-name absoluteness (M007): complete.** The same set-theory syntax is interpreted on ground `PSet`, and Δ₀ truth on `check`/`checkSeparated` parameters agrees exactly with classical ground truth without a `Small` hypothesis.
8. **First Boolean-valid ZF fragment (M008): complete.** Extensionality, empty set, pairing, and union are Boolean-valid on raw and separated carriers using direct constructors and no maximum-principle smallness assumption.
9. **Boolean-valued Separation (M009): complete.** Direct coefficient restriction realizes Separation for arbitrary extensional predicates; genuine first-order schema instances with free parameters are Boolean-valid on raw assignments and their separated images, with no `Small` hypothesis.
10. **Powerset size boundary and implementation design (M010): complete.** M009 normalization plus small coefficient codes give a validated direct construction under local `[Small.{u} 𝔹]`; an executable documentation probe proves the exact candidate powerset membership equation in the pinned environment (also tested historically against Tau Ceti) without the maximum-principle path.
11. **Powerset constructor and Boolean validity (M011): complete.** The M010 construction is public with exact inclusion semantics, and the genuine ZF powerset sentence is Boolean-valid on raw and separated names under the same local `[Small.{u} 𝔹]` hypothesis.
12. **Boolean-valued Infinity (M012): complete.** Direct von Neumann successor and a `ULift ℕ`-indexed omega witness give exact raw semantics and raw/separated Boolean validity of ZF Infinity without a smallness hypothesis.
13. **Foundation proof design (M013): complete.** An executable probe validates a direct structural-induction proof of the minimal-member Foundation sentence. The stronger estimate `BVSet.mem y x ≤ BVSet.foundationMinimalSup x` eliminates rank minimization, witness mixing, maximum-principle use, and any new smallness boundary.
14. **Boolean-valued Foundation (M014): complete.** The M013 structural proof is public with exact sentence semantics and raw/separated validity; the focused module and acceptance suite preserve the no-`Small`, no-maximum-principle dependency boundary.
15. **Replacement/Collection design (M015): complete.** Per-source-child M004 maximizers form a collecting name on the source's own index type. Collection requires the existing local `[Small.{u} 𝔹]` maximum-principle boundary but no new rank, reindexing, or universe assumption; Replacement should be derived using functionality and M009 Separation.
16. **Boolean-valued Collection and Replacement (M016): complete.** Per-source-child M004 maximizers give a public collecting name and genuine Collection schema; functionality plus M009 Separation yields the exact Replacement range and genuine raw/separated Replacement validity under the same local `Small` boundary.
17. **Boolean-valued logical soundness design (M017): complete.** The pinned Mathlib syntax has no syntactic proof calculus, so a project-owned bounded Hilbert kernel is the induction target. An executable probe validates its uniform-`⊤` invariant, modus ponens/substitution/generalization rules, native newest-variable instantiation, quantifier axioms, equality boundary, and deterministic sentence closure without new foundational assumptions.
18. **Boolean-valued logical soundness (M018): complete.** The public bounded Hilbert calculus supplies conventional classical logical and equality axioms, exact newest-variable instantiation, uniform derivation soundness, deterministic parameter closure, and raw/separated set-theory consequences without a logic-level `Small` assumption.
19. **Boolean-valid ZF theory packaging and Transfer (M019): complete.** The exact validated fixed axioms and deterministically closed Separation, Collection, and Replacement instances form `ZF.theory`; memberwise raw/separated validity and M018 soundness give the explicit `ZF.transfer` and `ZF.separatedTransfer` theorem-consequence results under the established local `Small` boundary.
20. **Takeuti Part I formalization design (M020): complete.** Takeuti's *Two Applications of Logic to Mathematics*, Part I, is the selected R7 application. The design fixes the M021–M035 dependency order, keeps internal reals ↔ Boolean spectral families independent of Hilbert-space realization, and identifies §1.4 definite functions as the first concrete typed-ascent consumer.
21. **Boolean-valued Choice and ZFC Transfer (M021): complete.** A first-member Boolean decomposition yields a genuine object-language Choice sentence with raw/separated value `⊤` under local `[Small.{u} 𝔹]`; a separate `ZFC.theory` extends the exact M019 `ZF.theory` and supports raw/separated theorem-consequence Transfer.
22. **Internal arithmetic and Dedekind reals (M022): complete.** Canonical rational names, exact checked equality and graph-based strict order, Takeuti's closed upper rational cuts, separated `InternalReal`, a genuine Δ₀ first-order cut formula, rational inclusion, and the three M023-facing profile equations are public under only `[CompleteBooleanAlgebra 𝔹]`.
23. **Internal reals and Boolean spectral families (M023): complete.** Real-indexed Boolean spectral families and Takeuti's rational-envelope construction are public; restriction reconstructs an internal real, rational-support extensionality proves the difficult inverse on the separated carrier, and the correspondence is packaged as `InternalReal 𝔹 ≃ SpectralFamily 𝔹` without Hilbert-space, `Small`, or `Nontrivial` assumptions.
24. **Spectral arithmetic, order, localization, mixing, and multiplication (M024): complete.** The M023 equivalence now carries Takeuti's Hilbert-free §1.3 arithmetic: full Boolean order/equality localization, addition, maximum, boundary-correct negation, absolute value, positivity, localized absolute estimates, partition-of-unity mixing, and nine-sign-region multiplication, all under only `CompleteBooleanAlgebra 𝔹`.
25. **Definite sets and typed internal functions (M025): complete.** Explicit definite presentations, ordered pairs, Boolean-extensional maps, and functional graphs realize Takeuti Propositions 1.4.1–1.4.2 in both directions, with uniqueness of the recovered top-member map. The checked-natural specialization supports internal functions on `ω`; ordinary sequences `ℕ → InternalReal` internalize using a size-free external interface and a local `Small` hypothesis for the full real codomain. M025's consolidated acceptance probe checks the public API.
26. **Projection representations, Hilbert spectral resolutions, and finite spectral sums (M026a–M026c): implemented; M026d underway.** A faithful complete-lattice representation of the Boolean algebra by closed Hilbert subspaces yields orthogonal star projections, Boolean-complement compatibility, a right-continuous Hilbert spectral resolution, and exact realization of every M023 `SpectralFamily` with pairwise commuting threshold projections. M026c adds half-open spectral increments, finite real-weighted self-adjoint step sums, refinement monotonicity, exact interval splitting, finite Pythagorean norm identities, and a fixed finite-family Cauchy estimate for common intervals. M026d now has explicit symmetric support witnesses, canonical dyadic approximants and their bounded self-adjoint norm limit, exact spectral jump eigenspaces, local interval norm estimates, general tagged-partition convergence, and equality of the limits constructed using any two valid radii. The shifted integral now splits into orthogonal positive candidates, with the kernel of the above-threshold candidate equal to the supplied threshold subspace. Both candidates are the intrinsic CFC parts, and their sum is the operator absolute value. Equality of bounded integrals is equivalent to equality of the resolutions, and under one faithful representation, to equality of the original Boolean spectral families. Unbounded self-adjoint `LinearPMap` realization remains downstream work.

The ZFC Transfer spine through M021 and the Takeuti analytic implementation milestones M022–M025 are complete within their documented scopes. M026 is now underway: its representation and Hilbert spectral-resolution layers, finite spectral sums, and radius-independent bounded spectral integration are public. Bounded threshold recovery is proved. Unbounded self-adjoint realization remains to be built. M027 follows with convergence interpretations. Recovering an `InternalReal`-typed sequence from an arbitrary internal function into the canonical real codomain still requires a separate upper-cut closure argument; M025's reverse theorem currently targets the full top-valued member carrier.

The detailed dependency-ordered plan is maintained in [ROADMAP.md](ROADMAP.md). Architectural choices and resolved/open design questions are recorded in [DESIGN.md](DESIGN.md), and substantial work items receive focused specifications under [`docs/milestones/`](docs/milestones/).

## Development workflow

Library-facing work follows a lightweight roadmap-and-rubric process:

1. identify one roadmap milestone and its explicit non-goals;
2. prototype important public signatures against the pinned Mathlib version;
3. implement the focused change with acceptance examples;
4. review mathematical correctness, representation, reuse, generality, API quality, and proof quality;
5. merge only after the relevant CI and no-placeholder checks pass.

The pull request template records this review without imposing the full process on exploratory branches.

## Development standards

Every pull request is checked by GitHub Actions. CI builds the library, runs the project linter baseline and dependency-axiom audit, verifies that every public module is exported by the main import file, checks release-version/toolchain metadata coherence, rejects unfinished `sorry` or `admit` placeholders in public code, milestone acceptance probes, and executable documentation, auto-discovers all `Audit/M*Acceptance.lean` suites, and compiles every Lean probe under `docs/`.

The committed Lean toolchain and Mathlib manifest define the supported, reproducible environment. Pinned CI runs the production-API architectural acceptance and documentation probes, including the independent universe policy, structural substitution, bounded quantifiers, mixing, the maximum principle, separated semantics, descent, ground semantics, ZFC Transfer, internal reals, spectral arithmetic, and definite-function and sequence correspondences. The former moving Tau Ceti compatibility build is retired; compatibility with unpinned upstream revisions is not a merge or release requirement. Toolchain upgrades are deliberate, separately reviewed changes to the repository pins.

Focused contributions and mathematical corrections are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md).

## References and acknowledgments

The project is motivated by the work of A. G. Kusraev and S. S. Kutateladze on Boolean-valued analysis.

It relies on [Mathlib](https://github.com/leanprover-community/mathlib4), especially its implementations of first-order syntax and ground-model pre-sets. The development has also benefited from comparison with the [Flypitch](https://github.com/ianklatzco/flypitch) formalization of forcing and Boolean-valued models.

## Citation

For the project as a whole, cite the Zenodo archive using the concept DOI:

[10.5281/zenodo.22696492](https://doi.org/10.5281/zenodo.22696492)

For reproducibility, cite the DOI for the **exact release** used. The first
Zenodo-archived release, `v0.1.1`, is:

[10.5281/zenodo.22696493](https://doi.org/10.5281/zenodo.22696493)

The v0.2.0 version-specific DOI is not known until Zenodo archives its GitHub
release; do not use the v0.1.1 DOI for v0.2.0. The README badge and
[CITATION.cff](CITATION.cff) use the stable concept DOI. The proposed v0.2.0
notes are in [docs/releases/v0.2.0.md](docs/releases/v0.2.0.md), with the
[release checklist](docs/releases/RELEASE_CHECKLIST.md) and
[project changelog](CHANGELOG.md). GitHub can generate a formatted citation
from the repository page.

## License

Apache License 2.0. See [LICENSE](LICENSE).
