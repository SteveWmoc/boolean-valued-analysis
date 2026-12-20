/-
Copyright (c) 2026 Steven Sabean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Sabean
-/

import BooleanValuedAnalysis.Basic
import BooleanValuedAnalysis.Semantics
import BooleanValuedAnalysis.FirstOrder.Structure
import BooleanValuedAnalysis.FirstOrder.Relabel
import BooleanValuedAnalysis.FirstOrder.Lift
import BooleanValuedAnalysis.FirstOrder.Substitution
import BooleanValuedAnalysis.FirstOrder.Lawful
import BooleanValuedAnalysis.FirstOrder.Soundness
import BooleanValuedAnalysis.FirstOrder.Extensional
import BooleanValuedAnalysis.FirstOrder.Structural
import BooleanValuedAnalysis.Formula
import BooleanValuedAnalysis.SetTheory.Relabel
import BooleanValuedAnalysis.SetTheory.Lift
import BooleanValuedAnalysis.SetTheory.Substitution
import BooleanValuedAnalysis.SetTheory.Lawful
import BooleanValuedAnalysis.SetTheory.Structural
import BooleanValuedAnalysis.SetTheory.BoundedQuantifier
import BooleanValuedAnalysis.SetTheory.BoundedQuantifierSemantics
import BooleanValuedAnalysis.SetTheory.Ground
import BooleanValuedAnalysis.Equality
import BooleanValuedAnalysis.Extensional
import BooleanValuedAnalysis.Bounded
import BooleanValuedAnalysis.Canonical
import BooleanValuedAnalysis.Mixing
import BooleanValuedAnalysis.Maximum
import BooleanValuedAnalysis.Separated
import BooleanValuedAnalysis.Descent
import BooleanValuedAnalysis.SetTheory.SeparatedSemantics
import BooleanValuedAnalysis.SetTheory.LogicalSoundness
import BooleanValuedAnalysis.SetTheory.Delta0
import BooleanValuedAnalysis.SetTheory.InternalArithmetic
import BooleanValuedAnalysis.SetTheory.ZF.Constructors
import BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms
import BooleanValuedAnalysis.SetTheory.ZF.Separation
import BooleanValuedAnalysis.SetTheory.ZF.SeparationSchema
import BooleanValuedAnalysis.SetTheory.ZF.Powerset
import BooleanValuedAnalysis.SetTheory.ZF.PowersetAxiom
import BooleanValuedAnalysis.SetTheory.ZF.Infinity
import BooleanValuedAnalysis.SetTheory.InternalReal
import BooleanValuedAnalysis.SetTheory.InternalRealSyntax
import BooleanValuedAnalysis.SetTheory.SpectralFamily
import BooleanValuedAnalysis.SetTheory.SpectralFamilyCorrespondence
import BooleanValuedAnalysis.SetTheory.SpectralOrderLocalization
import BooleanValuedAnalysis.SetTheory.SpectralLocalization
import BooleanValuedAnalysis.SetTheory.SpectralAddition
import BooleanValuedAnalysis.SetTheory.SpectralMaximum
import BooleanValuedAnalysis.SetTheory.SpectralNegation
import BooleanValuedAnalysis.SetTheory.SpectralAbsolutePositivity
import BooleanValuedAnalysis.SetTheory.SpectralAbsoluteEstimate
import BooleanValuedAnalysis.SetTheory.SpectralMixing
import BooleanValuedAnalysis.SetTheory.SpectralPositiveMultiplication
import BooleanValuedAnalysis.SetTheory.SpectralMultiplication
import BooleanValuedAnalysis.SetTheory.Definite
import BooleanValuedAnalysis.SetTheory.OrderedPair
import BooleanValuedAnalysis.SetTheory.DefiniteFunction
import BooleanValuedAnalysis.SetTheory.InternalFunction
import BooleanValuedAnalysis.SetTheory.TopMemberFunction
import BooleanValuedAnalysis.SetTheory.TopMemberFunctionRecovery
import BooleanValuedAnalysis.SetTheory.NaturalSequence
import BooleanValuedAnalysis.SetTheory.InternalRealSequence
import BooleanValuedAnalysis.Operator.SpectralResolution
import BooleanValuedAnalysis.Operator.SpectralIncrement
import BooleanValuedAnalysis.Operator.SpectralStepSum
import BooleanValuedAnalysis.Operator.SpectralRefinement
import BooleanValuedAnalysis.Operator.SpectralPartition
import BooleanValuedAnalysis.Operator.SpectralEnergy
import BooleanValuedAnalysis.Operator.LocalSpectralBounds
import BooleanValuedAnalysis.Operator.SpectralJump
import BooleanValuedAnalysis.Operator.SpectralJumpProjection
import BooleanValuedAnalysis.Operator.SpectralEigenvector
import BooleanValuedAnalysis.Operator.SpectralIntervalNorm
import BooleanValuedAnalysis.Operator.SpectralIntervalCompression
import BooleanValuedAnalysis.Operator.SpectralPartitionError
import BooleanValuedAnalysis.Operator.SpectralPartitionConvergence
import BooleanValuedAnalysis.Operator.SpectralRadiusIndependence
import BooleanValuedAnalysis.Operator.SpectralPositiveNegative
import BooleanValuedAnalysis.Operator.SpectralResolutionUniqueness
import BooleanValuedAnalysis.Operator.SpectralQuadraticForm
import BooleanValuedAnalysis.Operator.SpectralCommutation
import BooleanValuedAnalysis.Operator.SpectralPerturbation
import BooleanValuedAnalysis.Operator.BoundedSpectralResolution
import BooleanValuedAnalysis.Operator.DyadicSpectralApproximation
import BooleanValuedAnalysis.Operator.DyadicSpectralRefinement
import BooleanValuedAnalysis.Operator.DyadicSpectralDifference
import BooleanValuedAnalysis.Operator.DyadicSpectralCauchy
import BooleanValuedAnalysis.Operator.DyadicSpectralLimit
import BooleanValuedAnalysis.Operator.DyadicSpectralNorm
import BooleanValuedAnalysis.Operator.DyadicSpectralOrder
import BooleanValuedAnalysis.Operator.DyadicSpectralLeftLimit
import BooleanValuedAnalysis.Operator.DyadicSpectralUniqueness
import BooleanValuedAnalysis.Operator.DyadicSpectralIdentity
import BooleanValuedAnalysis.SetTheory.ZF.Foundation
import BooleanValuedAnalysis.SetTheory.ZF.Collection
import BooleanValuedAnalysis.SetTheory.ZF.CollectionSchema
import BooleanValuedAnalysis.SetTheory.ZF.Replacement
import BooleanValuedAnalysis.SetTheory.ZF.ReplacementSchema
import BooleanValuedAnalysis.SetTheory.ZF.Choice
import BooleanValuedAnalysis.SetTheory.ZF.ChoiceAxiom
import BooleanValuedAnalysis.SetTheory.ZF.Transfer
import BooleanValuedAnalysis.SetTheory.ZFC.Transfer

/-!
# Boolean-Valued Analysis

This is the main import file for the public Boolean-valued analysis development.
It exports raw Boolean-valued pre-sets, their equality and membership semantics,
generic Boolean-valued first-order structures, relabeling, lifting, substitution,
lawfulness, formula extensionality and structural corollaries, set-theoretic
formula semantics including syntactic set-bounded quantifiers and their
weighted-child semantics, ordinary ground-model formula semantics on Mathlib
pre-sets, Δ₀ standard-name absoluteness, extensional predicates, weighted-child
bounded quantifiers, canonical ground-model names, Boolean-valued mixtures with
partition-based mixing lemmas, small witness partitions, the maximum principle
for extensional Boolean-valued predicates, realization of existential formula
truth by Boolean-valued witnesses, the separated Boolean-valued universe with
full Boolean equality and membership descended to top-equality classes,
elementary descent by top-valued membership, intrinsic set-theory semantics on
that separated universe together with exact comparison to raw formula truth
under the quotient map, direct raw constructors plus Boolean validity for
extensionality, empty set, pairing, and union in the first ZF fragment, direct
Boolean-valued Separation for extensional predicates and formula bodies,
genuine first-order Separation-schema instances in the existing syntax, a
Boolean-valued powerset constructor with exact inclusion semantics plus raw and
separated validity of the ZF powerset axiom under its local smallness hypothesis,
direct Boolean-valued von Neumann successor and omega constructions proving raw
and separated validity of ZF Infinity, the structural raw-name proof of ZF
Foundation with raw and separated validity and no additional smallness
hypothesis, Boolean-valued Collection built from per-source-child
maximum-principle witnesses, exact functional Replacement derived by Separation,
and the semantic first-member construction plus genuine first-order sentence for
Boolean-valued Choice, together with a bounded Hilbert calculus, generic
Boolean-valued logical soundness, and raw and separated set-theory consequence
theorems, culminating in exact Boolean-valid ZF and ZFC sentence theories with
raw/separated Transfer Principles. M022 adds the Takeuti arithmetic layer with
canonical rational names, exact checked rational equality and order truth,
closed upper Dedekind cuts, separated internal reals, a genuine first-order
upper-cut predicate, and their rational profile equations. M023 extends those
profiles to real-indexed Boolean spectral families, reconstructs internal reals
from arbitrary spectral families, proves both round trips on the separated
carrier, and packages the correspondence as an equivalence. M024a begins the
remaining Takeuti §1.3 layer with full Boolean order truth, spectral order, and
localization to arbitrary Boolean regions. M024b begins the arithmetic side with
Takeuti's exact spectral addition formula and checked-real calibration, followed
by the pointwise-meet spectral maximum from Proposition 1.3.7, the
boundary-sensitive left-limit spectral negation underlying Proposition 1.3.8,
named subtraction, absolute value, strict Boolean order, Takeuti's spectral
positivity characterization from Proposition 1.3.10, and the localized
absolute-difference estimate underlying Proposition 1.3.9. M024c begins with
partition-of-unity spectral and internal-real mixing, the Hilbert-free content
of Proposition 1.3.11, followed by Takeuti's strictly-positive spectral
multiplication kernel and the full nine-sign-region multiplication assembly
from Proposition 1.3.12. M025 adds definite presentations, general
Kuratowski-pair function graphs, and the forward/reverse Takeuti §1.4
correspondence between internal functions and extensional maps into
top-valued codomain members. Its checked-natural specialization includes the
ordinary internal-real sequence forward realization, with a local `Small`
assumption only for the canonical full internal-real codomain.
M026b adds the first public Hilbert-space layer: faithful complete Boolean
projection representations, closed-subspace spectral resolutions, and exact
realization of M023 spectral families with pairwise commuting orthogonal
threshold projections. No unbounded self-adjoint operator is constructed yet.
M026c begins the finite spectral-sum layer with half-open spectral interval
increments, their orthogonal projections, endpoint decomposition, and
orthogonality/zero-composition for ordered disjoint intervals.
The next M026c slice adds real-weighted interval projections and finite
self-adjoint spectral step sums, with pairwise commutation of distinct
summands under interval separation.
A further M026c control slice adds interval-refinement monotonicity and the
first orthogonal Pythagorean norm identity for separated weighted increments.
The final M026c control slice adds exact interval splitting and the finite
pairwise-orthogonal norm identity for spectral step sums.
M026d begins by making bounded spectral support explicit through a chosen
nonnegative radius, with no hidden choice of a preferred bound.
The next M026d slice adds the canonical right-endpoint dyadic grid and its
finite self-adjoint spectral step approximants.
A further M026d slice proves exact level-to-level dyadic refinement for
interval projections and common-weight spectral terms.
Subsequent M026d slices construct the bounded self-adjoint norm limit,
recover spectral jump eigenspaces, establish general tagged-partition
convergence, and prove independence of the chosen valid support radius.
The shifted integral splits into its intrinsic CFC parts. The kernel of
the positive part recovers the supplied threshold subspace.
-/
