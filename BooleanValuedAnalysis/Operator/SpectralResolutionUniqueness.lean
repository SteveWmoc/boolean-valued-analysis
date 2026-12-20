/-
Copyright (c) 2026 Steven Sabean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Sabean
-/

import BooleanValuedAnalysis.Operator.SpectralPositiveNegative

/-!
# Uniqueness of bounded spectral resolutions

The intrinsic positive-part kernel recovers each closed subspace.
Support bounds for the two resolutions may be chosen independently.
-/

noncomputable section

universe v w

namespace BooleanValued

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace SpectralResolution

/-- The closed threshold subspaces determine the resolution. -/
theorem eq_of_subspace_eq {E F : SpectralResolution H}
    (h : ∀ r, E.subspace r = F.subspace r) : E = F := by
  have he : E.subspace = F.subspace := funext h
  cases E
  cases F
  dsimp only at he
  cases he
  rfl

/-- The bounded integral determines the resolution, independently of
the support witnesses used to construct the two integrals. -/
theorem BoundedBy.dyadicLimit_eq_iff
    (E F : SpectralResolution H) {R S : ℝ}
    (hR : E.BoundedBy R) (hS : F.BoundedBy S) :
    hR.dyadicLimit E = hS.dyadicLimit F ↔ E = F := by
  constructor
  · intro h
    apply eq_of_subspace_eq
    intro r
    have hk : (E.subspace r).toSubmodule = (F.subspace r).toSubmodule := by
      rw [← hR.ker_posPart_shiftedLimit E r, ← hS.ker_posPart_shiftedLimit F r]
      unfold BoundedBy.shiftedLimit
      rw [h]
    ext x
    change x ∈ (E.subspace r).toSubmodule ↔ x ∈ (F.subspace r).toSubmodule
    rw [hk]
  · intro h
    subst F
    exact hR.dyadicLimit_eq_of_bound E hS

end SpectralResolution

namespace SpectralFamily

variable {𝔹 : Type v} [CompleteBooleanAlgebra 𝔹]

/-- Faithfulness lifts uniqueness from Hilbert resolutions to the original
Boolean families, provided both use the same representation. -/
theorem realize_dyadicLimit_eq_iff (A B : SpectralFamily 𝔹)
    (ρ : ProjectionRepresentation 𝔹 H) {R S : ℝ}
    (hR : (A.realize ρ).BoundedBy R) (hS : (B.realize ρ).BoundedBy S) :
    hR.dyadicLimit (A.realize ρ) = hS.dyadicLimit (B.realize ρ) ↔ A = B := by
  rw [SpectralResolution.BoundedBy.dyadicLimit_eq_iff _ _ hR hS]
  constructor
  · intro h
    have hp : A.proj = B.proj := by
      funext r
      apply ρ.faithful
      exact congrArg (fun E : SpectralResolution H => E.subspace r) h
    cases A
    cases B
    dsimp only at hp
    cases hp
    rfl
  · intro h
    exact congrArg (fun E : SpectralFamily 𝔹 => E.realize ρ) h

end SpectralFamily

end BooleanValued
