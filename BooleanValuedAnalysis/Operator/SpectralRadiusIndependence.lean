/-
Copyright (c) 2026 Steven Sabean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Sabean
-/

import BooleanValuedAnalysis.Operator.SpectralPartitionConvergence
import BooleanValuedAnalysis.Operator.DyadicSpectralIdentity
import BooleanValuedAnalysis.Operator.DyadicSpectralLeftLimit

/-!
# Radius independence of bounded spectral integration

The canonical dyadic grid for any valid radius is an eligible tagged
partition for the general convergence theorem relative to any other
valid radius. Its cell projections exhaust the identity and its mesh
tends to zero. Consequently the bounded operator is independent of the
support radius, without comparing the grids or choosing a preferred bound.
Full spectral recovery remains subsequent work.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

universe w

namespace BooleanValued.SpectralResolution

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The limit for one valid radius is within the mesh of the dyadic
approximant for any other valid radius. -/
theorem BoundedBy.dyadicLimit_sub_otherApproximant_norm_le
    (E : SpectralResolution H) {R S : ℝ}
    (hR : E.BoundedBy R) (hS : E.BoundedBy S) (n : ℕ) :
    ‖hR.dyadicLimit E - E.dyadicApproximant S n‖ ≤
      (2 * S) / ((2 : ℝ) ^ n) := by
  simpa only [dyadicApproximant] using
    hR.sub_finiteStepSum_norm_le_of_tags E
      (Finset.range (dyadicCellCount n))
      (dyadicPoint S n) (fun k => dyadicPoint S n (k + 1))
      (fun k => dyadicPoint S n (k + 1))
      (fun k _ => ⟨dyadicPoint_mono hS.nonneg n (Nat.le_succ k), le_rfl⟩)
      (hS.dyadicCells_separated E n) (hS.sum_dyadicIntervalProjection E n)
      (div_nonneg (mul_nonneg (by norm_num) hS.nonneg) (by positivity))
      (fun k _ => (dyadicPoint_succ_sub S n k).le)

/-- The dyadic approximants for any valid radius converge to the limit
constructed using any other valid radius. -/
theorem BoundedBy.tendsto_dyadicApproximant_of_bound
    (E : SpectralResolution H) {R S : ℝ}
    (hR : E.BoundedBy R) (hS : E.BoundedBy S) :
    Tendsto (E.dyadicApproximant S) atTop (𝓝 (hR.dyadicLimit E)) := by
  apply (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => hR.dyadicLimit E) atTop (𝓝 (hR.dyadicLimit E))).congr_dist
  apply squeeze_zero (fun n => dist_nonneg) _ (tendsto_dyadicMesh_zero S)
  intro n
  rw [dist_eq_norm]
  exact hR.dyadicLimit_sub_otherApproximant_norm_le E hS n

/-- The bounded spectral integral is independent of the explicit support
radius. No comparison between the radii is required. -/
theorem BoundedBy.dyadicLimit_eq_of_bound
    (E : SpectralResolution H) {R S : ℝ}
    (hR : E.BoundedBy R) (hS : E.BoundedBy S) :
    hR.dyadicLimit E = hS.dyadicLimit E :=
  tendsto_nhds_unique (hR.tendsto_dyadicApproximant_of_bound E hS)
    (hS.tendsto_dyadicApproximant E)

end BooleanValued.SpectralResolution
