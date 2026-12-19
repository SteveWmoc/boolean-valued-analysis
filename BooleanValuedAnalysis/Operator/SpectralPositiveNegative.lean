/-
Copyright (c) 2026 Steven Sabean. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Sabean
-/

import BooleanValuedAnalysis.Operator.SpectralEigenvector
import BooleanValuedAnalysis.Operator.SpectralRadiusIndependence
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Tactic.NoncommRing

/-!
# Threshold positive and negative candidates

The supplied resolution splits the shifted bounded integral into positive,
orthogonal pieces. The kernel of the positive candidate recovers the
threshold subspace. The continuous functional calculus identifies both
pieces intrinsically, so the integral determines the threshold subspace.
-/

noncomputable section

open scoped InnerProductSpace

universe w

namespace BooleanValued.SpectralResolution

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The bounded spectral integral shifted by a real threshold. -/
def BoundedBy.shiftedLimit
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    H →L[ℂ] H :=
  hR.dyadicLimit E - (r : ℂ) • (1 : H →L[ℂ] H)

/-- The nonnegative candidate supported above the threshold. -/
def BoundedBy.positiveCandidate
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    H →L[ℂ] H :=
  hR.shiftedLimit E r * (1 - E.projection r)

/-- The nonnegative candidate supported at or below the threshold. -/
def BoundedBy.negativeCandidate
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    H →L[ℂ] H :=
  -(hR.shiftedLimit E r) * E.projection r

private theorem projection_sq (E : SpectralResolution H) (r : ℝ) :
    E.projection r * E.projection r = E.projection r := by
  ext x
  change E.projection r (E.projection r x) = E.projection r x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (E.subspace r).toSubmodule x)

private theorem shifted_selfAdjoint
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    IsSelfAdjoint (hR.shiftedLimit E r) := by
  unfold BoundedBy.shiftedLimit
  exact (hR.dyadicLimit_isSelfAdjoint E).sub
    (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff])
      (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one (H →L[ℂ] H)))

private theorem shifted_commute_projection
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    Commute (hR.shiftedLimit E r) (E.projection r) := by
  unfold BoundedBy.shiftedLimit
  exact (hR.dyadicLimit_commute_projection E r).sub_left
    ((Commute.one_left (E.projection r)).smul_left (r : ℂ))

private theorem shifted_re_inner
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) (x : H) :
    RCLike.re ⟪hR.shiftedLimit E r x, x⟫_ℂ =
      RCLike.re ⟪hR.dyadicLimit E x, x⟫_ℂ - r * ‖x‖ ^ 2 := by
  have hs : RCLike.re ⟪(r : ℂ) • x, x⟫_ℂ = r * ‖x‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  change (RCLike.reCLM : ℂ →L[ℝ] ℝ)
    ⟪hR.dyadicLimit E x - (r : ℂ) • x, x⟫_ℂ = _
  rw [inner_sub_left, map_sub]
  change RCLike.re ⟪hR.dyadicLimit E x, x⟫_ℂ -
    RCLike.re ⟪(r : ℂ) • x, x⟫_ℂ = _
  rw [hs]

/-- A self-adjoint operator commuting with an orthogonal projection is
positive after compression if its form is nonnegative on the projected range. -/
private theorem positive_compression
    (S Q : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hQ : IsSelfAdjoint Q)
    (hQQ : Q * Q = Q) (hc : Commute S Q)
    (hform : ∀ x : H, 0 ≤ RCLike.re ⟪S (Q x), Q x⟫_ℂ) :
    (S * Q).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  constructor
  · rw [isSelfAdjoint_iff, star_mul, hQ.star_eq, hS.star_eq]
    exact hc.eq.symm
  · intro x
    have hcompress : Q * (S * Q) = S * Q := by
      calc
        Q * (S * Q) = (Q * S) * Q := (mul_assoc _ _ _).symm
        _ = (S * Q) * Q := by rw [hc.eq]
        _ = S * Q := by rw [mul_assoc, hQQ]
    have ha : ContinuousLinearMap.adjoint Q = Q :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hQ
    have hi := ContinuousLinearMap.adjoint_inner_left Q x (S (Q x))
    rw [ha] at hi
    change 0 ≤ RCLike.re ⟪(S * Q) x, x⟫_ℂ
    rw [← hcompress]
    change 0 ≤ RCLike.re ⟪Q (S (Q x)), x⟫_ℂ
    rw [hi]
    exact hform x

/-- The above-threshold candidate is a positive bounded operator. -/
theorem BoundedBy.positiveCandidate_isPositive
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    (hR.positiveCandidate E r).IsPositive := by
  have hp : IsSelfAdjoint (E.projection r) :=
    isSelfAdjoint_starProjection (E.subspace r).toSubmodule
  have hpp := projection_sq E r
  have hqq : (1 - E.projection r) * (1 - E.projection r) =
      1 - E.projection r := by
    calc
      _ = 1 - E.projection r - E.projection r +
          E.projection r * E.projection r := by noncomm_ring
      _ = _ := by rw [hpp]; abel
  unfold BoundedBy.positiveCandidate
  apply positive_compression _ _ (shifted_selfAdjoint E hR r)
    ((show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one (H →L[ℂ] H)).sub hp) hqq
    ((Commute.one_right (hR.shiftedLimit E r)).sub_right
      (shifted_commute_projection E hR r))
  intro x
  change 0 ≤ RCLike.re ⟪hR.shiftedLimit E r (x - E.projection r x),
    x - E.projection r x⟫_ℂ
  rw [shifted_re_inner]
  exact sub_nonneg.mpr (hR.le_dyadicLimit_re_inner_of_mem_orthogonal E
    (Submodule.sub_starProjection_mem_orthogonal (K := (E.subspace r).toSubmodule) x))

/-- The below-threshold candidate is a positive bounded operator. -/
theorem BoundedBy.negativeCandidate_isPositive
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    (hR.negativeCandidate E r).IsPositive := by
  unfold BoundedBy.negativeCandidate
  apply positive_compression _ _ (shifted_selfAdjoint E hR r).neg
    (isSelfAdjoint_starProjection (E.subspace r).toSubmodule)
    (projection_sq E r) (shifted_commute_projection E hR r).neg_left
  intro x
  change 0 ≤ (RCLike.reCLM : ℂ →L[ℝ] ℝ)
    ⟪-(hR.shiftedLimit E r (E.projection r x)), E.projection r x⟫_ℂ
  rw [inner_neg_left, map_neg]
  change 0 ≤ -RCLike.re ⟪hR.shiftedLimit E r (E.projection r x), E.projection r x⟫_ℂ
  rw [shifted_re_inner]
  exact neg_nonneg.mpr (sub_nonpos.mpr
    (hR.dyadicLimit_re_inner_le_of_mem_subspace E
      (Submodule.starProjection_apply_mem (E.subspace r).toSubmodule x)))

/-- The two positive candidates have zero products in both orders. -/
theorem BoundedBy.candidates_mul_eq_zero
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    hR.positiveCandidate E r * hR.negativeCandidate E r = 0 ∧
      hR.negativeCandidate E r * hR.positiveCandidate E r = 0 := by
  let S := hR.shiftedLimit E r
  let P := E.projection r
  have hc : Commute S P := shifted_commute_projection E hR r
  have hq : Commute S (1 - P) := (Commute.one_right S).sub_right hc
  have hp : P * P = P := projection_sq E r
  have hqp : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hpq : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  change (S * (1 - P)) * (-S * P) = 0 ∧ (-S * P) * (S * (1 - P)) = 0
  constructor
  · calc
      _ = -(S * ((1 - P) * S) * P) := by noncomm_ring
      _ = -(S * (S * (1 - P)) * P) := by rw [← hq.eq]
      _ = -(S * S * ((1 - P) * P)) := by noncomm_ring
      _ = 0 := by rw [hqp, mul_zero, neg_zero]
  · calc
      _ = -(S * (P * S) * (1 - P)) := by noncomm_ring
      _ = -(S * (S * P) * (1 - P)) := by rw [← hc.eq]
      _ = -(S * S * (P * (1 - P))) := by noncomm_ring
      _ = 0 := by rw [hpq, mul_zero, neg_zero]

/-- Subtracting the two nonnegative pieces gives the shifted integral. -/
theorem BoundedBy.candidates_sub
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    hR.positiveCandidate E r - hR.negativeCandidate E r = hR.shiftedLimit E r := by
  unfold BoundedBy.positiveCandidate BoundedBy.negativeCandidate
  noncomm_ring

/-- The sum of the two candidates squares to the square of the shifted limit. -/
theorem BoundedBy.candidates_add_sq
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    (hR.positiveCandidate E r + hR.negativeCandidate E r) ^ 2 =
      (hR.shiftedLimit E r) ^ 2 := by
  rw [← hR.candidates_sub E r]
  obtain ⟨hab, hba⟩ := hR.candidates_mul_eq_zero E r
  simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, hab, hba,
    add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]

/-- The kernel of the above-threshold candidate is precisely the supplied
threshold subspace. The reverse direction uses eigenvector recovery at the
boundary, so no spectral gap hypothesis is required. -/
theorem BoundedBy.positiveCandidate_apply_eq_zero_iff
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R)
    {r : ℝ} {x : H} :
    hR.positiveCandidate E r x = 0 ↔ x ∈ E.subspace r := by
  constructor
  · intro hx
    let y := x - E.projection r x
    change hR.dyadicLimit E y - (r : ℂ) • y = 0 at hx
    have he : hR.dyadicLimit E y = (r : ℂ) • y := sub_eq_zero.mp hx
    have hy := hR.eigenvector_mem_subspace E he
    have ho : y ∈ (E.subspace r).toSubmoduleᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := (E.subspace r).toSubmodule) x
    have hself : E.projection r y = y := Submodule.starProjection_eq_self_iff.mpr hy
    have hz : E.projection r y = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := (E.subspace r).toSubmodule)).mpr ho
    have hy0 : x - E.projection r x = 0 := hself.symm.trans hz
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hy0).symm
  · intro hx
    have hp : E.projection r x = x := Submodule.starProjection_eq_self_iff.mpr hx
    change hR.shiftedLimit E r (x - E.projection r x) = 0
    rw [hp, sub_self, map_zero]

/-- The positive square root of the shifted square is the sum of the pieces. -/
theorem BoundedBy.candidates_add_eq_abs
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    hR.positiveCandidate E r + hR.negativeCandidate E r =
      CFC.abs (hR.shiftedLimit E r) := by
  have h := (hR.positiveCandidate_isPositive E r).add (hR.negativeCandidate_isPositive E r)
  rw [CFC.abs, (shifted_selfAdjoint E hR r).star_eq, ← sq,
    ← hR.candidates_add_sq E r]
  exact (CFC.sqrt_sq _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr h)).symm

/-- Orthogonality and positivity characterize the intrinsic CFC parts. -/
theorem BoundedBy.shiftedLimit_parts
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    (hR.shiftedLimit E r)⁺ = hR.positiveCandidate E r ∧
      (hR.shiftedLimit E r)⁻ = hR.negativeCandidate E r :=
  CFC.posPart_negPart_unique (hR.candidates_sub E r).symm
    (hR.candidates_mul_eq_zero E r).1
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hR.positiveCandidate_isPositive E r))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hR.negativeCandidate_isPositive E r))

/-- Recover the closed threshold subspace from the bounded integral alone. -/
theorem BoundedBy.ker_posPart_shiftedLimit
    (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R) (r : ℝ) :
    ((hR.shiftedLimit E r)⁺).ker = (E.subspace r).toSubmodule := by
  rw [(hR.shiftedLimit_parts E r).1]
  ext x
  exact hR.positiveCandidate_apply_eq_zero_iff E

end BooleanValued.SpectralResolution
