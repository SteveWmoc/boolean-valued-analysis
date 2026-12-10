import BooleanValuedAnalysis

noncomputable section

universe w

namespace BooleanValued.SpectralResolution

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (E : SpectralResolution H) {R : ℝ} (hR : E.BoundedBy R)

example (r : ℝ) : (hR.positiveCandidate E r).IsPositive :=
  hR.positiveCandidate_isPositive E r

example (r : ℝ) : (hR.negativeCandidate E r).IsPositive :=
  hR.negativeCandidate_isPositive E r

example (r : ℝ) :
    hR.positiveCandidate E r * hR.negativeCandidate E r = 0 ∧
      hR.negativeCandidate E r * hR.positiveCandidate E r = 0 :=
  hR.candidates_mul_eq_zero E r

example (r : ℝ) :
    hR.positiveCandidate E r - hR.negativeCandidate E r =
      hR.dyadicLimit E - (r : ℂ) • (1 : H →L[ℂ] H) :=
  hR.candidates_sub E r

example (r : ℝ) :
    (hR.positiveCandidate E r + hR.negativeCandidate E r) ^ 2 =
      (hR.dyadicLimit E - (r : ℂ) • (1 : H →L[ℂ] H)) ^ 2 :=
  hR.candidates_add_sq E r

example (r : ℝ) (x : H) :
    hR.positiveCandidate E r x = 0 ↔ x ∈ E.subspace r :=
  hR.positiveCandidate_apply_eq_zero_iff E

example (r : ℝ) :
    (hR.positiveCandidate E r).ker = (E.subspace r).toSubmodule := by
  ext x
  exact hR.positiveCandidate_apply_eq_zero_iff E

end BooleanValued.SpectralResolution
