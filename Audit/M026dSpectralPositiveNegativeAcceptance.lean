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

example (r : ℝ) :
    hR.positiveCandidate E r + hR.negativeCandidate E r =
      CFC.abs (hR.shiftedLimit E r) :=
  hR.candidates_add_eq_abs E r

example (r : ℝ) :
    (hR.shiftedLimit E r)⁺ = hR.positiveCandidate E r ∧
      (hR.shiftedLimit E r)⁻ = hR.negativeCandidate E r :=
  hR.shiftedLimit_parts E r

example (r : ℝ) :
    ((hR.dyadicLimit E - (r : ℂ) • (1 : H →L[ℂ] H))⁺).ker =
      (E.subspace r).toSubmodule :=
  hR.ker_posPart_shiftedLimit E r

example (F : SpectralResolution H) {S : ℝ} (hS : F.BoundedBy S) :
    hR.dyadicLimit E = hS.dyadicLimit F ↔ E = F :=
  BoundedBy.dyadicLimit_eq_iff E F hR hS

example (F : SpectralResolution H) {S : ℝ} (hS : F.BoundedBy S)
    (h : hR.dyadicLimit E = hS.dyadicLimit F) (r : ℝ) :
    E.projection r = F.projection r :=
  congrArg (fun G : SpectralResolution H => G.projection r)
    ((BoundedBy.dyadicLimit_eq_iff E F hR hS).mp h)

universe v

example {𝔹 : Type v} [CompleteBooleanAlgebra 𝔹] (A B : SpectralFamily 𝔹)
    (ρ : ProjectionRepresentation 𝔹 H) {s t : ℝ}
    (ha : (A.realize ρ).BoundedBy s) (hb : (B.realize ρ).BoundedBy t) :
    ha.dyadicLimit (A.realize ρ) = hb.dyadicLimit (B.realize ρ) ↔ A = B :=
  SpectralFamily.realize_dyadicLimit_eq_iff A B ρ ha hb

end BooleanValued.SpectralResolution
