import BooleanValuedAnalysis

noncomputable section

open Filter Topology

universe w

namespace BooleanValued.SpectralResolution

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (E : SpectralResolution H) {R S : ℝ}
variable (hR : E.BoundedBy R) (hS : E.BoundedBy S)

example (n : ℕ) :
    ‖hR.dyadicLimit E - E.dyadicApproximant S n‖ ≤
      (2 * S) / ((2 : ℝ) ^ n) :=
  hR.dyadicLimit_sub_otherApproximant_norm_le E hS n

example :
    Tendsto (E.dyadicApproximant S) atTop (𝓝 (hR.dyadicLimit E)) :=
  hR.tendsto_dyadicApproximant_of_bound E hS

example : hR.dyadicLimit E = hS.dyadicLimit E :=
  hR.dyadicLimit_eq_of_bound E hS

example (hRS : R ≤ S) :
    hR.dyadicLimit E = (hR.mono E hRS).dyadicLimit E :=
  hR.dyadicLimit_eq_of_bound E (hR.mono E hRS)

end BooleanValued.SpectralResolution
