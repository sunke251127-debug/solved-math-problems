import Patterns.AxisPressureCertificate

/-!
# Four exact trials from length parameter 55

The four overlapping upper bounds apply at every larger
length. They will be compared to the first odd score by
using the opposite ends of the rescaled weight intervals.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

theorem first_trial : Certificate 55 506 (1000/79) (98/100) := by
  norm_num [Certificate,radius,upperSquare,lowerVar]

theorem second_trial : Certificate 55 600 (1000/78) (964/1000) := by
  norm_num [Certificate,radius,upperSquare,lowerVar]

theorem third_trial : Certificate 55 702 (2500/193) (952/1000) := by
  norm_num [Certificate,radius,upperSquare,lowerVar]

theorem fourth_trial : Certificate 55 756 (4000/307) (944/1000) := by
  norm_num [Certificate,radius,upperSquare,lowerVar]

end Patterns.Weighted.AxisPressure
