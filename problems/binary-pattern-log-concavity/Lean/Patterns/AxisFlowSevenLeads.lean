import Patterns.AxisFlowSevenRate

/-!
# Three bounds on a forward product

Use the saved position at separation one. At larger
separations the early range also benefits from a quantitative
increase over the five-step delays.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

def unitLead (X t : ℝ) : ℝ :=
  ((X-1)*(2*X+10)*(t+5)*(t+6))/((X+1)*(2*X+9)*(t+1)*(t+2))

def earlyLead (X t d : ℝ) : ℝ :=
  (10*(X+1)*(t+5*d+1)*(t+5*d+2))/((10*(X+1)+7*(5*d))*(t+1)*(t+2))

def lateLead (X t d : ℝ) : ℝ :=
  (5*(X-1)*(t+5*d+1)*(t+5*d+2))/((5*(X-1)+2*(5*d))*(t+1)*(t+2))

def lead (s q t d : ℕ) : ℝ :=
  if d=1 then unitLead ((s:ℝ)+q) t
  else if t+5*d ≤ s+q then earlyLead ((s:ℝ)+q) t d
  else lateLead ((s:ℝ)+q) t d

def Cost (s q t d : ℕ) (Y : ℝ) : Prop :=
  27*((s:ℝ)+q+1)^2*(Y-1)^2 ≤ 16*(d:ℝ)^2*prevRate 7 s q t*Y

end Seven

end Patterns.Weighted.AxisFlow
