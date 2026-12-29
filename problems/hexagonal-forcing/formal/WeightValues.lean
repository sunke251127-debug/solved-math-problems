import FirstApprox
import RayForm

/-! Exact rational enclosures for the coefficients used by the
first-differing-position argument. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem q2 : 0≤q^2 ∧ q^2≤1/5000 := by
  constructor
  · exact sq_nonneg _
  nlinarith [q_pos,q_high]

theorem qfine : q≤13/1000 := by linarith [q_high]

theorem weightA : Weight (A) 3921 52 := by
  constructor <;> norm_num [abs_le,A] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightR : Weight (R) 1878 26 := by
  constructor <;> norm_num [abs_le,R] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightK : Weight (K) 3509 46 := by
  constructor <;> norm_num [abs_le,K] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightY : Weight (A+R*q) 3945 52 := by
  constructor <;> norm_num [abs_le,A,R] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightU : Weight (K-R-9*q) 1620 22 := by
  constructor <;> norm_num [abs_le,K,R] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightV : Weight (R+9*q) 1890 26 := by
  constructor <;> norm_num [abs_le,R] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weight42 : Weight (head 4 2) 3709 49 := by
  constructor <;> norm_num [abs_le,head] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weight2 : Weight (gap 2) 1777 24 := by
  constructor <;> norm_num [abs_le,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightY42 : Weight (head 4 2+gap 2*q) 3732 49 := by
  constructor <;> norm_num [abs_le,head,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightZ42 : Weight (tail 4 2-gap 2) 1532 21 := by
  constructor <;> norm_num [abs_le,tail,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weight43 : Weight (head 4 3) 3809 50 := by
  constructor <;> norm_num [abs_le,head] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weight3 : Weight (gap 3) 2666 36 := by
  constructor <;> norm_num [abs_le,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightY43 : Weight (head 4 3+gap 3*q) 3843 51 := by
  constructor <;> norm_num [abs_le,head,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightZ43 : Weight (tail 4 3-gap 3) 544 8 := by
  constructor <;> norm_num [abs_le,tail,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weight63 : Weight (head 6 3) 5564 73 := by
  constructor <;> norm_num [abs_le,head] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightY63 : Weight (head 6 3+gap 3*q) 5598 73 := by
  constructor <;> norm_num [abs_le,head,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

theorem weightZ63 : Weight (tail 6 3-gap 3) 2298 31 := by
  constructor <;> norm_num [abs_le,tail,gap] <;>
    first | constructor <;> linarith only [q_low,q_high,q2.1,q2.2]
          | linarith only [q_low,q_high,q2.1,q2.2]

end
end Hex.Honey.Low
