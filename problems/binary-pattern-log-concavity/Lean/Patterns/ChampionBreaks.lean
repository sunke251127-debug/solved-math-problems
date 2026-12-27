import Patterns.ChampionCompare

/-!
# Two rational switching weights at P=5

Both formulas at an endpoint are kept. The three lines are
in orientation III with scores five, six and seven.
-/

noncomputable section
namespace Patterns.Weighted.Champion

variable {z : ℝ}

def row (P k : ℕ) (z : ℝ) := value P k false false z

def r : ℝ := 239239/431
def s : ℝ := 355628/53

theorem ordered : 505 < r ∧ r < s := by norm_num [r,s]

theorem five (z : ℝ) : row 5 5 z = (23166-126*z)/4356 := by
  norm_num [row,value,a,b,d,four,lost,Permanent.num,Permanent.den,Permanent.left,
    Permanent.size,Recovery.rising,Nat.factorial] <;> ring

theorem six (z : ℝ) : row 5 6 z = (50960-252*z)/8281 := by
  norm_num [row,value,a,b,d,four,lost,Permanent.num,Permanent.den,Permanent.left,
    Permanent.size,Recovery.rising,Nat.factorial] <;> ring

theorem seven (z : ℝ) : row 5 7 z = (100640-440*z)/14400 := by
  norm_num [row,value,a,b,d,four,lost,Permanent.num,Permanent.den,Permanent.left,
    Permanent.size,Recovery.rising,Nat.factorial] <;> ring

theorem five_six : row 5 5 z ≤ row 5 6 z ↔ z ≤ r := by
  rw [five,six,r]
  constructor <;> intro h <;> linarith only [h]

theorem six_five : row 5 6 z ≤ row 5 5 z ↔ r ≤ z := by
  rw [five,six,r]
  constructor <;> intro h <;> linarith only [h]

theorem six_seven : row 5 6 z ≤ row 5 7 z ↔ z ≤ s := by
  rw [six,seven,s]
  constructor <;> intro h <;> linarith only [h]

theorem seven_six : row 5 7 z ≤ row 5 6 z ↔ s ≤ z := by
  rw [six,seven,s]
  constructor <;> intro h <;> linarith only [h]

end Patterns.Weighted.Champion
