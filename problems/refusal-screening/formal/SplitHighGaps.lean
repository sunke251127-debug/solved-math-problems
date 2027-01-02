import SplitHighTies

/-! The missing-neighbour inequality on edges with no leaf. -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


def extraPay (A h B d D X Y Z : ℚ) :=
  X*(fund A h*tie h D (B-d)-1/D) + Y*(fund A h*tie h d (B-D)-1/d) +
    Z*(fund A h*wind h B-(1/d+1/D))

theorem regular_identity (hh : 2 < h) (pd : 0 < d) (pD : 0 < D)
    (left : X+Z+D+1=h) (right : Y+Z+d+1=h) (A B w : ℚ) :
    (h-1)*(A*twoCost B h d D X Y Z-(w+1/d+1/D)) =
      2*A/h-(w*(h-1)+2)+extraPay A h B d D X Y Z := by
  have a : (X+Z)/D = (h-1)/D-1 := by field_simp;linarith
  have b : (Y+Z)/d = (h-1)/d-1 := by field_simp;linarith
  have c : (h-1)*A*headPay h 1 = A/h := by
    have p : 0 < h-1 := by linarith
    unfold headPay
    field_simp
  unfold extraPay fund twoCost
  simp only [div_eq_mul_inv] at a b c ⊢
  linarith only [a,b,c]

theorem from_pays (px : 1/D < fund A h * tie h D (B-d))
    (py : 1/d < fund A h * tie h d (B-D))
    (pz : 1/d+1/D < fund A h * wind h B)
    (xx : 0 ≤ X) (yy : 0 ≤ Y) (zz : 0 ≤ Z) (nz : 0 < X+Y+Z) :
    0 < extraPay A h B d D X Y Z := by
  have p := sub_pos.mpr px
  have q := sub_pos.mpr py
  have r := sub_pos.mpr pz
  unfold extraPay
  by_cases a : 0 < X
  · positivity
  by_cases b : 0 < Y
  · positivity
  have : 0 < Z := by linarith
  positivity

theorem from_small (g : Scale A h B 1) (bb : 16 ≤ B)
    (dh : D ≤ B) (bd : 2*B ≤ 3*D+2)
    (xx : 0 ≤ X) (_yy : 0 ≤ Y) (zz : 0 ≤ Z) (sub : Z+D ≤ B)
    (gain : D-2 ≤ Y) :
    0 < extraPay A h B 2 D X Y Z := by
  have big : 10 ≤ D := by linarith
  have p : 0 < D := by linarith
  have k := high_eight g bb (show 8 ≤ D by linarith)
    (show 0 ≤ B-2 by linarith) (by linarith)
  have y := high_two g bb (sub_nonneg.mpr dh) (by linarith)
  have paid := mul_nonneg xx (sub_pos.mpr k).le
  have w := mul_lt_mul_of_pos_left y (show 0 < Y by linarith)
  have v := mul_le_mul_of_nonneg_left g.wind.le zz
  have r : 1/D ≤ (1:ℚ)/10 := by rw [div_le_iff₀ p];linarith
  have t := mul_le_mul_of_nonneg_left r zz
  unfold extraPay
  linarith only [big,bd,gain,sub,paid,w,v,t]

theorem large_pays (g : Scale A h B 1) (bb : 16 ≤ B)
    (dd : 2 ≤ d) (sort : d ≤ D) (dh : D ≤ B)
    (xx : 0 ≤ X) (yy : 0 ≤ Y) (zz : 0 ≤ Z) (nz : 0 < X+Y+Z)
    (sub : Z+D ≤ B) (gain : D-d ≤ Y)
    (split : (d=2 ∧ 2*B ≤ 3*D+2) ∨ (d=3 ∧ 2*B ≤ 3*D+5) ∨ 4 ≤ d) :
    0 < extraPay A h B d D X Y Z := by
  rcases split with ⟨rfl,a⟩|⟨rfl,a⟩|a
  · exact from_small g bb dh a xx yy zz sub gain
  · have dp : 8 ≤ D := by linarith
    have r : 1/D ≤ (1:ℚ)/8 := by rw [div_le_iff₀ (by linarith : 0 < D)];linarith
    exact from_pays (high_eight g bb dp (by linarith) (by linarith))
      (high_three g bb (by linarith) (by linarith))
      (by linarith only [r,g.wind]) xx yy zz nz
  · have r : 1/d ≤ (1:ℚ)/4 := by rw [div_le_iff₀ (by linarith : 0 < d)];linarith
    have s : 1/D ≤ (1:ℚ)/4 := by rw [div_le_iff₀ (by linarith : 0 < D)];linarith
    exact from_pays (high_four g bb (by linarith) (by linarith) (by linarith))
      (high_four g bb a (by linarith) (by linarith))
      (by linarith only [r,s,g.wind]) xx yy zz nz

end Screening.Split.High
