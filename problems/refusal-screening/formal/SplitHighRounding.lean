import SplitHighFinite

/-! All fixed-point divisions round in the safe direction. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem Npos : 0 < (N:ℚ) := by norm_num [N]

theorem quotient (x y : ℕ) (p : 0 < y) :
    ((x/y:ℕ):ℚ) ≤ (x:ℚ)/y := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self x y

theorem c3_cast {a : ℕ} (l : 3 ≤ a) : (c3 a : ℚ)=cube a := by
  simp only [c3,cube,Nat.cast_mul,Nat.cast_sub (show 1 ≤ a by omega),
    Nat.cast_sub (show 2 ≤ a by omega),Nat.cast_one,Nat.cast_ofNat]

theorem c3_pos {a : ℕ} (l : 3 ≤ a) : 0 < c3 a := by
  unfold c3
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem head_floor {k : ℕ} (l : k < h) :
    (headN h k:ℚ) ≤ headPay h k * N := by
  have p : 0 < h*(h-k) := Nat.mul_pos (by omega) (by omega)
  refine (quotient N _ p).trans (le_of_eq ?_)
  rw [Nat.cast_mul,Nat.cast_sub l.le,headPay]
  ring

theorem wind_floor (hh : 3 ≤ h) (B : ℕ) :
    (windN h B:ℚ) ≤ wind h B * N := by
  refine (quotient (4*N) _ (c3_pos (show 3 ≤ h+B by omega))).trans (le_of_eq ?_)
  rw [c3_cast (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,wind]
  ring

theorem rate_floor (hh : 3 ≤ h) (d a : ℕ) :
    (rateN h d a:ℚ) ≤ rateAt h d a * N := by
  have p : 0 < (d+(a+1))*c3 (h+a) := Nat.mul_pos (by omega) (c3_pos (by omega))
  refine (quotient (2*(a+1)*N) _ p).trans (le_of_eq ?_)
  simp only [Nat.cast_mul,c3_cast (show 3 ≤ h+a by omega),Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one,rateAt,bonus,div_eq_mul_inv,mul_inv_rev]
  ring

theorem min_floor {i j : ℕ} {p q : ℚ} (a : (i:ℚ) ≤ p*N) (b : (j:ℚ) ≤ q*N) :
    ((min i j:ℕ):ℚ) ≤ min p q * N := by
  rw [Nat.cast_min,min_mul_of_nonneg _ _ Npos.le]
  exact min_le_min a b

theorem tie_floor (hh : 3 ≤ h) (d R : ℕ) :
    (tieN h d R:ℚ) ≤ tie h d R * N := by
  have z := rate_floor hh d 0
  rw [Nat.cast_zero] at z
  exact min_floor z (rate_floor hh d R)

theorem heavy_floor (hh : 3 ≤ h) (R : ℕ) :
    (heavyN h R:ℚ) ≤ heavy h R * N := by
  have z := rate_floor hh 1 1
  have y := rate_floor hh 1 R
  rw [Nat.cast_one] at z y
  exact min_floor z y

theorem one_floor (hh : 3 ≤ h) (ld : L ≤ D) (dh : D < h) (db : D ≤ B) :
    (oneN B h D L Z:ℚ) ≤ oneCost B h D L Z * N := by
  have a := head_floor (show L < h by omega)
  have b := head_floor (show 1 < h by omega)
  have u := heavy_floor hh (B-D)
  rw [Nat.cast_sub db] at u
  have z := mul_le_mul_of_nonneg_left (wind_floor hh B) (show (0:ℚ) ≤ Z by positivity)
  have y := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (show (L:ℚ) ≤ D by exact_mod_cast ld))
  rw [Nat.cast_one] at b
  unfold oneN oneCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ld]
  linarith only [a,b,y,z]

theorem two_floor (hh : 3 ≤ h) (dd : d ≤ D) (db : D ≤ B) :
    (twoN B h d D X Y Z:ℚ) ≤ twoCost B h d D X Y Z * N := by
  have b := head_floor (show 1 < h by omega)
  have u := tie_floor hh D (B-d)
  have v := tie_floor hh d (B-D)
  rw [Nat.cast_sub (dd.trans db)] at u
  rw [Nat.cast_sub db] at v
  have z := mul_le_mul_of_nonneg_left (wind_floor hh B) (show (0:ℚ) ≤ Z by positivity)
  have x := mul_le_mul_of_nonneg_left u (show (0:ℚ) ≤ X by positivity)
  have y := mul_le_mul_of_nonneg_left v (show (0:ℚ) ≤ Y by positivity)
  rw [Nat.cast_one] at b
  unfold twoN twoCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,x,y,z]

theorem lift_floor {x : ℕ} {p : ℚ} (pd : 0 < d) (pD : 0 < D)
    (u : (x:ℚ) ≤ p*N)
    (k : (w*d*D+D+d)*N < ((t+1)*(c*t+2)/2)*x*d*D) :
    (w:ℚ)+1/d+1/D < (peak t c:ℚ)*p := by
  have hp := peak_eq t c
  rw [← hp,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at k
  have a : ((w:ℚ)*d*D+D+d)*N < peak t c*(x:ℚ)*d*D := by exact_mod_cast k
  have b := mul_le_mul_of_nonneg_left u (show (0:ℚ) ≤ peak t c*d*D by positivity)
  have v := Npos
  field_simp
  apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ N by positivity)
  linarith only [a,b]

end Screening.Split.High
