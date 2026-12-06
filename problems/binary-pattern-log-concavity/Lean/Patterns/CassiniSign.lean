import Patterns.CassiniPoly

namespace Patterns.Cassini

/-- Twice the coefficient after pairing two orders of the tile counts. -/
def kernel (r i j : ℕ) : ℚ :=
  2*(T r i : ℚ)*T r j - (T (r-1) i : ℚ)*T (r+1) j -
    (T (r-1) j : ℚ)*T (r+1) i

theorem kernel_comm (r i j : ℕ) : kernel r i j = kernel r j i := by
  unfold kernel
  ring

def denominator (r m : ℕ) : ℚ := ((r:ℚ)+1-m)*(2*(m:ℚ)-r+1)

theorem denominator_pos {r m : ℕ} (hm : m ≤ r) (hr : r ≤ 2*m) :
    0 < denominator r m := by
  have a : (m:ℚ) ≤ r := by exact_mod_cast hm
  have b : (r:ℚ) ≤ 2*m := by exact_mod_cast hr
  exact mul_pos (by linarith) (by linarith)

private def offset (a b : ℚ) : ℚ :=
  2*a^2*b + 2*a^2 + 2*a*b^2 + 6*a*b + 4*a + 2*b^2 + 4*b + 2
private def slope (a b : ℚ) : ℚ :=
  16*a^2 + 16*a*b + 32*a + 4*b^2 + 14*b + 14

/-- Within the support, clearing the positive denominator gives a linear function of
the squared distance from the centre of the antidiagonal. -/
theorem kernel_identity {r i j : ℕ} (hp : 0 < r)
    (hi : i ≤ r) (hi' : r ≤ 2*i) (hj : j ≤ r) (hj' : r ≤ 2*j) :
    let a := (r:ℚ)-((i:ℚ)+j)/2
    let b := (i:ℚ)+j-r
    let x := ((j:ℚ)-i)/2
    kernel r i j * denominator r i * denominator r j =
      (T r i:ℚ)*T r j*(offset a b - slope a b * x^2) := by
  dsimp only
  calc
    _ = 2*(T r i:ℚ)*T r j*denominator r i*denominator r j -
          ((T (r-1) i:ℚ)*(2*(i:ℚ)-r+1))*((T (r+1) j:ℚ)*((r:ℚ)+1-j))*
            ((r:ℚ)+1-i)*(2*(j:ℚ)-r+1) -
          ((T (r-1) j:ℚ)*(2*(j:ℚ)-r+1))*((T (r+1) i:ℚ)*((r:ℚ)+1-i))*
            ((r:ℚ)+1-j)*(2*(i:ℚ)-r+1) := by unfold kernel denominator; ring
    _ = _ := by
      rw [ratio_down hp hi hi', ratio_up hj hj', ratio_down hp hj hj', ratio_up hi hi']
      unfold denominator offset slope
      ring

/-- A positive coefficient stays positive as the index pair moves inward. -/
theorem ordered_sign {r i j u v : ℕ} (hp : 0 < r) (hiu : i ≤ u)
    (huv : u ≤ v) (hvj : v ≤ j) (hsum : i+j=u+v) (hout : 0 < kernel r i j) :
    0 < kernel r u v := by
  have houter : 0 < (T r i:ℚ) * T r j := by
    unfold kernel at hout
    nlinarith [show (0:ℚ) ≤ (T (r-1) i:ℚ)*T (r+1) j by positivity,
      show (0:ℚ) ≤ (T (r-1) j:ℚ)*T (r+1) i by positivity]
  have hi : 0 < T r i := Nat.pos_of_ne_zero (by intro h; simp [h] at houter)
  have hj : 0 < T r j := Nat.pos_of_ne_zero (by intro h; simp [h] at houter)
  obtain ⟨hir, hri⟩ := T_pos.mp hi
  obtain ⟨hjr, hrj⟩ := T_pos.mp hj
  have hur : u ≤ r := by omega
  have hru : r ≤ 2*u := by omega
  have hvr : v ≤ r := by omega
  have hrv : r ≤ 2*v := by omega
  have hinner : (0:ℚ) < (T r u:ℚ)*T r v := by
    exact_mod_cast Nat.mul_pos (T_pos.mpr ⟨hur,hru⟩) (T_pos.mpr ⟨hvr,hrv⟩)
  have s : (i:ℚ)+j = (u:ℚ)+v := by exact_mod_cast hsum
  have a : (0:ℚ) ≤ (r:ℚ)-((i:ℚ)+j)/2 := by
    have : (i:ℚ)+j ≤ 2*r := by exact_mod_cast (show i+j≤2*r by omega)
    linarith
  have b : (0:ℚ) ≤ (i:ℚ)+j-r := by
    have : (r:ℚ) ≤ (i:ℚ)+j := by exact_mod_cast (show r≤i+j by omega)
    linarith
  have hslope : 0 ≤ slope ((r:ℚ)-((i:ℚ)+j)/2) ((i:ℚ)+j-r) := by
    unfold slope
    positivity
  have gap : (((v:ℚ)-u)/2)^2 ≤ (((j:ℚ)-i)/2)^2 := by
    have a₁ : (u:ℚ) ≤ v := by exact_mod_cast huv
    have a₂ : (i:ℚ) ≤ u := by exact_mod_cast hiu
    have a₃ : (v:ℚ) ≤ j := by exact_mod_cast hvj
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have H := kernel_identity hp hir hri hjr hrj
  dsimp only at H
  have positive := mul_pos (mul_pos hout (denominator_pos hir hri)) (denominator_pos hjr hrj)
  rw [H] at positive
  have hC := pos_of_mul_pos_right positive (le_of_lt houter)
  have G := kernel_identity hp hur hru hvr hrv
  dsimp only at G
  rw [← s] at G
  have hD := mul_le_mul_of_nonneg_left gap hslope
  have hC' : 0 < offset ((r:ℚ)-((i:ℚ)+j)/2) ((i:ℚ)+j-r) -
      slope ((r:ℚ)-((i:ℚ)+j)/2) ((i:ℚ)+j-r) * (((v:ℚ)-u)/2)^2 := by linarith
  have q := mul_pos hinner hC'
  rw [← G] at q
  exact pos_of_mul_pos_left (pos_of_mul_pos_left q (denominator_pos hvr hrv).le)
    (denominator_pos hur hru).le

end Patterns.Cassini
