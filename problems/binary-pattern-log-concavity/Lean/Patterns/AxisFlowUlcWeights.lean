import Patterns.AxisFlowUlcLast

/-!
# The three actual weights of the first boundary

For central parameters q and m the three multipliers are
(q+2)/(m+1), q/m and (q−2)/(m−1). The left fractional change
is no larger than the corresponding decrease on the right.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def markRate (q m : ℕ) : ℝ := (q:ℝ)/m

def markExtra (q m : ℕ) : ℝ := (2*(m:ℝ)-q)/((q:ℝ)*(m+1))

def lastExtra (m : ℕ) : ℝ := 2*(m:ℝ)/(m+1)

theorem mark_rate (hq : 2 ≤ q) (hm : q+1 ≤ n) :
    0 < markRate q n ∧ markRate q n ≤ 1 := by
  have he : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact ⟨div_pos hh he,(div_le_one he).mpr (by exact_mod_cast (show q ≤ n by omega))⟩

theorem mark_extra (hq : 2 ≤ q) (hm : q+1 ≤ n) :
    0 ≤ markExtra q n ∧
    markRate (q+2) (n+1) = (1+markExtra q n)*markRate q n ∧
    markRate (q-2) (n-1) ≤ (1-markExtra q n)*markRate q n := by
  have he : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hh : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp : (0:ℝ) < n := by linarith
  have hd : (0:ℝ) < n-1 := by linarith
  have hz : 0 ≤ 2*(n:ℝ)-q := by
    exact sub_nonneg.mpr (by exact_mod_cast (show q ≤ 2*n by omega))
  unfold markRate markExtra
  rw [Nat.cast_sub hq,Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith only [hz,mul_nonneg hh.le hz]

theorem mark_last (hn : 3 ≤ n) :
    3/2 ≤ lastExtra n ∧ markRate 4 (n+1) = lastExtra n*markRate 2 n := by
  have he : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  unfold markRate lastExtra
  push_cast
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  field_simp
  <;> ring

end Patterns.Weighted.AxisFlow
