import Patterns.FirstSigns

/-! The overlapping polynomial regions cover all integral lengths,
including the rows with only one positive score. -/

noncomputable section
namespace Patterns.Weighted.First

private theorem cover (F : ℝ → ℝ → ℝ → ℝ → Prop) (m : ℕ)
    (h₀ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x+y+m) (x+m) 0 0)
    (h₁ : ∀ x : ℝ, 0 ≤ x → F (x+2) (x+3) 1 0)
    (h₂ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x+y+2) (2*x+y+4) (x+2) 0)
    (h₃ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x+2) (2*x+y+4) (x+y+2) y)
    (p n : ℕ) (hp : 2 ≤ p) (hn : m ≤ n) :
    F p n (n-p:ℕ) (n-p*2:ℕ) := by
  by_cases he : n ≤ p
  · convert h₀ (n-m:ℕ) (p-n:ℕ) (by positivity) (by positivity) using 1 <;> norm_cast <;> omega
  by_cases ho : n = p+1
  · convert h₁ (p-2:ℕ) (by positivity) using 1 <;> norm_cast <;> omega
  by_cases hb : n ≤ p*2
  · convert h₂ (n-p-2:ℕ) (p*2-n:ℕ) (by positivity) (by positivity) using 1 <;>
      norm_cast <;> omega
  · convert h₃ (p-2:ℕ) (n-p*2:ℕ) (by positivity) (by positivity) using 1 <;>
      norm_cast <;> omega

theorem middle_zero (p n : ℕ) (z : ℝ) (hp : 2 ≤ p) (hn : 2 ≤ n) (hz : 0 ≤ z) :
    0 < middle p n (n-p:ℕ) (n-p*2:ℕ) z 0 := by
  refine cover (fun p n a b => 0 < middle p n a b z 0) 2 ?_ ?_ ?_ ?_ p n hp hn
  · exact fun x y hx hy => by simpa using base_short x y z hx hy hz
  · exact fun x hx => base_one x z hx hz
  · exact fun x y hx hy => base_band x y z hx hy hz
  · exact fun x y hx hy => base_tail x y z hx hy hz

theorem middle_one (p n : ℕ) (z : ℝ) (hp : 2 ≤ p) (hn : 1 ≤ n) (hz : 0 ≤ z) :
    0 < middle p n (n-p:ℕ) (n-p*2:ℕ) z 1 := by
  refine cover (fun p n a b => 0 < middle p n a b z 1) 1 ?_ ?_ ?_ ?_ p n hp hn
  · exact fun x y hx hy => by simpa using down_short x y z hx hy hz
  · exact fun x hx => down_one x z hx hz
  · exact fun x y hx hy => down_band x y z hx hy hz
  · exact fun x y hx hy => down_tail x y z hx hy hz

theorem right_sign (p n : ℕ) (z : ℝ) (hp : 2 ≤ p) (hn : 3 ≤ n) (hz : 0 ≤ z) :
    0 < right p n (n-p:ℕ) (n-p*2:ℕ) z := by
  refine cover (fun p n a b => 0 < right p n a b z) 3 ?_ ?_ ?_ ?_ p n hp hn
  · exact fun x y hx hy => by simpa using dual_short x y z hx hy hz
  · exact fun x hx => dual_one x z hx hz
  · exact fun x y hx hy => dual_band x y z hx hy hz
  · exact fun x y hx hy => dual_tail x y z hx hy hz

private theorem late (p n : ℕ) (z : ℝ) (hp : 2 ≤ p) (hn : p < n) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < left p n (n-p:ℕ) (n-p*2:ℕ) (n-p*3:ℕ) z := by
  by_cases ho : n = p+1
  · convert up_one (p-2:ℕ) z (by positivity) hz hz1 using 2 <;> norm_cast <;> omega
  by_cases hb : n ≤ p*2
  · convert up_band (n-p-2:ℕ) (p*2-n:ℕ) z (by positivity) (by positivity) hz hz1 using 2 <;>
      norm_cast <;> omega
  by_cases ht : n = p*2+1
  · convert up_two (p-2:ℕ) z (by positivity) hz using 2 <;> norm_cast <;> omega
  by_cases hm : n ≤ p*3
  · convert up_second_band (n-p*2-2:ℕ) (p*3-n:ℕ) z (by positivity) (by positivity) hz using 2 <;>
      norm_cast <;> omega
  · convert up_long (p-2:ℕ) (n-p*3:ℕ) z (by positivity) (by positivity) hz using 2 <;>
      norm_cast <;> omega

def full (p n x y v z : ℝ) :=
  (p+1)*(p^3+p^2+2*p*z+z) * (b3 n-2*b3 x+b3 y+z*x+(b2 n-b2 x))^2 -
  2*(p^2+p+z)^2 * (n-x+1) *
    (b5 n-3*b5 x+3*b5 y-b5 v+2*z*(b3 x-b3 y)+(b4 n-2*b4 x+b4 y+z*b2 x))

theorem full_sign (p n : ℕ) (z : ℝ) (hp : 2 ≤ p) (hn : 2 ≤ n) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < full p n (n-p:ℕ) (n-p*2:ℕ) (n-p*3:ℕ) z := by
  by_cases he : n ≤ p
  · have h : 0 < small p n z := by
      convert up_short (n-2:ℕ) (p-n:ℕ) z (by positivity) (by positivity) hz hz1 using 2 <;>
        norm_cast <;> omega
    rw [Nat.sub_eq_zero_of_le he, Nat.sub_eq_zero_of_le (show n ≤ p*2 by omega),
      Nat.sub_eq_zero_of_le (show n ≤ p*3 by omega)]
    simpa [full,small,b2,b3,b4,b5] using h
  · have h := mul_pos (show 0 < (p:ℝ)+1 by positivity) (late p n z hp (by omega) hz hz1)
    unfold full
    rw [show (n:ℝ)-((n-p:ℕ):ℝ)=(p:ℝ) by rw [Nat.cast_sub (by omega)]; ring]
    unfold left at h
    convert h using 1
    ring

end Patterns.Weighted.First
