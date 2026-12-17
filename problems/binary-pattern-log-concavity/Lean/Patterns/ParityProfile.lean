import Patterns.ParityScale

/-! Limit profile for all ratios of lengths in [0,1], including zero. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

def profile (u v : Bool) (x : ℝ) (k : ℕ) :=
  Relative.ratio (poly (mass u) (mass v) (x^2)) k

private theorem poly_zero (u v : Bool) : poly (mass u) (mass v) (0^2)=mass v := by
  funext k
  unfold poly convolve
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · cases u <;> simp [mass,deg]
  · intro i _ hi
    dsimp only
    rw [zero_pow (by decide : 2 ≠ 0),zero_pow hi,mul_zero,zero_mul]

private theorem poly_pos (u v : Bool) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 < poly (mass u) (mass v) (x^2) k := by
  rcases hx.eq_or_lt with rfl|hp
  · rw [poly_zero]; exact mass_pos _ _
  exact positive_conv (fun i => mul_pos (mass_pos u i)
    (pow_pos (pow_pos hp 2) _)) (mass_pos v) k

theorem profile_pos (u v : Bool) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    profile u v x k = baseRatio (size u v k) *
      (1+extra (sgn u*(contrast x)^(size u v k)) (contrast x)) := by
  rw [← leading_ratio _ _ _ hx,profile,Relative.ratio,Relative.ratio,leading,leading,leading]
  field_simp

theorem profile_zero (u v : Bool) (k : ℕ) : profile u v 0 k=baseRatio (deg v k) := by
  rw [profile,poly_zero,Relative.ratio,mass,mass,mass,
    show deg v (k+1)=deg v k+2 by unfold deg; omega,
    show deg v (k+2)=deg v k+4 by unfold deg; omega,
    Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  have hp : 0 < ((deg v k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold baseRatio
  push_cast
  field_simp
  ring

theorem profile_limit (u v : Bool) (k : ℕ) {l : Filter ℕ} {n m : ℕ → ℕ} {x : ℝ}
    (hn : ∀ᶠ i in l, 1 ≤ n i) (hm : Tendsto m l atTop) (hx : 0 ≤ x)
    (hr : Tendsto (fun i => (n i:ℝ)/m i) l (𝓝 x)) :
    Tendsto (fun i => gap u v (n i) (m i) (k+1))
      l (𝓝 (((k:ℝ)+2)*(1-profile u v x k))) := by
  have ha j := two_compact u v j hn hm hx hr
  have he := ((ha k).mul (ha (k+2))).div ((ha (k+1)).pow 2)
    (pow_pos (poly_pos _ _ hx _) _).ne'
  apply (((tendsto_const_nhds (x := (1:ℝ))).sub he).const_mul ((k:ℝ)+2)).congr'
  filter_upwards [hn,hm.eventually_ge_atTop 1] with i hi hj
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
  have hq : 0 < (m i:ℝ) := by exact_mod_cast hj
  simp only [Pi.div_apply,gap,pairs_eq _ _ hi hj,Nat.add_sub_cancel,div_mul_div_comm,div_pow,mul_pow,
    Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1=k+2 by ring]
  rw [mul_mul_mul_comm ((n i:ℝ)^u.toNat) _ ((n i:ℝ)^u.toNat),← sq,← pow_add,
    ← pow_mul (m i:ℝ) (deg v (k+1)) 2,
    show deg v k+deg v (k+2)=deg v (k+1)*2 by unfold deg; omega,
    div_div_div_cancel_right₀ (by positivity)]

end Patterns.Parity
