import Patterns.RecoveryFlatBase

/-!
# The zero-degree bound and the two small scores

The bound with even T covers all scores at least three. To
move to odd T we retain the gain in the denominator. The only
lost pair there is k=3, b=2, treated by a direct comparison.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

variable {k b : ℕ}

theorem flat_many (hk : 3 ≤ k) (hb : 5 ≤ b) : flat k b := by
  have h : (k+1)*line k*(k+3)*weight false 5 < 4*mass (2*k) 5 := by
    have hi := base5 hk
    simpa only [flat,show ceiling k 5=(k+3)*(5+3)^2 by rfl,weight_flat,Nat.mul_assoc] using hi
  have hi := propagate (by change 6 ≤ 2*k; omega) h hb
  have hc : ceiling k b=(k+3)*(b+3)^2 := by
    rw [ceiling,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simpa only [flat,hc,weight_flat,Nat.mul_assoc] using hi

theorem flat_bound (hk : 3 ≤ k) (hb : 2 ≤ b) : flat k b := by
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h
  · exact base2 hk
  · exact base3 hk
  · exact base4 hk
  exact flat_many hk h

theorem two (hb : 2 ≤ b) : 3*(5*(b+3)^2)*b*(b-1) < 4*mass 5 b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 2+x-1=1+x by omega]
  suffices hh : 3*(5*(2+x+3)^2)*(2+x)*(1+x)*120 < 4*(6*7*rising (2+x) 5) by
    rw [← clear_ways,ways_comm (2+x) 5,show Nat.factorial 5=120 by decide] at hh
    apply cancel_right (d:=120)
    simpa only [mass,Nat.mul_assoc] using hh
  simp only [rising]
  apply gap (333360+x*(291672+x*(94800+x*(17760+x*(2400+x*168))))) (by positivity)
  ring

theorem mass_right (T b : ℕ) :
    (T+1)^2*mass (T+1) b = (T+3)*(T+b+1)*mass T b := by
  have h : ways (T+1) b*(T+1) = ways T b*(T+b+1) := by
    rw [ways_comm (T+1) b,ways_comm T b,ways_step,Nat.add_comm b T]
  calc
    _ = ways (T+1) b*(T+1)*((T+1)*(T+2)*(T+3)) := by unfold mass; ring
    _ = _ := by rw [h]; unfold mass; ring

theorem odd_factor (hk : 3 ≤ k) (hb : 2 ≤ b) (he : 4 ≤ k ∨ 3 ≤ b) :
    (line k+(k-1))*(2*k+1)^2 ≤ line k*((2*k+3)*(2*k+b+1)) := by
  by_cases h : 4 ≤ k
  · have hh : (line k+(k-1))*(2*k+1)^2 ≤ line k*(2*k+3)^2 := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [line,show 4+x-2=2+x by omega,show 4+x-1=3+x by omega,
        show 2*(4+x)-3=5+2*x by omega]
      apply le_of_lt
      apply gap (157+x*(251+x*(104+12*x))) (by positivity)
      ring
    exact hh.trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)))
  rw [show k=3 by omega]
  calc
    _ ≤ line 3*((2*3+3)*(2*3+3+1)) := by decide
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end Patterns.Weighted.Recovery
