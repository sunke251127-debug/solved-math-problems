import EdgeBase

/-! The same odd spacing holds in both orientations of a doubled end. The even spacings differ. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem steep_of (a : 0<r) (b : r≤56) (p : 5≤s) (t : 2*s<r) : Steep r s := by
  have u := mul_pos a q_pos
  have v := mul_pos (by linarith only [p] : 0<s) q_pos
  have k := mul_le_mul b qfine q_pos.le (by norm_num)
  constructor <;> linarith

theorem steep42 : Steep (highW 4 2) (lowW 4 2) := by
  unfold highW lowW head tail gap
  apply steep_of <;> linarith only [q_low,q_high,q2.1,q2.2]

theorem steep43 : Steep (highW 4 3) (lowW 4 3) := by
  unfold highW lowW head tail gap
  apply steep_of <;> linarith only [q_low,q_high,q2.1,q2.2]

theorem steep63 : Steep (highW 6 3) (lowW 6 3) := by
  unfold highW lowW head tail gap
  apply steep_of <;> linarith only [q_low,q_high,q2.1,q2.2]

theorem slots (p : 0<n) :
    (∃ a, n=2*a+2) ∨ ∃ a, n=2*a+1 := by
  by_cases x : n%2=0
  · exact .inl ⟨n/2-1,by omega⟩
  exact .inr ⟨n/2,by omega⟩

theorem line42 (p : 0<n) : line n (highW 4 2) (lowW 4 2)=scaleD n (distTwo n) := by
  rcases slots p with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [distTwo,if_pos (by omega),scaleD_even,line_even,low_factor]
    norm_num
  rw [distTwo,if_neg (by omega),scaleD_odd,line_odd,high_factor]
  norm_num

theorem line43 (p : 0<n) : line n (highW 4 3) (lowW 4 3)=scaleD n (distThree n) := by
  rcases slots p with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [distThree,if_pos (by omega),scaleD_even,line_even,low_factor]
    norm_num
  rw [distThree,if_neg (by omega),scaleD_odd,line_odd,high_factor]
  norm_num

theorem line63 (p : 0<n) :
    scaleD n (distThree n) ≤ line n (highW 6 3) (lowW 6 3) ∧
    (line n (highW 6 3) (lowW 6 3)=scaleD n (distThree n) ↔ n%2=1) := by
  rcases slots p with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [distThree,if_pos (by omega),scaleD_even,line_even,low_factor]
    have u : (2*a+2)%2≠1 := by omega
    have z := mul_pos (pow_pos q_pos 2) (base_pos a)
    norm_num [u]
    constructor
    · linarith only [z]
    exact ⟨q_pos.ne',fun h => (q_pos.ne' h).elim⟩
  rw [distThree,if_neg (by omega),scaleD_odd,line_odd,high_factor]
  norm_num [show (2*a+1)%2=1 by omega]

end
end Hex.Honey.Low
