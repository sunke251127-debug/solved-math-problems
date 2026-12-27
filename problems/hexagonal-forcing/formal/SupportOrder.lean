import SupportBox

/-! At fixed length and mass, each increase in the number of occupied sites strictly increases the bottom term. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem solo_bump (h : 0<x+y) : 693*q*(q^x+q^y)≤9 := by
  have g : q^x+q^y≤1+13/1000 := by
    rcases (show 0<x ∨ 0<y by omega) with z|z
    · linarith [(mini z).right,base_one y]
    · linarith [(mini z).right,base_one x]
  have p := mul_le_mul q_high g (add_nonneg (base_nonneg _) (base_nonneg _))
    (by norm_num)
  linarith only [p]

theorem solo_split (l : (solo x 2 y).length=(duo i 1 a 1 j).length) :
    excess (solo x 2 y)<excess (duo i 1 a 1 j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,duo_len] at l;omega)
  rw [solo_form,split_form,l]
  norm_num [charge]
  linarith only [p,c0_min (duo i 1 a 1 j).length,c1_min (duo i 1 a 1 j).length,
    (limits42.spread_bounds i j (Nat.succ_pos a)).1]

theorem solo_double (l : (solo x 3 y).length=(duo i 2 a 1 j).length) :
    excess (solo x 3 y)<excess (duo i 2 a 1 j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,duo_len] at l;omega)
  rw [solo_form,double_form,l]
  norm_num [charge]
  linarith only [p,c0_min (duo i 2 a 1 j).length,c1_min (duo i 2 a 1 j).length,
    (limits63.spread_bounds i j (Nat.succ_pos a)).1]

theorem solo_trio (l : (solo x 3 y).length=(trio i a b j).length) :
    excess (solo x 3 y)<excess (trio i a b j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,trio_len] at l;omega)
  rw [solo_form,trio_form,l]
  norm_num [charge]
  linarith only [p,c0_min (trio i a b j).length,c1_min (trio i a b j).length,
    c2_min (trio i a b j).length,mix_lower i j (Nat.succ_pos a) (Nat.succ_pos b)]

theorem double_trio (l : (duo x 2 c 1 y).length=(trio i a b j).length) :
    excess (duo x 2 c 1 y)<excess (trio i a b j) := by
  rw [double_form,trio_form,l]
  linarith only [c0_min (trio i a b j).length,c1_min (trio i a b j).length,
    c2_min (trio i a b j).length,mix_lower i j (Nat.succ_pos a) (Nat.succ_pos b),
    (limits63.spread_bounds x y (Nat.succ_pos c)).2]

theorem solo_pair (hd : 0<charge d) (l : (solo x d y).length=(solo i d j).length)
    (e : excess (solo x d y)=excess (solo i d j)) : Swap x y i j := by
  rw [solo_form,solo_form,l] at e
  have w : 0<693*q := by have := q_pos;positivity
  exact power_pair (mul_left_cancel₀ w.ne' (add_left_cancel (mul_left_cancel₀
    (show 8*charge d≠0 by positivity) e)))

end
end Hex.Honey.Low
