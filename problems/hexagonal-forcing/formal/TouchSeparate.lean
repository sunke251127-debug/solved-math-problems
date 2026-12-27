import TightLimit

/-! Different numbers of occupied sites are more than one unit apart in the real scale. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem far_solo_split (l : (solo x 2 y).length=(duo i 1 a 1 j).length) :
    excess (solo x 2 y)+1<excess (duo i 1 a 1 j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,duo_len] at l;omega)
  rw [solo_form,split_form,l]
  norm_num [charge]
  linarith only [p,c0_min (duo i 1 a 1 j).length,c1_min (duo i 1 a 1 j).length,
    (limits42.spread_bounds i j (Nat.succ_pos a)).1]

theorem far_solo_double (l : (solo x 3 y).length=(duo i 2 a 1 j).length) :
    excess (solo x 3 y)+1<excess (duo i 2 a 1 j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,duo_len] at l;omega)
  rw [solo_form,double_form,l]
  norm_num [charge]
  linarith only [p,c0_min (duo i 2 a 1 j).length,c1_min (duo i 2 a 1 j).length,
    (limits63.spread_bounds i j (Nat.succ_pos a)).1]

theorem far_solo_trio (l : (solo x 3 y).length=(trio i a b j).length) :
    excess (solo x 3 y)+1<excess (trio i a b j) := by
  have p := solo_bump (x:=x) (y:=y) (by rw [solo_len,trio_len] at l;omega)
  rw [solo_form,trio_form,l]
  norm_num [charge]
  linarith only [p,c0_min (trio i a b j).length,c1_min (trio i a b j).length,
    c2_min (trio i a b j).length,mix_lower i j (Nat.succ_pos a) (Nat.succ_pos b)]

theorem far_double_trio (l : (duo x 2 c 1 y).length=(trio i a b j).length) :
    excess (duo x 2 c 1 y)+1<excess (trio i a b j) := by
  rw [double_form,trio_form,l]
  linarith only [c0_min (trio i a b j).length,c1_min (trio i a b j).length,
    c2_min (trio i a b j).length,mix_lower i j (Nat.succ_pos a) (Nat.succ_pos b),
    (limits63.spread_bounds x y (Nat.succ_pos c)).2]


theorem far_left (q : e+1<f) (h : |e-f|≤1) : False := by
  linarith only [q,(abs_le.mp h).1]

theorem far_right (q : e+1<f) (h : |f-e|≤1) : False := by
  linarith only [q,(abs_le.mp h).2]

end
end Hex.Honey.Low
