import Nearest

/-! Exact distances on the three candidate pairs at the boundary. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem split_diff (l : (duo x 1 a 1 y).length=n+1) (z : (duo i 1 b 1 j).length=n+1) :
    excess (duo x 1 a 1 y)-excess (duo i 1 b 1 j)=
    spread 4 4 2 (q^x) (q^(a+1)) (q^y)-spread 4 4 2 (q^i) (q^(b+1)) (q^j) := by
  rw [split_form,split_form,l,z,add_sub_add_left_eq_sub]

theorem double_diff (l : (duo x 2 a 1 y).length=n+1) (z : (duo i 2 b 1 j).length=n+1) :
    excess (duo x 2 a 1 y)-excess (duo i 2 b 1 j)=
    spread 6 4 3 (q^x) (q^(a+1)) (q^y)-spread 6 4 3 (q^i) (q^(b+1)) (q^j) := by
  rw [double_form,double_form,l,z,add_sub_add_left_eq_sub]

theorem sharp42 (p : 3≤n) :
    |excess (edgeWord n 1 (slot n))-excess (edgeWord n 1 (slot n+1))|=
    scaleD n (distTwo n) := by
  obtain ⟨x,y⟩ := edge_pos p
  have a := edge_size x (by omega : slot n≤n) 1
  have b := edge_size (by omega) y 1
  unfold edgeWord at *
  rw [split_diff a b,end_diff (by omega),show slot n-1+1=slot n by omega,
    show slot n+1-1+1=slot n+1 by omega,steep42.sharp (by omega),line42 (by omega)]

theorem sharp43 (p : 3≤n) :
    |excess (edgeWord n 2 (slot n))-excess (edgeWord n 2 (slot n+1))|=
    scaleD n (distThree n) := by
  obtain ⟨x,y⟩ := edge_pos p
  have a := edge_size x (by omega : slot n≤n) 2
  have b := edge_size (by omega) y 2
  unfold edgeWord at *
  rw [double_diff a b,end_diff (by omega),show slot n-1+1=slot n by omega,
    show slot n+1-1+1=slot n+1 by omega,steep43.sharp (by omega),line43 (by omega)]

theorem sharp63 (p : 3≤n) (o : n%2=1) :
    |excess (rearWord n (slot n))-excess (rearWord n (slot n+1))|=
    scaleD n (distThree n) := by
  obtain ⟨x,y⟩ := edge_pos p
  have a := rear_size x (by omega : slot n≤n)
  have b := rear_size (by omega) y
  unfold rearWord at *
  rw [double_diff a b,spread_turn 6 4 3,spread_turn 6 4 3,end_diff (by omega),
    show slot n-1+1=slot n by omega,show slot n+1-1+1=slot n+1 by omega,
    steep63.sharp (by omega),(line63 (by omega)).2.mpr o]

end
end Hex.Honey.Low
