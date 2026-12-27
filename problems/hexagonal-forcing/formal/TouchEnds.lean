import SharpEnds

/-! Only the stated adjacent pairs can meet the target distance at an occupied end. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem touch42 (p : 3≤n)
    (l : (duo 0 1 a 1 y).length=n+1) (z : (duo 0 1 b 1 j).length=n+1)
    (e : |excess (duo 0 1 a 1 y)-excess (duo 0 1 b 1 j)|≤scaleD n (distTwo n)) :
    Near n 2 (excess (duo 0 1 a 1 y)) (excess (duo 0 1 b 1 j)) := by
  rw [split_diff l z] at e
  rw [duo_len] at l z
  have g : a+1+y=n := by omega
  have k : b+1+j=n := by omega
  rw [end_diff (g.trans k.symm)] at e
  rcases steep42.only (by omega) g k (line42 (by omega)).ge e with v|⟨v,_⟩
  · rw [show a=b by omega,show y=j by omega]
    exact .inl rfl
  have t := v.map (fun i => excess (edgeWord n 1 i))
  rw [edge_on g,edge_on k] at t
  exact .inr ⟨_,_,.split,t⟩

theorem touch43 (p : 3≤n)
    (l : (duo 0 2 a 1 y).length=n+1) (z : (duo 0 2 b 1 j).length=n+1)
    (e : |excess (duo 0 2 a 1 y)-excess (duo 0 2 b 1 j)|≤scaleD n (distThree n)) :
    Near n 3 (excess (duo 0 2 a 1 y)) (excess (duo 0 2 b 1 j)) := by
  rw [double_diff l z] at e
  rw [duo_len] at l z
  have g : a+1+y=n := by omega
  have k : b+1+j=n := by omega
  rw [end_diff (g.trans k.symm)] at e
  rcases steep43.only (by omega) g k (line43 (by omega)).ge e with v|⟨v,_⟩
  · rw [show a=b by omega,show y=j by omega]
    exact .inl rfl
  have t := v.map (fun i => excess (edgeWord n 2 i))
  rw [edge_on g,edge_on k] at t
  exact .inr ⟨_,_,.double,t⟩

theorem touch63 (p : 3≤n)
    (l : (duo x 2 a 1 0).length=n+1) (z : (duo i 2 b 1 0).length=n+1)
    (e : |excess (duo x 2 a 1 0)-excess (duo i 2 b 1 0)|≤scaleD n (distThree n)) :
    Near n 3 (excess (duo x 2 a 1 0)) (excess (duo i 2 b 1 0)) := by
  rw [double_diff l z,spread_turn 6 4 3,spread_turn 6 4 3] at e
  rw [duo_len] at l z
  have g : a+1+x=n := by omega
  have k : b+1+i=n := by omega
  rw [end_diff (g.trans k.symm)] at e
  have u := line63 (n:=n) (by omega)
  rcases steep63.only (by omega) g k u.1 e with v|⟨v,w⟩
  · rw [show a=b by omega,show x=i by omega]
    exact .inl rfl
  have t := v.map (fun i => excess (rearWord n i))
  rw [rear_on g,rear_on k] at t
  exact .inr ⟨_,_,.rear (u.2.mp w),t⟩

end
end Hex.Honey.Low
