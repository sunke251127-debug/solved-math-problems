import RaySeason

/-! The full table has least eventual period 48. No positive period holds at every order from 14 onward. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r d p : ℕ} {b e : Bool}

theorem menu_grid (hk : 1≤k) : (r,b,s,e) ∈ menu k ↔ GridOrders k r b s e :=
  (menu_iff hk).trans (grid_spectrum hk)

theorem joint_step (l : 15≤k) (u : 48 ∣ p) (h : 0<p) :
    Joint (k+p) v n q r b s e ↔ Joint k v n q r b s e := by
  have y : 1≤k := by omega
  have z : 1≤k+p := by omega
  rw [joint_iff z,joint_iff y,Rule,Rule]
  have w : (k+p)%8=k%8 := by omega
  by_cases f : v=0
  · have t := (menu_periods 5 p h).mpr ⟨le_rfl,u⟩ k (by omega)
    rw [if_pos f,if_pos f,← menu_grid y,← menu_grid z,t,w]
    simp [show 9≤k by omega,show 9≤k+p by omega]
  have t := (mode_period_iff (s:=15) h).mpr ⟨le_rfl,by omega⟩ k l v n q
  have c : IsHalfTurn.FaceOrder (k+p) ↔ IsHalfTurn.FaceOrder k := by
    unfold IsHalfTurn.FaceOrder
    omega
  rw [if_neg f,if_neg f]
  simp only [Marked,Signed,t,c,ray_step (show 11≤k by omega) (show p%8=0 by omega)]

theorem joint_periods (x : 1≤d) (h : 0<p) :
    (∀ k, d≤k → pairsAt (k+p)=pairsAt k) ↔ 15≤d ∧ 48 ∣ p := by
  constructor
  · intro w
    have t (k : ℕ) (a : d≤k) (v n q r : ℕ) (b s e : Bool) :
        Joint (k+p) v n q r b s e ↔ Joint k v n q r b s e := by
      rw [← pairs_iff (by omega : 1≤k+p),← pairs_iff (x.trans a),w k a]
    have m := (mode_period_iff (s:=d) h).mp (by
      intro k a v n q
      rw [← forget_grid (by omega : 1≤k+p),← forget_grid (x.trans a)]
      simp only [t k a])
    have y := (menu_periods d p h).mp (by
      intro k a
      ext z
      obtain ⟨r,b,s,e⟩ := z
      have u : 1≤k+p := by omega
      rw [menu_grid u,menu_grid (x.trans a),← forget_profile u,← forget_profile (x.trans a)]
      simp only [t k a])
    exact ⟨m.1,y.2⟩
  rintro ⟨l,u⟩ k a
  ext z
  obtain ⟨⟨v,n,q⟩,⟨r,b,s,e⟩⟩ := z
  rw [pairs_iff (by omega : 1≤k+p),pairs_iff (x.trans a),joint_step (by omega) u h]

end Ternary

end Hex.Honey
