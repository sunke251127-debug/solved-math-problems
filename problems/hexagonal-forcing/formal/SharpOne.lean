import SharpSolo

/-! The equality condition for a single unit of expense. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem sorted_solo (h : W.sum=1) (l : W.length=n+1) :
    ∃ x y, x≤y ∧ x+y=n ∧ excess W=excess (solo x 1 y) := by
  obtain ⟨x,y,rfl⟩ := solo_one h
  rw [solo_len] at l
  rcases le_total x y with p|p
  · exact ⟨x,y,p,by omega,rfl⟩
  refine ⟨y,x,p,by omega,?_⟩
  rw [solo_form,solo_form,solo_len,solo_len,add_comm x y,add_comm (q^x)]

theorem sharp_one (p : 2≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=1) (v : L.sum=1)
    (e : |excess W-excess L|≤scaleD n (distOne n)) :
    Near n 1 (excess W) (excess L) := by
  obtain ⟨x,y,h,a,f⟩ := sorted_solo u l
  obtain ⟨i,j,g,b,w⟩ := sorted_solo v z
  rw [f,w] at e ⊢
  rw [solo_diff (n:=n) (by rw [solo_len,a]) (by rw [solo_len,b]),← jump_one p,
    show 8*charge 1*693*q=4*693*q by norm_num [charge],
    abs_mul,abs_of_pos (show 0<4*693*q by have := q_pos;positivity)] at e
  have r := (mul_le_mul_iff_right₀ (show 0<4*693*q by have := q_pos;positivity)).mp e
  rcases lt_trichotomy x i with hx|rfl|hi
  · have t := jump_place a b hx g r
    refine .inr ⟨_,_,.middle,.inr ⟨?_,?_⟩⟩
    · rw [neighbour,t.1,show y=n-n/2+1 by omega]
    rw [central,t.2,show j=n-n/2 by omega]
  · exact .inl (by rw [show y=j by omega])
  rw [abs_sub_comm] at r
  have t := jump_place b a hi h r
  refine .inr ⟨_,_,.middle,.inl ⟨?_,?_⟩⟩
  · rw [central,t.2,show y=n-n/2 by omega]
  rw [neighbour,t.1,show j=n-n/2+1 by omega]

end
end Hex.Honey.Low
