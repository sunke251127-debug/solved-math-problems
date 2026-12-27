import SharpOne
import TouchTwo
import TouchSeparate
import TightTrio

/-! A complete equality condition for the three masses at any length with n at least three. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem touch_two (p : 3≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=2) (v : L.sum=2)
    (e : |excess W-excess L|≤scaleD n (distTwo n)) :
    Near n 2 (excess W) (excess L) := by
  have h := (tight_two (by omega) e).zero p
  rcases two_cases u with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩ <;>
    rcases two_cases v with ⟨i,j,rfl⟩|⟨i,b,j,rfl⟩
  · exact .inl (solo_touch (by omega) l z (.inl rfl) e)
  · exact (far_left (far_solo_split (l.trans z.symm)) h).elim
  · exact (far_right (far_solo_split (z.trans l.symm)) h).elim
  exact sharp_split p l z e

theorem touch_normal (p : 3≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : Normal W) (v : Normal L)
    (e : |excess W-excess L|≤scaleD n (distThree n)) :
    Near n 3 (excess W) (excess L) := by
  have h := (tight_three (by omega) e).zero p
  rcases u with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩|⟨x,a,b,y,rfl⟩ <;>
    rcases v with ⟨i,j,rfl⟩|⟨i,c,j,rfl⟩|⟨i,c,d,j,rfl⟩
  · exact .inl (solo_touch (by omega) l z (.inr rfl) e)
  · exact (far_left (far_solo_double (l.trans z.symm)) h).elim
  · exact (far_left (far_solo_trio (l.trans z.symm)) h).elim
  · exact (far_right (far_solo_double (z.trans l.symm)) h).elim
  · exact sharp_double p l z e
  · exact (far_left (far_double_trio (l.trans z.symm)) h).elim
  · exact (far_right (far_solo_trio (z.trans l.symm)) h).elim
  · exact (far_right (far_double_trio (z.trans l.symm)) h).elim
  exact .inl (tight_trio p l z e)

theorem normalized (l : W.length=n+1) (u : W.sum=3) :
    ∃ P, P.length=n+1 ∧ Normal P ∧ excess W=excess P := by
  rcases normal u with f|f
  · exact ⟨W,l,f,rfl⟩
  exact ⟨W.reverse,by simpa using l,f,(excess_reverse u).symm⟩

theorem touch_three (p : 3≤n) (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=3) (v : L.sum=3)
    (e : |excess W-excess L|≤scaleD n (distThree n)) :
    Near n 3 (excess W) (excess L) := by
  obtain ⟨X,x,f,m⟩ := normalized l u
  obtain ⟨Y,y,g,t⟩ := normalized z v
  rw [m,t] at e ⊢
  exact touch_normal p x y f g e

theorem near_all (p : 3≤n) (r : 1≤t) (s : t≤3)
    (l : W.length=n+1) (z : L.length=n+1) (u : W.sum=t) (v : L.sum=t)
    (e : |excess W-excess L|≤scaleD n (stepSize n t)) :
    Near n t (excess W) (excess L) := by
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl
  · exact sharp_one (by omega) l z u v e
  · exact touch_two p l z u v e
  exact touch_three p l z u v e

theorem Pick.distance (w : Pick n t W L) (p : 3≤n) :
    |excess W-excess L|=scaleD n (stepSize n t) := by
  cases w with
  | middle => exact sharp_middle (by omega)
  | split => exact sharp42 p
  | double => exact sharp43 p
  | rear u => exact sharp63 p u

theorem pick_exists (n : ℕ) (p : 1≤t) (g : t≤3) : ∃ W L, Pick n t W L := by
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl
  · exact ⟨_,_,.middle⟩
  · exact ⟨_,_,.split⟩
  exact ⟨_,_,.double⟩

end
end Hex.Honey.Low
