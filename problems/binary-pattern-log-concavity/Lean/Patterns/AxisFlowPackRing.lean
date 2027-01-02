import Patterns.AxisFlowPackPair

/-!
# The arithmetic rules preserve the represented value

The two polynomial witnesses are needed only in
the proof. Products retain the two negative signs
on the positive side.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {x u v : ℝ} {a b : Pair} {w n : ℕ}

theorem Models.add (ha : Models x a u) (hb : Models x b v) :
    Models x (a+b) (u+v) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := ha
  obtain ⟨r,s,hr,hs,rfl⟩ := hb
  refine ⟨p+r,q+s,?_,?_,?_⟩
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  simp only [eval₂_add,eval₂_mul]
  ring

theorem Models.sub (ha : Models x a u) (hb : Models x b v) :
    Models x (a-b) (u-v) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := ha
  obtain ⟨r,s,hr,hs,rfl⟩ := hb
  refine ⟨p+s,q+r,?_,?_,?_⟩
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  simp only [eval₂_add,eval₂_mul]
  ring

theorem Models.mul (ha : Models x a u) (hb : Models x b v) :
    Models x (a*b) (u*v) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := ha
  obtain ⟨r,s,hr,hs,rfl⟩ := hb
  refine ⟨p*r+q*s,p*s+q*r,?_,?_,?_⟩
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  · intro t
    simp only [eval_add,eval_mul,hp,hq,hr,hs] <;> rfl
  simp only [eval₂_add,eval₂_mul]
  ring

end Packed
end Patterns.Weighted.AxisFlow
