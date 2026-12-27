import Patterns.AxisFlowParts

/-!
# The two scales of displacement for excess lower dimers

Let d count the excess. When the central slacks
are too far apart to use unchanged indices, the
lower slack is at most two fifths of d(p−2) plus one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem near_slacks (hp : 55 ≤ p) (hd : d ≤ 3)
    (he : v+3 ≤ u+d*(p-2)) (h : 7*u < 2*v+11) :
    5*(u+(p-4)) ≤ 11*p ∧ v+2 ≤ 5*p := by
  have := Nat.mul_le_mul_right (p-2) hd
  omega

theorem far_slacks (hp : 55 ≤ p) (hd : 4 ≤ d) (hs : 2*d ≤ s+1)
    (he : v+3 ≤ u+d*(p-2)) (hf : u+d*(p-2) ≤ v+5) (h : 7*u < 2*v+11) :
    p-4 ≤ v ∧ 51*u+26*(p-4) ≤ 25*(v-(p-4)) ∧
    25*((v-(p-4))+(s+1)+1) ≤ 18*p*(s+1+1) := by
  have hh := Nat.mul_le_mul_right (p-2) hd
  have hn : 10*v ≤ 7*((s+1)*p) := by
    have hl : 2*(d*(p-2)) ≤ (s+1)*p := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul hs (Nat.sub_le p 2)
    omega
  refine ⟨by omega,by omega,?_⟩
  have ht := Nat.mul_le_mul_right (s+2) hp
  have hu : v-(p-4) ≤ v := Nat.sub_le v _
  nlinarith only [ht,hn,hu,Nat.zero_le s,hp]

end Patterns.Weighted.AxisFlow
