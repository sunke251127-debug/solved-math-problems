import GroveBox

/-! Multiplicity-free separation of the four short entries suffices for a lower bound, even if some longer entries coincide. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}
variable {t u v w i' j' a' b' c' d' d : ℕ}

def apartPick (t a b c d : ℕ) :=
  a<t ∧ t≤b ∧ b<2*t ∧ 2*t≤c ∧ c<3*t ∧ 3*t≤d ∧ d<4*t

theorem picked_inj (l : wide x y z t) (u : apartPick t a b c d) (v : apartPick t a' b' c' d')
    (h : picked n x y z a b c d=picked n x y z a' b' c' d') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  unfold picked record at h
  have m := recover_rays (by rfl) (add_left_cancel h)
  have e (j : ℕ) (r : j=a ∨ j=b ∨ j=c ∨ j=d) :
      j=y-1-a' ∨ j=x+y-1-b' ∨ j=z-1-c' ∨ j=x+z-1-d' ∨
      j=a' ∨ j=b' ∨ j=c' ∨ j=d' := by
    have q : j ∈ (↑[y-1-a,x+y-1-b,z-1-c,x+z-1-d,a,b,c,d] : Multiset ℕ) := by
      simp only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inr (Or.inr (Or.inr (Or.inr r)))
    rw [m] at q
    simpa only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] using q
  unfold wide at l
  unfold apartPick at u v
  refine ⟨?_,?_,?_,?_⟩
  · have := e a (by simp)
    omega
  · have := e b (by simp)
    omega
  · have := e c (by simp)
    omega
  have := e d (by simp)
  omega

end Forests
end Hex.Honey
