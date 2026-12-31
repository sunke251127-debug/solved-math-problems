import CinderSelect
import CinderChoices

/-! The reduced observation of any optimal drawing with four unmarked readings admits an explicit finite classification. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

variable {Z : Multiset ℕ} {F G : Multiset (Multiset ℕ)}

def Listing (n : ℕ) (Z : Multiset ℕ) (F : Multiset (Multiset ℕ)) : Prop :=
  ∃ x y z, Fits n x y z ∧ Z=trace (cells n) x y z ∧ F=signature (cells n) x y z

theorem observed_form (d : 3≤k) (a : Optimal D.A k) (w : D.Dull) :
    ∃ n, k=degree n ∧ D.A.card=cells n ∧ ∃ Z, Seen D.A Z := by
  have t := upper d a
  rw [w.1] at t
  unfold Rule at t
  obtain ⟨_,Z,v,_⟩ := w.pass a d
  have := a.2.2.2.trans (main_result.2.2 _ d).1
  exact ⟨k/4,by unfold degree;omega,by unfold cells;omega,Z,v⟩

theorem compatible (d : 3≤k) (w : D.Dull) (l : D.A.card=cells n)
    (u : Seen D.A Z) (g : SameDelta D E) (b : Optimal E.A k) :
    Listing n Z E.forkSizes := by
  have v : E.Dull := by
    refine ⟨g.shift.symm.trans w.1,?_⟩
    have f := w.2
    simp only [g.2] at f
    exact f
  have r := g.1.symm.trans l
  obtain ⟨x,y,z,p,f,t⟩ := pieces d b v r (g.keep u)
  rw [r] at f t
  exact ⟨x,y,z,p,f,t⟩

theorem select_form (p : Fits n x y z) (r : Picks n x y z u) :
    ∃ i j, Fits n i j u ∧ trace (cells n) x y z=trace (cells n) i j u := by
  rcases r with ⟨t,o⟩
  unfold Fits at p
  rcases t with e|e|e <;> subst u
  · refine ⟨y,z,by unfold Fits;omega,?_⟩
    unfold trace
    rw [show x+y+z=y+z+x by omega,Multiset.cons_swap (cells n-35*y) (cells n-35*x),
      Multiset.cons_swap (cells n-35*z) (cells n-35*x)]
  · exact ⟨x,z,by unfold Fits;omega,(trace_same _ _ _ _).symm⟩
  exact ⟨x,y,p,rfl⟩

theorem pick_set (p : Fits n x y z) (q : Listing n (trace (cells n) x y z) G) :
    ∃ u, Picks n x y z u ∧ ∃ i j, Fits n i j u ∧
      trace (cells n) x y z=trace (cells n) i j u ∧ G=signature (cells n) i j u := by
  obtain ⟨i,j,u,v,e,f⟩ := q
  exact ⟨u,selection p v rfl e,i,j,v,e,f⟩

end Shores.Five
end Hex.Honey
