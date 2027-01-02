import CinderMatch
import OutpostPassage

/-! A common excess multiset need not give common complete readings. Keep each measurement function separate. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {D} {E : World} {l : ℕ} {s : D.Gate} {r v : E.Gate}

theorem SameDelta.dull (g : SameDelta D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (y : D.forkSizes≠E.forkSizes) : D.Dull := by
  by_contra v
  apply y
  apply g.signature a b d e
  intro u
  exact .inr (by by_contra n;exact v ⟨u,n⟩)

theorem SameDelta.move_passage {Z : Multiset ℕ}
    (g : SameDelta D E) (w : D.Dull) (b : Optimal E.A l) (e : 3≤l) (u : Seen D.A Z) :
    Passage D.A.card E.observed E.peaks Z := by
  have z : E.Dull := by
    refine ⟨g.shift.symm.trans w.1,?_⟩
    have h := w.2
    simp only [g.2] at h
    exact h
  obtain ⟨_,U,h,k⟩ := z.pass b e
  rwa [g.1,(g.keep u).unique h]

theorem SameDelta.by_peaks (g : SameDelta D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (c : D.peaks=E.peaks) : D.forkSizes=E.forkSizes := by
  by_contra n
  have h := (g.dull a b d e n).enough a d
  obtain ⟨t,s,i,p⟩ := card_eq_two.mp h
  obtain ⟨r,v,j,q⟩ := card_eq_two.mp ((g.number a b d e).symm.trans h)
  have u := E.widths_triple e b (show r ∈ E.forks 3 by rw [q]; simp)
  have x := E.widths_triple e b (show v ∈ E.forks 3 by rw [q]; simp)
  rw [← g.1] at u x
  apply n
  rw [D.pair_sizes i p,E.pair_sizes j q]
  rw [peaks,peaks,p,q,sum_pair i,sum_pair j] at c
  rcases ordered (D.widths_triple d a (t:=t) (by rw [p];simp)) u x c with ⟨f,y⟩|⟨f,y⟩
  · rw [f,y]
  rw [f,y]
  exact Multiset.pair_comm _ _

end World
end Hex.Honey
