import OutpostRail
import SplitThreshold
import OutpostNumber

/-! Compare the completed multisets over one directed histogram. Equal total multisets force equal unordered groups by the two-triple lemma. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {D E : World} {l : ℕ} {s : D.Gate} {r v : E.Gate}

theorem full_passage {D : World} {t s : D.Gate}
    (hk : 3≤k) (a : Optimal D.A k) (w : Shores.Delta.variation D.A=4)
    (b : ¬∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22)
    (n : t≠s) (e : D.forks 3={t,s}) :
    D.A.card%35=14 ∧ ∃ Z, Seen D.A Z ∧ Passage D.A.card D.observed D.peaks Z := by
  have x : t ∈ D.forks 3 := by rw [e];simp
  have y : s ∈ D.forks 3 := by rw [e];simp
  obtain ⟨o,l,_⟩ := D.ternary_root hk a x
  have q := (D.center_type hk a (by rw [e];simp [n]) l).trans (if_neg b)
  obtain ⟨_,Z,g,f⟩ := (D.twin_peaks hk a n e).resolve_left (fun y => by have := y.1;omega)
  rw [peaks,e,sum_pair n]
  exact ⟨(D.duo_rule hk a l x y n).1,Z,g,D.price_of_triples hk a l q x y n e f⟩


def Dull (D : World) : Prop :=
  Shores.Delta.variation D.A=4 ∧ ¬∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22

theorem SameSizes.dull (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (y : D.forkSizes≠E.forkSizes) : D.Dull := by
  by_contra v
  apply y
  apply g.signature a b d e
  intro u
  exact .inr (by by_contra n;exact v ⟨u,n⟩)

theorem Dull.enough (h : D.Dull) (a : Optimal D.A k) (d : 3≤k) :
    (D.forks 3).card=2 := by rw [D.forks_value d a,h.1]

theorem Dull.pass (w : D.Dull) (a : Optimal D.A k) (d : 3≤k) :
    D.A.card%35=14 ∧ ∃ Z, Seen D.A Z ∧ Passage D.A.card D.observed D.peaks Z := by
  obtain ⟨_,_,n,p⟩ := card_eq_two.mp (w.enough a d)
  exact full_passage d a w.1 w.2 n p

theorem SameSizes.move_passage {Z : Multiset ℕ}
    (g : SameSizes D E) (w : D.Dull) (b : Optimal E.A l) (e : 3≤l) (u : Seen D.A Z) :
    Passage D.A.card D.observed E.peaks Z := by
  have z : E.Dull := by
    refine ⟨g.shift.symm.trans w.1,?_⟩
    have h := w.2
    simp only [Shores.Delta.excess,g.1,g.2] at h
    exact h
  obtain ⟨_,U,h,k⟩ := z.pass b e
  have m : D.observed=E.observed := funext g.2
  rwa [g.1,m,(u.shift g.1 g.2).unique h]

theorem SameSizes.by_peaks (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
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
