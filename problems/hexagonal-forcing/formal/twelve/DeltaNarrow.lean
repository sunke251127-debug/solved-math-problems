import DeltaTrace
import DeltaCompare

/-! The four-port ambiguity threshold on actual directed histograms. The outside budget is essential at orders thirty and thirty-four. -/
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

theorem unmarked {D : World} {t s : D.Gate}
    (hk : 3≤k) (a : Optimal D.A k) (w : Shores.Delta.variation D.A=4)
    (b : ¬∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22)
    (n : t≠s) (e : D.forks 3={t,s}) :
    D.A.card%35=14 ∧ ∃ Z, Seen D.A Z ∧ Located D.A.card D.observed (D.widths t+D.widths s) Z := by
  have x : t ∈ D.forks 3 := by rw [e];simp
  have y : s ∈ D.forks 3 := by rw [e];simp
  obtain ⟨o,l,_⟩ := D.ternary_root hk a x
  have q := (D.center_type hk a (by rw [e];simp [n]) l).trans (if_neg b)
  obtain ⟨_,Z,g,f⟩ := (D.twin_peaks hk a n e).resolve_left (fun y => by have := y.1;omega)
  exact ⟨(D.duo_rule hk a l x y n).1,Z,g,D.located hk a l q x y n f⟩

theorem SameSizes.narrow (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (w : Shores.Delta.variation D.A=4)
    (z : k<38) (n : ¬∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22)
    (i : t≠s) (j : r≠v) (p : D.forks 3={t,s}) (q : E.forks 3={r,v}) :
    D.widths t+D.widths s=E.widths r+E.widths v := by
  have n' : ¬∃ m, 0<Shores.Delta.excess E.A m ∧ m%35=22 := by
    simp only [Shores.Delta.excess,g.1,g.2] at n
    exact n
  obtain ⟨h,Z,x,f⟩ := unmarked d a w n i p
  obtain ⟨_,Y,u,o⟩ := unmarked e b (g.shift.symm.trans w) n' j q
  have m : D.observed=E.observed := funext g.2
  rw [← (x.shift g.1 g.2).unique u,← g.1,← m] at o
  have := a.2.2.2.trans (main_result.2.2 _ d).1
  exact f.unique o h (by omega)

end World
end Hex.Honey
