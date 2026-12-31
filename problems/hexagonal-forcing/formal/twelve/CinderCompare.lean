import DeltaEqual

/-! Compare drawings after discarding all balanced pairs of measurements. The one- and two-triple reconstructions without cancellation only use this weaker observation. -/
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

def SameDelta (D E : World) : Prop :=
  D.A.card=E.A.card ∧ ∀ m, Shores.Delta.excess D.A m=Shores.Delta.excess E.A m

theorem SameSizes.reduce (g : SameSizes D E) : SameDelta D E :=
  ⟨g.1,fun _ => by simp only [Shores.Delta.excess,g.1,g.2]⟩

theorem SameDelta.other {F : World} (g : SameDelta D E) (h : SameDelta D F) :
    SameDelta E F :=
  ⟨g.1.symm.trans h.1,fun m => (g.2 m).symm.trans (h.2 m)⟩

theorem SameDelta.shift (g : SameDelta D E) :
    Shores.Delta.variation D.A=Shores.Delta.variation E.A := by
  simp only [Shores.Delta.variation,g.1,g.2]

theorem SameDelta.keep {Z : Multiset ℕ} (g : SameDelta D E) (h : Seen D.A Z) : Seen E.A Z :=
  fun m => (g.2 m).symm.trans (h m)

theorem SameDelta.number (g : SameDelta D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) : (D.forks 3).card=(E.forks 3).card := by
  rw [D.forks_value d a,E.forks_value e b,g.shift]

theorem SameDelta.one (g : SameDelta D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (p : D.forks 3={t}) (q : E.forks 3={r}) :
    D.widths t=E.widths r :=
  (g.keep (D.lone_peaks d a p).2).unique (E.lone_peaks e b q).2

theorem SameDelta.six (g : SameDelta D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (w : Shores.Delta.variation D.A=6)
    (i : t≠s) (j : r≠v) (p : D.forks 3={t,s}) (q : E.forks 3={r,v}) :
    (D.widths t=E.widths r ∧ D.widths s=E.widths v) ∨
    (D.widths t=E.widths v ∧ D.widths s=E.widths r) := by
  have y := g.shift
  have f := ((D.twin_peaks d a i p).resolve_right (fun x => by have := x.1; omega)).2
  have h := ((E.twin_peaks e b j q).resolve_right (fun x => by have := x.1; omega)).2
  have c := D.widths_triple d a (show t ∈ D.forks 3 by rw [p];simp)
  rw [g.1] at c
  exact ordered c (E.widths_triple e b (by rw [q];simp))
    (E.widths_triple e b (by rw [q];simp)) ((g.keep f).unique h)

end World
end Hex.Honey
