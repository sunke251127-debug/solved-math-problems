import Patterns.AxisFlowLagCover

/-!
# Polarized adjacent test on every strip

The third coefficient is one step after the middle.
Use the prefix at the middle to avoid an extra shift.
The adjacent test and the ordinary minor need the
same changes of formula.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

def delta (h s : ℕ) (u v : Corner) (p t : ℕ) : ℤ :=
  let f := Grid.value h h u p t
  let g := Grid.value h h u p (t+1)
  let j := Grid.value h h u p (t+2)
  let b := Grid.value h (h+1) u p (t+1)
  let x := Grid.value h h v p t
  let y := Grid.value h h v p (t+1)
  let w := Grid.value h h v p (t+2)
  let c := Grid.value h (h+1) v p (t+1)
  2*(s:ℤ)*(2*(g*y)+(g-j)*c+(y-w)*b)-w*(f+g)-j*(x+y)

theorem delta_degree (hh : 2 ≤ h) (s : ℕ) (u v : Corner) :
    Chartwise h (4*h-1) (delta h s u v) := by
  intro p t hl
  have A (w : Corner) (i : ℕ) (hi : i ≤ 2) := hl.value_degree hh hi h w
  have B (w : Corner) := hl.value_degree hh (show 1 ≤ 2 by decide) (h+1) w
  have X (w : Corner) := subtract (A w 1 (by decide)) (A w 2 le_rfl)
  have Y (w : Corner) := (A w 0 (by decide)).add (A w 1 (by decide))
  have C := ((A u 1 (by decide)).mul (A v 1 (by decide))).scale 2
  have D := ((enlarge C (show h+h-1+(h+h-1) ≤ h+h-1+(h+1+h-1) by omega)).add
    ((X u).mul (B v))).add ((X v).mul (B u))
  rw [show 4*h-1=h+h-1+(h+1+h-1) by omega]
  exact subtract (subtract (D.scale (2*(s:ℤ)))
    (enlarge ((A v 2 le_rfl).mul (Y u)) (by omega)))
    (enlarge ((A u 2 le_rfl).mul (Y v)) (by omega))

def strips (h d : ℕ) (F : ℕ → ℕ → ℤ) :=
  (List.range (h+1)).all fun q =>
    (List.range (Grid.count h q)).all fun s => strip h d F q s

theorem strips_ok {F : ℕ → ℕ → ℤ} (hf : Chartwise h d F) (ok : strips h d F=true)
    (hp : 5 ≤ p) (ht : 1 ≤ t) : 0 ≤ F p t := by
  simp only [strips,List.all_eq_true,List.mem_range] at ok
  exact strip_ok hf (fun q hq => ok q (by omega)) hp ht

end LagGrid

end Patterns.Weighted.AxisFlow
