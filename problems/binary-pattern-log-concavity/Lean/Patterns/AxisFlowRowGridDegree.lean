import Patterns.AxisFlowRowGridForm

/-!
# Finite difference degrees on the final interval

A single length can remain fixed. Each variable length
is affine and stays beyond the last change of formula.
The degree bound is independent of the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

theorem curve_degree (p s : ℕ) (hh : 2 ≤ h) (u v : Corner)
    {f g : ℕ → ℕ} (hf : Line h (fun _ => p) f) (hg : Line h (fun _ => p) g) :
    Degree (4*h+1) (fun n => curve p h s u v (f n) (g n)) := by
  have A {a : ℕ → ℕ} (ha : Line h (fun _ => p) a) (w : Corner) (q : ℕ) (hq : q ≤ 1)
      (b : ℕ) (hb : b ≤ 1) :
      Degree (2*h) (fun n => Grid.value h (h+q) w p (a n+b)) :=
    enlarge (ha.value_degree hh (le_trans hb (by decide : 1 ≤ 2)) (h+q) w) (by omega)
  have B {a b : ℕ → ℕ} (ha : Line h (fun _ => p) a) (hb : Line h (fun _ => p) b)
      (q : ℕ) (hq : q ≤ 1) (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :=
    ((A ha u 0 (by decide) i hi).mul (A hb v q hq j hj)).add
      ((A ha v 0 (by decide) i hi).mul (A hb u q hq j hj))
  have C := subtract (B hf hg 1 le_rfl 1 1 le_rfl le_rfl) (B hg hf 1 le_rfl 1 1 le_rfl le_rfl)
  have L := subtract hg.1.degree hf.1.degree
  have M := (subtract L (Degree.const 1 1)).mul (B hf hg 0 (by decide) 1 0 le_rfl (by decide))
  have N := (L.add (Degree.const 1 1)).mul (B hf hg 0 (by decide) 0 1 (by decide) le_rfl)
  rw [show 4*h+1=1+(2*h+2*h) by omega]
  exact subtract (subtract (enlarge (C.scale (2*(s:ℤ))) (by omega)) M) N

theorem final_degree (p s : ℕ) (hh : 2 ≤ h) (u v : Corner) :
    Degree₂ (4*h+1) (4*h+1)
      (fun a b => curve p h s u v (cut p h+a) (cut p h+a+b)) := by
  have H (d : ℕ) : Line h (fun _ => p) (fun n => cut p h+n+d) :=
    final_line ⟨1,cut p h+d,fun n => by ring⟩ (fun n => by omega)
  constructor
  · exact fun b => curve_degree p s hh u v (H 0) (H b)
  intro a
  exact curve_degree p s hh u v (constant_line p h (cut p h+a))
    (final_line ⟨1,cut p h+a,fun n => by ring⟩ (fun n => by omega))

end RowGrid

end Patterns.Weighted.AxisFlow
