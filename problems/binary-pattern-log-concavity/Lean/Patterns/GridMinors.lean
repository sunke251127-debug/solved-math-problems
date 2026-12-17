import Patterns.GridValues

/-! Polarisation keeps all mixed terms. Shifting the length
by a in the slope test allows a marked factor to use 2a free legs. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

def turn (h l : ℕ) (u v : Corner) (p t : ℕ) : ℤ :=
  2*(value h l u p (t+1)*value h l v p (t+1))-
  (value h l u p t*value h l v p (t+2)+value h l v p t*value h l u p (t+2))

def tilt (h l : ℕ) (a : ℤ) (u v : Corner) (p t : ℕ) : ℤ :=
  let x := value h l u p t
  let y := value h l v p t
  let X := value h l u p (t+1)
  let Y := value h l v p (t+1)
  let s := value h (l+1) u p t
  let r := value h (l+1) v p t
  ((t:ℤ)-a)*(x*(Y+2*(r+y))+y*(X+2*(s+x)))-
    ((t:ℤ)+1-a)*(X*(y+2*r)+Y*(x+2*s))

variable {h : ℕ}

theorem turn_degree (hh : 2 ≤ h) (l : ℕ) (u v : Corner) :
    Chartwise h (2*(l+h-1)) (turn h l u v) := by
  intro p t hl
  rw [two_mul]
  have ha (w : Corner) (i : ℕ) (hi : i ≤ 2) := hl.value_degree hh hi l w
  exact subtract (((ha u 1 (by decide)).mul (ha v 1 (by decide))).scale 2)
    (((ha u 0 (by decide)).mul (ha v 2 le_rfl)).add
      ((ha v 0 (by decide)).mul (ha u 2 le_rfl)))

theorem tilt_degree (hh : 2 ≤ h) (l : ℕ) (a : ℤ) (u v : Corner) :
    Chartwise h (2*(l+h)) (tilt h l a u v) := by
  intro p t hl
  have ha (w : Corner) (i : ℕ) (hi : i ≤ 2) := hl.value_degree hh hi l w
  have hx (w : Corner) : Degree (l+h) (fun n => value h l w (p n) (t n)) :=
    enlarge (ha w 0 (by decide)) (by omega)
  have hy (w : Corner) : Degree (l+h) (fun n => value h l w (p n) (t n+1)) :=
    enlarge (ha w 1 (by decide)) (by omega)
  have hs (w : Corner) : Degree (l+h) (fun n => value h (l+1) w (p n) (t n)) :=
    enlarge (hl.value_degree hh (show 0 ≤ 2 by decide) (l+1) w) (by omega)
  have hb (w : Corner) := (hy w).add (((hs w).add (hx w)).scale 2)
  have hc (w : Corner) := (hx w).add ((hs w).scale 2)
  have ht := hl.1.degree
  rw [show 2*(l+h)=1+(l+h-1+(l+h)) by omega]
  exact subtract ((subtract ht (Degree.const a 1)).mul
    (((ha u 0 (by decide)).mul (hb v)).add ((ha v 0 (by decide)).mul (hb u))))
    ((subtract (ht.add (Degree.const 1 1)) (Degree.const a 1)).mul
      (((ha u 1 (by decide)).mul (hc v)).add ((ha v 1 (by decide)).mul (hc u))))

end Patterns.Grid
