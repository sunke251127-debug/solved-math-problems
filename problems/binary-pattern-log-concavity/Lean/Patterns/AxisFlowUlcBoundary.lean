import Patterns.AxisFlowUlcRead

/-!
# The product estimate for every boundary and gate count

Choose the multiplicative bound according to the boundary and the
number of remaining gates. When the right index has no gates, length
zero contributes nothing and all positive lengths use the final bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem piece_mark (hq : 1 ≤ q) (p s n t : ℕ) :
    hitPiece p 1 s q n t = hitBlend p s (q-1) (markRate q n) t := by
  simp [hitPiece,show q ≠ 0 by omega]

theorem piece_last (hp : 2 ≤ p) (hs : 3 ≤ s) (hm : 3 ≤ n) (t : ℕ) :
    hitPiece p 1 s 4 (n+1) (p-2+(p-2+t)) * hitPiece p 1 s 0 (n-1) t ≤
      9/8*lastExtra n*shiftCost s * hitPiece p 1 s 2 n (p-2+t)^2 := by
  obtain ⟨hy,hl⟩ := mark_last hm
  have hx := (mark_rate (q:=2) le_rfl hm).1.le
  cases t with
  | zero =>
    have he : hitPiece p 1 s 0 (n-1) 0 = 0 := by simp [hitPiece,prior]
    have hn := shift_nonneg hs
    have hh : 0 ≤ lastExtra n := by linarith
    rw [he,mul_zero]
    positivity
  | succ t =>
    have he : hitPiece p 1 s 0 (n-1) (t+1) = boxes p s 0 t := by simp [hitPiece,prior]
    rw [he,piece_mark (by decide : 1 ≤ 4),piece_mark (by decide : 1 ≤ 2)]
    exact blend_last hp hs hx hy hl t

theorem piece_inside (hp : 2 ≤ p) (hs : 3 ≤ s) (hq : 3 ≤ q) (hu : q+1 ≤ s)
    (hm : q+1 ≤ n) (t : ℕ) :
    hitPiece p 1 s (q+2) (n+1) (p-2+(p-2+t)) * hitPiece p 1 s (q-2) (n-1) t ≤
      (1+markExtra q n/3)*shiftCost s * hitPiece p 1 s q n (p-2+t)^2 := by
  obtain ⟨hx,h1⟩ := mark_rate (by omega : 2 ≤ q) hm
  obtain ⟨hy,hl,hr⟩ := mark_extra (by omega : 2 ≤ q) hm
  have he := blend_shifts hp (by omega : 4 ≤ s) (by omega : q-3+4 ≤ s+1) hx h1 hy hl hr t
  rw [show q-3+4=q+2-1 by omega,show q-3+2=q-1 by omega] at he
  rw [piece_mark (by omega : 1 ≤ q+2),piece_mark (by omega : 1 ≤ q-2),
    piece_mark (by omega : 1 ≤ q),show q-2-1=q-3 by omega]
  exact he

end Patterns.Weighted.AxisFlow
