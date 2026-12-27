import Patterns.DimerSignAll

noncomputable section
open Patterns.Weighted.DimerSign

example (s : ℕ) : D s (-1) = 0 := D_neg s (by decide)
example (s : ℕ) : 0 < D s 0 := D_pos s le_rfl

example (s : ℕ) : H s 5 0 < H s 2 3 :=
  H_strict s (by decide) (by decide) (by decide)
    (mul_pos (D_pos _ (by decide)) (D_pos _ (by decide)))

example : cleared 1 2 0 = 24 := by norm_num [cleared]
example : cleared 1 1 0 = 8 := by norm_num [cleared]

example : upperRate 3 4 1 2 0 = 14/15 := by norm_num [upperRate]

example {k s l w e m : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ k+1)
    (hl : k ≤ 2*l+1) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hm' : m ≤ 2*(w+1)) :
    upperRate k s l w e ≤ 4/(k+1)+8/(m+4) :=
  upper_rate hk hs hs' hl he hw hm hm'

open Patterns.Weighted

example {c : Axis.Center} (hp : c.p=1) {z : ℝ} (hz : 0 < z) :
    -c.gap z / z < 4/((c.k:ℝ)+1)+8/((Excess.excess c:ℝ)+4) :=
  DimerSign.bound hp hz

example {c : Axis.Center} (hp : c.p=1) {z : ℝ} (hz : 0 < z)
    {b : ℕ} (he : Excess.R c c.k=2*b) : 0 < c.gap z :=
  DimerSign.even_gap hp hz he
