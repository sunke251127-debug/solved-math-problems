import LowBounds

/-! Separate supports by coarse explicit bounds on the nonconstant terms. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {t i j a b c d n m : ℕ} {x y w z u v r s : ℝ} {p l : ℤ}


structure Limits (r s v : ℝ) : Prop where
  hx : Box (head r v) 56
  hy : Box (head s v) 39
  tx : Box (tail r v) 50
  ty : Box (tail s v) 50
  g : Box (gap v) 27

theorem limits42 : Limits 4 4 2 := by
  constructor <;> constructor <;> simp only [head,tail,gap] <;>
    linarith only [q_low,q_high,q2.1,q2.2]

theorem limits63 : Limits 6 4 3 := by
  constructor <;> constructor <;> simp only [head,tail,gap] <;>
    linarith only [q_low,q_high,q2.1,q2.2]

def extra (r s u X Z Y : ℝ) :=
  tail r u*(Z*Y)+tail s u*(Z*X)+gap u*q*(X*Y)

theorem spread_extra : spread r s u x z y =
    head r u*x + head s u*y - gap u*z + extra r s u x z y := by
  unfold spread extra
  ring

theorem Limits.rest (h : Limits r s u) (x y : ℕ) (ha : 0<a) :
    Box (extra r s u (q^x) (q^a) (q^y)) 2 :=
  (((h.tx.mul ((mini ha).mul (full y))).add (h.ty.mul ((mini ha).mul (full x)))).add
    ((h.g.mul baseQ).mul ((full x).mul (full y)))).mono (by norm_num)

theorem Limits.spread_bounds (h : Limits r s u) (x y : ℕ) (ha : 0<a) :
    -1≤spread r s u (q^x) (q^a) (q^y) ∧ spread r s u (q^x) (q^a) (q^y)≤97 := by
  have f := (h.hx.mul (full x)).add (h.hy.mul (full y))
  have g := h.g.mul (mini ha)
  have j := h.rest x y ha
  rw [spread_extra]
  constructor <;> linarith only [f.left,f.right,g.left,g.right,j.left,j.right]

def more (X U V Y : ℝ) :=
  K*(X*U+Y*V)+E*(U*V*(X+Y))+S*q*(X*Y*(U+V))+R*q*(X*Y)

def less (X U V Y : ℝ) :=
  R*(U+V)+9*q*((X+Y)*(U+V))+S*(U*V)

theorem mix_more : mix x u v y=A*(x+y)+more x u v y-less x u v y := by
  unfold mix more less
  ring

theorem more_box (x y : ℕ) (ha : 0<a) (hb : 0<b) :
    Box (more (q^x) (q^a) (q^b) (q^y)) 2 := by
  have o := (full x).mul (full y)
  exact ((((boxK.mul (((full x).mul (mini ha)).add ((full y).mul (mini hb)))).add
    (boxE.mul (((mini ha).mul (mini hb)).mul ((full x).add (full y))))).add
    (boxS_q.mul (o.mul ((mini ha).add (mini hb))))).add (boxR_q.mul o)).mono (by norm_num)

theorem less_box (x y : ℕ) (ha : 0<a) (hb : 0<b) :
    Box (less (q^x) (q^a) (q^b) (q^y)) 1 := by
  have j := (mini ha).add (mini hb)
  exact (((boxR.mul j).add (box9.mul (((full x).add (full y)).mul j))).add
    (boxS.mul ((mini ha).mul (mini hb)))).mono (by norm_num)

theorem mix_lower (x y : ℕ) (ha : 0<a) (hb : 0<b) :
    -1≤mix (q^x) (q^a) (q^b) (q^y) := by
  rw [mix_more]
  linarith only [(boxA.mul ((full x).add (full y))).left,
    (more_box x y ha hb).left,(less_box x y ha hb).right]

end
end Hex.Honey.Low
