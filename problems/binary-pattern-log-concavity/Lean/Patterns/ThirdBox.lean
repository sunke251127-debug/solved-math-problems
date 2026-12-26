import Patterns.ThirdDelta

/-!
# Integer certificates for the adjacent difference

Each of the four counts in a product carries a factor of 9!.
The leading coefficient uses the same positive scale.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Adjacent
open CoefficientBox CoefficientBox.B

def lo (d : Track) (i u : B) : B :=
  match d with
  | .asc => 0
  | .desc => pairUp (8+i) (7+i) (6+i) u
  | .longer => pairUp (18+i) (16+i) (14+i) u

def mid (d : Track) (i u : B) : B :=
  match d with
  | .asc => 0
  | .desc => tripUp (8+i) (7+i) (6+i) (5+i) u
  | .longer => tripUp (18+i) (16+i) (14+i) (12+i) u

def hi (d : Track) (i u : B) : B :=
  match d with
  | .asc => 0
  | .desc => B.quartUp (8+i) (7+i) (6+i) (5+i) (4+i) u
  | .longer => B.quartUp (18+i) (16+i) (14+i) (12+i) (10+i) u

def diff (d : Track) (i u : B) :=
  lo d (i+1) u * hi d (i+1) u * (mid d i u * mid d i u) -
  lo d i u * hi d i u * (mid d (i+1) u * mid d (i+1) u)

def front : Track → B → B
  | .asc, _ => 0
  | .desc, i => 334493080879104000*(1-i)*(i+3)*
      ((i+4)*(i+4)*(i+4))*((i+5)*(i+5)*(i+5))*((i+6)*(i+6)*(i+6)*(i+6))*
      ((i+7)*(i+7))
  | .longer, i => 668986161758208000*(i+11)*(i+12)*
      ((i+13)*(i+13)*(i+13))*((i+14)*(i+14)*(i+14))*((i+15)*(i+15))*(i+16)*
      (2112+136*i-15*i*i-i*i*i)

def fifth (u : B) := u*u*u*u*u

variable {d : Track} (hd : d.base = true) (x y z : ℝ) (i u : B)

theorem fifth_eval : value x y z (fifth u) = (value x y z u)^5 := by
  simp only [fifth,value_mul]
  ring

include hd

theorem lo_eval :
    value x y z (lo d i u) = 362880*(d.entries (value x y z i) (value x y z u)).lo := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    norm_num [lo,Track.entries,Triple.up,eval_pairUp,value_add]
    repeat rw [value_num]
    norm_num

theorem mid_eval :
    value x y z (mid d i u) = 362880*(d.entries (value x y z i) (value x y z u)).mid := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    norm_num [mid,Track.entries,Triple.up,eval_tripUp,value_add]
    repeat rw [value_num]
    norm_num

theorem hi_eval :
    value x y z (hi d i u) = 362880*(d.entries (value x y z i) (value x y z u)).hi := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    norm_num [hi,Track.entries,Triple.up,eval_quartUp,value_add]
    repeat rw [value_num]
    norm_num

theorem diff_eval :
    value x y z (diff d i u) = 362880^4*d.delta (value x y z i) (value x y z u) := by
  simp only [diff,value_sub,value_mul,lo_eval hd,hi_eval hd,mid_eval hd,
    value_add,Track.delta,Triple.step]
  rw [value_num]
  norm_num
  ring

theorem front_eval :
    value x y z (front d i) = 362880^4*d.leading (value x y z i) := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    simp only [front,value_mul,value_add,value_sub,Track.leading]
    repeat rw [value_num]
    norm_num
    ring

end Patterns.Weighted.ScoreThree.Adjacent
