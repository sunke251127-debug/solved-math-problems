import Patterns.ThirdBox

/-!
# Comparing a failure weight to two neighboring switches

Use i for the index of a possible first failure in IV. For
parameter one the two adjacent comparisons start at 11+2i and
12+2i. For parameter two they start at 30+2i and 31+2i.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree

def Track.pad : Track → ℕ
  | .desc => 1
  | _ => 0

def Track.position (d : Track) (i : ℕ) := 2*i+d.pad

namespace Interlace
open CoefficientBox CoefficientBox.B Track Adjacent

def test (d : Track) (i u : B) :=
  let p := lit d.param
  let b := mid d i u
  (4*b*b-5*lo d i u*hi d i u) * (p*p*p+2*p*u) * (p*p*p+2*p*u) + 4*u*u*u*b*b

def highest : Track → B → B
  | .asc, _ => 0
  | .desc, i =>
    0-7315660800*(i+1)*(i+3)*(i+4)*(i+5)*(i+5)*(i+6)*(i+6)
  | .longer, i =>
    let u := i+9
    14631321600*(i+12)*(i+13)*(i+14)*(i+14)*(108+56*u+u*u-u*u*u)

def index (d : Track) (i : B) := lit d.start+(2*i+lit d.pad)

def extra (i : B) :=
  let t := (i+1)*(i+1)*(i+1)
  17340121312772751360000*t*t*t*t

def first (d : Track) (i u : B) :=
  test d i u*front d (index d i) - diff d (index d i) u*highest d i

def last (d : Track) (i u : B) :=
  let r := index d i + 1
  diff d r u*highest d i - test d i u*(front d r + extra i)

variable {d : Track} (hd : d.base = true) (x y z : ℝ) (i u : B)

theorem extra_eval :
    value x y z (extra i) = 362880^4*(value x y z i + 1)^12 := by
  simp only [extra,value_mul,value_add]
  repeat rw [value_num]
  norm_num
  ring

theorem index_eval (d : Track) (j : ℕ) :
    value j y z (index d X) = ↑(d.start + d.position j) := by
  simp only [index,value_add,value_lit,value_mul,value_X,position]
  rw [value_num]
  norm_num

include hd

theorem highest_eval :
    value x y z (highest d i) = 362880^2*d.lead (↑d.offset+value x y z i) := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    simp only [highest,value_mul,value_sub,value_add,Track.offset,lead]
    repeat rw [value_num]
    norm_num
    ring

theorem literal (u v : ℝ) :
    let a := d.entries u v
    ScoreThree.difference d.param v a.lo a.mid a.hi = d.poly (↑d.offset+u) v := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    norm_num [entries,poly,Track.offset,param,Triple.up,ScoreThree.dirIV]
    ring_nf

theorem test_eval :
    value x y z (test d i u) =
      362880^2*d.poly (↑d.offset+value x y z i) (value x y z u) := by
  simp only [test,value_add,value_mul,value_sub,value_lit,lo_eval hd,mid_eval hd,hi_eval hd]
  repeat rw [value_num]
  rw [← literal hd]
  norm_num [ScoreThree.difference]
  ring

end Interlace
end Patterns.Weighted.ScoreThree
