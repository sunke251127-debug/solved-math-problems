import KeySplit

/-! A fixed number of high bits can be checked in each block.
Joining two such certificates does not inspect either list again. -/
namespace Hex.Honey.Grow
set_option autoImplicit false

def Buck : ℕ → Type
  | 0 => List ℤ
  | n+1 => Buck n × Buck n

namespace Buck

instance decEq : (n : ℕ) → DecidableEq (Buck n)
  | 0 => inferInstanceAs (DecidableEq (List ℤ))
  | n+1 =>
    letI : DecidableEq (Buck n) := decEq n
    inferInstanceAs (DecidableEq (Buck n × Buck n))

def split (d : ℕ) : (n : ℕ) → List ℤ → Buck n
  | 0, v => v
  | n+1, v =>
    (split d n (v.filter (digit (d+n))),split d n (v.filter fun x => !digit (d+n) x))

def join : (n : ℕ) → Buck n → Buck n → Buck n
  | 0, a, b => (show List ℤ from a) ++ (show List ℤ from b)
  | n+1, (a,b), (c,e) => (join n a c,join n b e)

def distinct : (n : ℕ) → Buck n → Prop
  | 0, v => (show List ℤ from v).Nodup
  | n+1, (x,y) => distinct n x ∧ distinct n y

variable {d n : ℕ} {v w : List ℤ}

theorem combine (d n : ℕ) (v w : List ℤ) :
    split d n (v++w)=join n (split d n v) (split d n w) := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih => simp only [split,List.filter_append,join,ih]

theorem add {x y : Buck n} (a : split d n v=x) (b : split d n w=y) :
    split d n (v++w)=join n x y := by rw [combine,a,b]

theorem check {x : Buck n} (a : split d n v=x) (b : distinct n x) : v.Nodup := by
  subst x
  induction n generalizing v with
  | zero => exact b
  | succ n ih =>
    simp only [split,distinct] at b
    exact nodup_sides (p:=digit (d+n)) (ih b.1) (ih b.2)

theorem fork {x y : Buck n} (a : distinct n x) (b : distinct n y) :
    distinct (n+1) (x,y) := ⟨a,b⟩

theorem finish {x : List ℤ} (d : ℕ) (h : sparse d x=true) : distinct 0 x :=
  sparse_keys d h

end Buck
end Hex.Honey.Grow
