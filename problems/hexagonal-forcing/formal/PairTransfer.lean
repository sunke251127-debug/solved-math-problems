import PulseLetters
import WordStride

/-! Symmetric transfer with no division. `panel` is sixteen times
the basic matrix. The remaining scalar factor is tracked separately. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

def dot (u v : Vec R) := u.a*v.a+u.b*v.b
def scale (c : R) (u : Vec R) : Vec R := ⟨c*u.a,c*u.b⟩
def start (z : R) : Vec R := ⟨1,1+z⟩
def tip (R : Type) [CommRing R] : Vec R := ⟨1,0⟩
def delta (z : R) := 1-z^2
def panel (z : R) (d : ℕ) (u : Vec R) : Vec R :=
  ⟨(24+32*z+8*z^2+↑(amount d)*delta z)*u.a+16*u.b,16*u.a⟩
def joint (z : R) (u : Vec R) : Vec R :=
  ⟨2*(1+z)^2*u.a+(3+4*z+3*z^2)*u.b,
    (3+4*z+3*z^2)*u.a+4*(1+z+z^2)*u.b⟩
def advance (z : R) (d : ℕ) (u : Vec R) := joint z (panel z d u)
def across (z : R) : List ℕ → Vec R → Vec R
  | [], v => v
  | d::L, v => across z L (advance z d v)

def line (z : R) : List ℕ → Vec R → Vec R → R
  | [], _, _ => 0
  | d::W, u, v => dot (panel z d u) (across z W.reverse v)

theorem dot_flip (u v : Vec R) : dot u v=dot v u := by unfold dot;ring

theorem dot_joint (z : R) (u v : Vec R) : dot (joint z u) v=dot u (joint z v) := by
  simp only [dot,joint]
  ring

theorem dot_panel (z : R) (d : ℕ) (u v : Vec R) :
    dot (panel z d u) v=dot u (panel z d v) := by
  simp only [dot,panel]
  ring

theorem across_append (z : R) (L W : List ℕ) (v : Vec R) :
    across z (L++W) v=across z W (across z L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons d L ih => simp only [List.cons_append,across,ih]

theorem line_tail (z : R) (d : ℕ) (h : L≠[]) (u v : Vec R) :
    line z (d::L) u v=line z L (advance z d u) v := by
  cases L with
  | nil => contradiction
  | cons b L =>
    rw [line,line,List.reverse_cons,across_append,across,across,advance,advance,← dot_joint,
      dot_panel]

theorem line_append (z : R) (d : ℕ) (h : L≠[]) (u v : Vec R) :
    line z (L++[d]) u v=line z L u (advance z d v) := by
  cases L with
  | nil => contradiction
  | cons b L => simp [line,across]

theorem line_flip (z : R) (W : List ℕ) (u v : Vec R) :
    line z W.reverse v u=line z W u v := by
  induction W generalizing u v with
  | nil => rfl
  | cons d L ih =>
    by_cases h : L=[]
    · rw [h]
      simp only [List.reverse_singleton,line,List.reverse_nil,across]
      rw [dot_panel,dot_flip]
    rw [List.reverse_cons,line_append _ _ (by simpa using h),ih,line_tail _ _ h]

end Hex.Honey.Radial