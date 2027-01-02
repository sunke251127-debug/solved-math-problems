import Basics

/-! Discrete summation. A positive entry w in a list records one nonnegative variable of cost w. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def totals (w : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if _h : n < w+1 then f n else f n + totals w f (n-(w+1))
termination_by n
decreasing_by omega

def ways (j : ℕ) : List ℕ → ℕ → ℤ
  | [] => fun n => if n=j then 1 else 0
  | w::L => totals (w-1) (ways j L)

theorem step (j : ℕ) (L : List ℕ) (w : ℕ) (h : 0<w) (n : ℕ) :
    ways j (w::L) (n+w)=ways j L (n+w)+ways j (w::L) n := by
  simp only [ways]
  rw [totals]
  simp only [Nat.sub_add_cancel h,dif_neg (show ¬ n+w<w by omega),Nat.add_sub_cancel]

def FitsAt (d : ℤ) (j : ℕ) (L : List ℕ) (m : ℕ) (f : ℕ → ℤ) :=
  ∀ n, d*ways j L (n+m)=f n

theorem base (d : ℤ) (j m : ℕ) (v : j<m) : FitsAt d j [] m (fun _ => 0) := by
  intro n
  simp [ways,show n+m≠j by omega]

theorem extend {d : ℤ} {j w : ℕ} {L : List ℕ} (h : 0<w)
    (tail : FitsAt d j L (m+w) g)
    (init : ∀ i, i<w → d*ways j (w::L) (i+m)=f i)
    (recurrence : ∀ i, f (i+w)-f i=g i) : FitsAt d j (w::L) m f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases u : n<w
    · exact init n u
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    have a := ih i (by omega)
    have b := tail i
    have c := recurrence i
    rw [show w+i+m=i+m+w by omega,step j L w h,mul_add,
      show i+m+w=i+(m+w) by omega,b,a,Nat.add_comm w i]
    omega

def sign (n : ℕ) : ℤ := (-1:ℤ)^n

def pulse (w j n : ℕ) : ℤ := if n%w=j then 1 else 0

theorem sign_move (n i : ℕ) : sign (n+i)=sign n*(-1:ℤ)^i := by
  exact pow_add _ _ _

theorem move (n w i j l : ℕ) (e : (n+l)%w=i ↔ n%w=j) :
    pulse w i (n+l)=pulse w j n := by
  simp only [pulse,e]

end Shores.Annual
end Hex.Honey
