import RowStats

/-! Evaluate a rectangular compatibility table using small identifying low bits. Division discards all of them. Their choice has no effect on the count. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def tagged (f : Panel → ℕ) : List Panel → ℕ → List ℕ
  | [],_ => []
  | x::l,j => ((2^10)*f x+j%1024)::tagged f l (j+1)

def hitRow (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::l => (if (a &&& b)<1024 then 1 else 0) + hitRow a l

def hitGrid (Y : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a::t => hitRow a Y + hitGrid Y t

theorem tag_back (m i : ℕ) : ((2^10)*m+i%1024)/(2^10)=m := by
  rw [Nat.mul_add_div (by decide : 2^10>0)]
  have u : i%1024/(2^10)=0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<1024))
  rw [u,add_zero]

theorem tag_compare (a b i j : ℕ) :
    (((2^10)*a+i%1024) &&& ((2^10)*b+j%1024))<1024 ↔ (a &&& b)=0 := by
  have h (w : ℕ) : w<1024 ↔ w/(2^10)=0 := by
    rw [Nat.div_eq_zero_iff]
    omega
  rw [h,Nat.and_div_two_pow,tag_back,tag_back]

theorem hit_row (x : Panel) (M : List Panel) (i j : ℕ) :
    (M.filter (Allowed false x)).length =
    hitRow ((2^10)*x.marks+i%1024) (tagged Panel.halo M j) := by
  induction M generalizing j with
  | nil => rfl
  | cons y M ih =>
    rw [List.filter_cons,tagged,hitRow]
    simp only [Allowed,clearPair,Bool.not_false,Bool.true_or,Bool.true_and,beq_iff_eq,
      tag_compare,← ih]
    split <;> simp [Nat.add_comm]

theorem hit_grid (L M : List Panel) (i : ℕ) :
    countRows false L M = hitGrid (tagged Panel.halo M 0) (tagged Panel.marks L i) := by
  unfold countRows
  induction L generalizing i with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,tagged,hitGrid,ih (i+1),hit_row x M i 0]

theorem grid_exact (h : hitGrid (tagged Panel.halo M 0) (tagged Panel.marks L 0)=n) :
    countRows false L M=n := (hit_grid L M 0).trans h

end Saddle
end Grow
end Hex.Honey
