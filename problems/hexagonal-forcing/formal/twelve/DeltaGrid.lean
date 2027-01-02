import DeltaColumn

/-! Boundary flood test for long strips. Nonnegative rows of height 32 permit arbitrary length. A positive bit is used only after proving the queried cell belongs to that domain. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World
variable {A B C X : Finset Pt} {x y p o : Pt} {k : ℕ} {D : World} {t : D.Gate}
variable {y : Pt}
def indexOfCell (p : Pt) := p.1.toNat*32+p.2.toNat

def validRow (p : Pt) := 0≤p.1 ∧ 0≤p.2 ∧ p.2<32

instance validRowDec (p) : Decidable (validRow p) := by unfold validRow;infer_instance

def footprint : List Pt → ℕ
  | [] => 0
  | p::L => 2^indexOfCell p ||| footprint L

def FitsRows (U : List Pt) := ∀ p ∈ U, validRow p
instance validRowAllDec (U) : Decidable (FitsRows U) := by unfold FitsRows;infer_instance

theorem equal_position (a : validRow x) (b : validRow y) (c : indexOfCell x=indexOfCell y) : x=y := by
  unfold validRow at a b
  unfold indexOfCell at c
  apply Prod.ext <;> omega

variable {L U' : List Pt} {n m : ℕ}

theorem flag_iff (a : FitsRows L) (b : validRow x) :
    (footprint L).testBit (indexOfCell x)=true ↔ x ∈ L := by
  induction L with
  | nil => simp [footprint]
  | cons y L ih =>
    have s : FitsRows L := fun z e => a z (List.mem_cons_of_mem _ e)
    have h : indexOfCell y=indexOfCell x ↔ x=y :=
      ⟨fun e => equal_position b (a _ List.mem_cons_self) e.symm,by rintro rfl;rfl⟩
    simp only [footprint,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih s,
      List.mem_cons,decide_eq_true_eq]
    exact or_congr h Iff.rfl

def GridTest (n : ℕ) (x : Pt) (U : List Pt) :=
  U.Nodup ∧ peels U=true ∧ FitsRows U ∧
    (∀ y ∈ U, y≠x ∧ n.testBit (indexOfCell y)=true) ∧
    ∀ y ∈ U, ∀ i : I, let z := y+dir i; z≠x → n.testBit (indexOfCell z)=true → (footprint U).testBit (indexOfCell z)=true

instance gridDec (n x U) : Decidable (GridTest n x U) := by
  unfold GridTest
  infer_instance

theorem grid_closed (a : FitsRows L) (e : footprint L=n) (v : GridTest n x U') :
    Closed (L.toFinset.erase x) U' := by
  subst n
  obtain ⟨d,h,g,s,q⟩ := v
  refine ⟨d,h,?_,?_⟩
  · intro y i
    exact mem_erase.mpr ⟨(s y i).1,List.mem_toFinset.mpr ((flag_iff a (g y i)).mp (s y i).2)⟩
  intro y i z j k
  obtain ⟨r,t⟩ := mem_erase.mp k
  have u := List.mem_toFinset.mp t
  have b := a z u
  obtain ⟨l,rfl⟩ := mem_nbr.mp j
  exact (flag_iff g b).mp (q y i l r ((flag_iff a b).mpr u))

end Shores.Delta
end Hex.Honey
