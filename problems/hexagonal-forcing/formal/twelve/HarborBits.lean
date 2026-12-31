import HarborTicket

/-! Compact boundary checks for the long components. The rectangular index is injective on the checked box. Outside that box a positive lookup is never used to infer membership. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

def code (p : Pt) := (p.1+32).toNat*64+(p.2+32).toNat

def fits (p : Pt) := -32≤p.1 ∧ p.1<32 ∧ -32≤p.2 ∧ p.2<32

instance fitsDec (p) : Decidable (fits p) := by unfold fits;infer_instance

def mask : List Pt → ℕ
  | [] => 0
  | p::L => 2^code p ||| mask L

def FitsAll (U : List Pt) := ∀ p ∈ U, fits p
instance fitsAllDec (U) : Decidable (FitsAll U) := by unfold FitsAll;infer_instance

theorem same (a : fits x) (b : fits y) (c : code x=code y) : x=y := by
  unfold fits at a b
  unfold code at c
  apply Prod.ext <;> omega

variable {L U' : List Pt} {n m : ℕ}

theorem lookup (a : FitsAll L) (b : fits x) :
    (mask L).testBit (code x)=true ↔ x ∈ L := by
  induction L with
  | nil => simp [mask]
  | cons y L ih =>
    have s : FitsAll L := fun z e => a z (List.mem_cons_of_mem _ e)
    have h : code y=code x ↔ x=y :=
      ⟨fun e => same b (a _ List.mem_cons_self) e.symm,by rintro rfl;rfl⟩
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih s,
      List.mem_cons,decide_eq_true_eq]
    exact or_congr h Iff.rfl

def Checked (n : ℕ) (x : Pt) (U : List Pt) :=
  U.Nodup ∧ peels U=true ∧ FitsAll U ∧
    (∀ y ∈ U, y≠x ∧ n.testBit (code y)=true) ∧
    ∀ y ∈ U, ∀ i : I, let z := y+dir i; z≠x → n.testBit (code z)=true → (mask U).testBit (code z)=true

instance checkDec (n x U) : Decidable (Checked n x U) := by
  unfold Checked
  infer_instance

theorem Closed.of_bits (a : FitsAll L) (e : mask L=n) (v : Checked n x U') :
    Closed (L.toFinset.erase x) U' := by
  subst n
  obtain ⟨d,h,g,s,q⟩ := v
  refine ⟨d,h,?_,?_⟩
  · intro y i
    exact mem_erase.mpr ⟨(s y i).1,List.mem_toFinset.mpr ((lookup a (g y i)).mp (s y i).2)⟩
  intro y i z j k
  obtain ⟨r,t⟩ := mem_erase.mp k
  have u := List.mem_toFinset.mp t
  have b := a z u
  obtain ⟨l,rfl⟩ := mem_nbr.mp j
  exact (lookup g b).mp (q y i l r ((lookup a b).mpr u))

end Harbors

end Hex.Honey
