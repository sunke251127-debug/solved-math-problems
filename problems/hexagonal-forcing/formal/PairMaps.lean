import PairSplit

/-! Evaluation commutes with the transfer and both coefficients of
the variation expansion. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

variable {S : Type} [CommRing S]

def liftVec (f : R →+* S) (u : Vec R) : Vec S := ⟨f u.a,f u.b⟩

theorem map_advance (f : R →+* S) (z : R) (d : ℕ) (u : Vec R) :
    liftVec f (advance z d u)=advance (f z) d (liftVec f u) := by
  simp [liftVec,advance,panel,joint,delta,map_ofNat]

theorem map_across (f : R →+* S) (z : R) (W : List ℕ) (u : Vec R) :
    liftVec f (across z W u)=across (f z) W (liftVec f u) := by
  induction W generalizing u with
  | nil => rfl
  | cons d L ih => rw [across,ih,map_advance,across]

theorem map_blank (f : R →+* S) (z : R) (i : ℕ) (u : Vec R) :
    f (blank z i u).a=(blank (f z) i (liftVec f u)).a :=
  congrArg Vec.a (map_across f z (List.replicate i 0) u)

theorem map_away (f : R →+* S) (z : R) (W : List ℕ) (u : Vec R) :
    f (away z W u)=away (f z) W (liftVec f u) :=
  congrArg Vec.a (map_across f z W.reverse u)

theorem map_first (f : R →+* S) (z : R) (W : List ℕ) (u v : Vec R) :
    f (firstTerm z W u v)=firstTerm (f z) W (liftVec f u) (liftVec f v) := by
  simp only [firstTerm,map_sum,map_mul,map_intCast,map_blank,map_away]

theorem map_start (f : R →+* S) (z : R) : liftVec f (start z)=start (f z) := by
  simp [liftVec,start]

theorem map_tip (f : R →+* S) (z : R) :
    liftVec f (joint z (tip R))=joint (f z) (tip S) := by
  simp [liftVec,joint,tip,map_ofNat]

theorem map_linear (f : R →+* S) (n : ℕ) (z : R) (W : List ℕ) :
    f (linearTerm n z W)=linearTerm n (f z) W := by
  simp only [linearTerm,map_sum,map_mul,map_intCast,map_blank,map_start]

theorem map_cross (f : R →+* S) (n : ℕ) (z : R) (W : List ℕ) :
    f (crossTerm n z W)=crossTerm n (f z) W := by
  simp only [crossTerm,map_sum,map_mul,map_intCast,map_blank,map_first,map_start,map_tip]

end Hex.Honey.Radial