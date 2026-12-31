import FiveProfiles
import FiveRound

/-! Index the four surviving entries by lattice points in a triangle. The height m absorbs the parity of the distinguished length. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

noncomputable def read (b m : ℕ) (r : ℕ×ℕ) : Multiset ℕ :=
  trace (H (degree (3*b+6+2*m))) (b+2*r.1) (1+r.2) (2+m-3*r.1-r.2)

noncomputable def candidates (b m : ℕ) := (rows m).image (read b m)

variable {b : ℕ} {Z : Multiset ℕ}

theorem point_ok (f : b=1 ∨ b=2) (e : (x,y) ∈ rows m) :
    Valid (b+2*x) (1+y) (2+m-3*x-y) ∧
      3*b+6+2*m=total (b+2*x) (1+y) (2+m-3*x-y) := by
  rw [rows_in] at e
  unfold Valid total
  omega

theorem index_exact (f : b=1 ∨ b=2) :
    Z ∈ candidates b m ↔ Possible (degree (3*b+6+2*m)) Z := by
  constructor
  · intro v
    obtain ⟨⟨x,y⟩,l,rfl⟩ := mem_image.mp v
    obtain ⟨u,h⟩ := point_ok f l
    exact ⟨_,_,_,u,congrArg degree h,rfl⟩
  rintro ⟨x,y,z,p,h,rfl⟩
  unfold Valid at p
  unfold degree total at h
  let a := (x-b)/2
  have v : b+2*a=x := by unfold a;omega
  refine mem_image.mpr ⟨(a,y-1),(rows_in ..).mpr (by omega),?_⟩
  change trace _ (b+2*a) (1+(y-1)) (2+m-3*a-(y-1))=_
  rw [v,show 1+(y-1)=y by omega,show 2+m-3*a-(y-1)=z by omega]

theorem index_size (f : b=1 ∨ b=2) : (candidates b m).card=rounded (2*m+6) := by
  unfold candidates
  rw [card_image_of_injOn,rows_exact,quota_closed]
  rintro ⟨i,j⟩ u ⟨x,y⟩ v g
  obtain ⟨p,e⟩ := point_ok f u
  obtain ⟨q,r⟩ := point_ok f v
  obtain ⟨w,z,_⟩ := parameters_unique p q (congrArg degree e) (congrArg degree r) g
  exact Prod.ext (show i=x by omega) (show j=y by omega)

noncomputable def choices (n : ℕ) :=
  if n%2=1 then candidates 1 ((n-9)/2) else candidates 2 ((n-12)/2)

def qcount (n : ℕ) : ℕ :=
  if n%2=1 then rounded (n-3) else rounded (n-6)

theorem choices_count (l : 9≤n) (f : n≠10) :
    (choices n).card=qcount n ∧ ∀ Z, Z ∈ choices n ↔ Possible (degree n) Z := by
  unfold choices qcount
  by_cases e : n%2=1
  · rw [if_pos e,if_pos e,index_size (.inl rfl),show 2*((n-9)/2)+6=n-3 by omega]
    refine ⟨rfl,fun Z => ?_⟩
    rw [index_exact (.inl rfl),show 3*1+6+2*((n-9)/2)=n by omega]
  rw [if_neg e,if_neg e,index_size (.inr rfl),show 2*((n-12)/2)+6=n-6 by omega]
  refine ⟨rfl,fun Z => ?_⟩
  rw [index_exact (.inr rfl),show 3*2+6+2*((n-12)/2)=n by omega]

theorem first_sizes :
    (qcount 9,qcount 11,qcount 12,qcount 13,qcount 14,qcount 15,qcount 16)=(1,1,1,2,1,3,2) :=
  by decide +kernel

end Shores.Five
end Hex.Honey
