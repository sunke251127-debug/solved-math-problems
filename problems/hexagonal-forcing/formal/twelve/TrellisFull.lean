import TrellisPacks
import SoleRows

/-! Enumerate all minimum lists of probes up to reordering. The same triangular lattice that counts repeated outer arms gives a closed formula for every required separation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

open Shores.Single
variable {d a b c e : ℕ} {S : Multiset ℕ}

def encode (d : ℕ) (u : ℕ × ℕ) :=
  round (d-u.1) u.1 (u.1+u.2) (d-u.1-u.2)

def schedules (d : ℕ) := (paired d).image (encode d)

theorem exact_schedules :
    S ∈ schedules d ↔ ApartBy d S ∧ S.card≤2*d := by
  rw [optimal_lists,schedules,mem_image]
  constructor
  · rintro ⟨⟨b,y⟩,t,rfl⟩
    rw [paired_mem] at t
    exact ⟨d-b,b,b+y,d-b-y,rfl,by omega,by omega,by omega,by omega⟩
  rintro ⟨a,b,c,e,rfl,q,r,t,u⟩
  refine ⟨(b,c-b),(paired_mem _ _ _).mpr (by omega),?_⟩
  change round (d-b) b (b+(c-b)) (d-b-(c-b))=_
  rw [show d-b=a by omega,show b+(c-b)=c by omega,show a-(c-b)=e by omega]

theorem readings :
    (round a b c e).count 49=a ∧ (round a b c e).count 70=b ∧
    (round a b c e).count 62=c ∧ (round a b c e).count 79=e := by
  simp [round,Multiset.count_replicate]

theorem schedules_count (d : ℕ) : (schedules d).card=(d+2)^2/4 := by
  rw [schedules,card_image_of_injOn,Shores.Single.paired_card]
  rintro ⟨x,y⟩ _ ⟨z,w⟩ _ t
  change round (d-x) x (x+y) (d-x-y)=round (d-z) z (z+w) (d-z-w) at t
  have h := readings (a:=d-x) (b:=x) (c:=x+y) (e:=d-x-y)
  rw [t] at h
  have g := readings (a:=d-z) (b:=z) (c:=z+w) (e:=d-z-w)
  simp only [Prod.mk.injEq]
  omega

theorem no_repeat (a : ApartBy d S) (b : S.Nodup) : d≤2 := by
  have y : dist S 0 3=S.count 49+S.count 70 := by
    clear a b
    induction S using Multiset.induction_on with
    | empty => simp [dist]
    | @cons x s ih =>
      have h : hit 0 3 x=(if x=49 then 1 else 0)+(if x=70 then 1 else 0) := by
        have z : ∀ y ∈ insert 0 keys, hit 0 3 y=(if 49=y then 1 else 0)+(if 70=y then 1 else 0) :=
          by decide +kernel
        have u := z _ (range_cut x)
        simp only [hit,clipped,eq_comm (a:=49),eq_comm (a:=70),
          clipped_iff (by decide : 49 ∈ keys),clipped_iff (by decide : 70 ∈ keys)] at u
        exact u
      rw [dist_cons,ih,h,Multiset.count_cons,Multiset.count_cons]
      split_ifs <;> omega
  have q := a 0 3 (by decide)
  have r := Multiset.nodup_iff_count_le_one.mp b 49
  have t := Multiset.nodup_iff_count_le_one.mp b 70
  omega

theorem erase_one (a : ApartBy 2 S) (b : S.Nodup) (c : S.card≤4) :
    S=round 1 1 1 1 := by
  obtain ⟨x,y,z,w,rfl,h,p,_,_⟩ := optimal_lists.mp ⟨a,c⟩
  have r := Multiset.nodup_iff_count_le_one.mp b
  have u := r 49
  have v := r 70
  have k := r 62
  have f := r 79
  have t := readings (a:=x) (b:=y) (c:=z) (e:=w)
  rw [show x=1 by omega,show y=1 by omega,show z=1 by omega,show w=1 by omega]

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
