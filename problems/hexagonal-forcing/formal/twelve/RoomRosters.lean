import SharpRooms
import Inertia

/-! Check the lists of oriented terminal candidates against seven small representatives. Their distinct second moments certify separation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World

def forms : Stock :=
  [[(0,0),(0,1)],
   [(0,0),(0,1),(0,2),(1,-1)],
   [(0,0),(0,1),(1,-1),(1,0)],
   [(0,0),(0,1),(1,-1),(1,1)],
   [(0,0),(0,1),(0,2),(0,3),(1,-1),(1,3)],
   [(0,0),(0,1),(0,2),(1,-1),(1,0),(1,2)],
   [(0,0),(0,1),(1,-3),(1,-1),(2,-3),(2,-2)]]

def reads (T : List Pt) : Bool :=
  forms.any (fun L => decide (L.length=T.length) && T.any (fun p =>
    (List.finRange 6).any (fun i =>
      [false,true].any (fun b => aligned L T ⟨p,i,b⟩))))

theorem values : forms.map mark2=[2,34,16,26,168,94,136] := by decide +kernel

theorem no_repeats : (forms.map mark2).Nodup := by rw [values];decide +kernel

theorem read_one : reads basePair=true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem read_two : ∀ L ∈ usableBridges, reads L.room=true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem read_three : ∀ R ∈ usableTripods, reads R.room=true := by decide +kernel

theorem within_of_reads {L : List Pt} {c : Bool} {F : Chart c}
    (v : reads L=true) (e : A=L.toFinset.image F.f) : Within forms A := by
  obtain ⟨X,p,z⟩ := List.any_eq_true.mp v
  simp only [Bool.and_eq_true] at z
  obtain ⟨a,_,q⟩ := List.any_eq_true.mp z.2
  obtain ⟨i,_,y⟩ := List.any_eq_true.mp q
  obtain ⟨b,_,w⟩ := List.any_eq_true.mp y
  exact ⟨X,p,(aligned_congr w).trans ⟨c,F,e⟩⟩

end Grow.Rooms

end Hex.Honey
