import FanTrace
import FanSwap

/-! Each realizable ambiguous excess table supports a whole family of different complete histograms. Split the longest arm at its first ten-cell component. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
def choice (h x y z v : ℕ) :=
  record h x y z (y-1) (x+y-1) (z-1) (x+z-1-v) 0 0 0 v

theorem choice_present (r : Shores.Five.Valid x y z) (d : v<(x+z+1)/2)
    (s : k=degree (total x y z)) (w : h=H k) :
    AmbiguousRecord k (Shores.Five.trace h x y z) (choice h x y z v) := by
  have t := r
  unfold Shores.Five.Valid at t
  exact branched (y-1) (x+y-1) (z-1) (x+z-1-v) 0 0 0 v r (by omega) (by omega) (by omega) (by omega) s w

theorem choice_mark (n x y z v j : ℕ) :
    (choice (cells n) x y z v).count (22+35*j)=
      ((fringe (cells n) x y z).count (22+35*j)+tails j [y-1,x+y-1,z-1])+
      ((if j<x+z-1-v then 1 else 0)+(if j<v then 1 else 0)) := by
  rw [choice,record,Multiset.count_add,trace_mark]
  simp only [tails,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.not_lt_zero,
    if_false,zero_add,add_zero]
  omega

theorem choice_distinct (n x y z : ℕ) (d : u<v) (t : v<(x+z+1)/2) :
    choice (cells n) x y z u≠choice (cells n) x y z v := by
  intro e
  have q := choice_mark n x y z u u
  rw [e,choice_mark,if_pos d,if_neg (lt_irrefl _),
    if_pos (show u<x+z-1-v by omega),if_pos (show u<x+z-1-u by omega)] at q
  omega

def family (n x y z : ℕ) :=
  (Finset.range ((x+z+1)/2)).image (choice (cells n) x y z)

theorem family_size (n x y z : ℕ) : (family n x y z).card=(x+z+1)/2 := by
  rw [family,card_image_of_injOn,card_range]
  intro u b v c e
  have b := mem_range.mp b
  have c := mem_range.mp c
  rcases lt_trichotomy u v with d|d|d
  · exact (choice_distinct n x y z d c e).elim
  · exact d
  exact (choice_distinct n x y z d b e.symm).elim

theorem family_in (r : Shores.Five.Valid x y z) (a : n=total x y z)
    (m : T ∈ family n x y z) :
    AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z) T := by
  obtain ⟨v,d,rfl⟩ := mem_image.mp m
  have b : 1≤n := by
    unfold Shores.Five.Valid at r
    unfold total at a
    omega
  exact choice_present r (mem_range.mp d) (congrArg degree a) (Shores.Five.area b).symm

theorem two_tables (l : 1≤k) (b : Conflict k Z) :
    ∃ L : Finset (Multiset ℕ), 2≤L.card ∧ ∀ T ∈ L, AmbiguousRecord k Z T := by
  obtain ⟨x,y,z,v,rfl,rfl⟩ := (conflict_iff l).mp b
  have g := v
  unfold Shores.Five.Valid at g
  have pos : 1≤total x y z := by unfold total;omega
  rw [Shores.Five.area pos]
  exact ⟨family (total x y z) x y z,by rw [family_size];omega,
    fun _ e => family_in v rfl e⟩

end Forests
end Hex.Honey
