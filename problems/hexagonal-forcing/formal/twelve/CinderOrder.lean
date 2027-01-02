import CinderAtlas

/-! Sharp necessary threshold for two or three groupings at any positive order when only the excess is available. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

variable {F : World} {Z : Multiset ℕ} {S T U : Multiset (Multiset ℕ)}

theorem two_bound (s : Listing n Z S) (t : Listing n Z T) (e : S≠T) : 7≤n := by
  obtain ⟨x,y,z,p,rfl,rfl⟩ := s
  obtain ⟨i,j,w,q,h,rfl⟩ := t
  have r := selection p q rfl h
  have a : z≠w := mt (same_pick p q rfl h).mpr e
  unfold Fits at p
  unfold Picks at r
  omega

theorem three_bound (s : Listing n Z S) (t : Listing n Z T) (u : Listing n Z U)
    (e : S≠T) (f : S≠U) (g : T≠U) : 11≤n := by
  obtain ⟨x,y,z,p,rfl,rfl⟩ := s
  obtain ⟨i,j,w,q,h,rfl⟩ := t
  obtain ⟨a,b,v,l,r,rfl⟩ := u
  have m := selection p q rfl h
  have o := selection p l rfl r
  have az : z≠w := mt (same_pick p q rfl h).mpr e
  have bz : z≠v := mt (same_pick p l rfl r).mpr f
  have cz : w≠v := mt (same_pick q l rfl (h.symm.trans r)).mpr g
  unfold Fits at p
  unfold Picks at m o
  omega

theorem differing (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameDelta D E) (e : D.forkSizes≠E.forkSizes) :
    ∃ n Z, k=degree n ∧ Seen D.A Z ∧
      ∀ F : World, Optimal F.A k → SameDelta D F → Listing n Z F.forkSizes := by
  by_cases v : 3≤k
  · have w := g.dull a b v v e
    obtain ⟨n,o,r,Z,u⟩ := observed_form v a w
    exact ⟨n,Z,o,u,fun _ f h => compatible v w r u h f⟩
  apply False.elim
  apply e
  rw [World.forkSizes,World.forkSizes,(D.low_forks a d (by omega)).1,(E.low_forks b d (by omega)).1]
  rfl

theorem two_orders (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameDelta D E) (e : D.forkSizes≠E.forkSizes) : 30≤k ∧ k%4=2 := by
  obtain ⟨n,Z,o,_,u⟩ := differing d a b g e
  have := two_bound (u D a ⟨rfl,fun _ => rfl⟩) (u E b g) e
  unfold degree at o
  omega

theorem three_orders (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k) (f : Optimal F.A k)
    (g : SameDelta D E) (h : SameDelta D F)
    (i : D.forkSizes≠E.forkSizes) (j : D.forkSizes≠F.forkSizes)
    (l : E.forkSizes≠F.forkSizes) : 46≤k ∧ k%4=2 := by
  obtain ⟨n,Z,o,_,u⟩ := differing d a b g i
  have := three_bound (u D a ⟨rfl,fun _ => rfl⟩) (u E b g) (u F f h) i j l
  unfold degree at o
  omega

end Shores.Five
end Hex.Honey
