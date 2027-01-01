import GroveProfile
import RosettePatch

/-! All ambiguous pairs have five occupied arms. The positive entries of the center row are pairwise distinct. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
open Grow.Rosette

theorem Core.not_two (p : Core D r k) (v : Shores.Five.Valid x y z)
    (e : line D r=stem x y z) (t u : D.Gate) :
    ∃ s ∈ D.joint r, s≠t ∧ s≠u := by
  by_contra! h
  have two (m : ℕ) (d : m ∈ line D r) (a : m≠0) :
      m=D.breadth t r ∨ m=D.breadth u r := by
    obtain ⟨j,b,rfl⟩ := Multiset.mem_map.mp d
    have y := D.positive_joint p.lo p.opt (show j ∈ D.split.neighbors r from b) a
    by_cases q : j=t
    · exact Or.inl (congrArg (fun w => D.breadth w r) q)
    exact Or.inr (congrArg (fun w => D.breadth w r) (h j y q))
  unfold Shores.Five.Valid at v
  rw [show line D r=stem x y z from e] at two
  have w := two (times (x+y)) (by simp [stem,middle]) (by unfold times;omega)
  have q := two (times (x+z)) (by simp [stem,middle]) (by unfold times;omega)
  have r := two (times (x+y+z)) (by simp [stem,middle]) (by unfold times;omega)
  unfold times at w q r
  omega

theorem Core.canonical (p : Core D r k) (v : Shores.Five.Valid x y z)
    (e : line D r=stem x y z) :
    ∃ c, ∃ F : Chart c,
      D.centerPatch r=kernelCells.image F.f ∧ starter.image F.f ⊆ D.A := by
  obtain ⟨t,u,n,z⟩ := card_eq_two.mp p.four.rank
  obtain ⟨s,f,i,j⟩ := p.not_two v e t u
  obtain ⟨c,F,r⟩ := D.find_frame p.lo p.opt p.four z n f i j
  exact ⟨c,F,D.frame_exact p.lo p.opt p.four z n f i j r⟩

end Forests
end Hex.Honey
