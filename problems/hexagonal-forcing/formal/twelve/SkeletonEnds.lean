import SkeletonCuts

/-! Bijection of shared terminals and counts of private terminals at each region. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


namespace Iso
variable {s : Iso D E} {U : Finset D.Gate} {V : Finset D.Area}

theorem end_total (hk : 3≤k) (a : Optimal D.A k) : Fintype.card D.Gate=2*k := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  exact (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1

theorem gates (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k) (hn : 3≤n)
    (b : Optimal E.A n) : ∃ g : D.Gate → E.Gate,
    (∀ t ∈ both D, s.Along t (g t)) ∧
    Set.InjOn g (both D) ∧ (both D).image g=both E := by
  haveI : Nonempty E.Gate := Fintype.card_pos_iff.mp (by rw [end_total hn b];omega)
  choose! g y l using fun t => s.match_gate (t:=t) hk a hn b
  refine ⟨g,l,?_,?_⟩
  · intro t p v q e
    have h : s.Along v (g t) := e.symm ▸ l v q
    exact (l t p).flip.unique h.flip hn b (y t p)
  apply Subset.antisymm
  · intro u m
    obtain ⟨t,k,rfl⟩ := mem_image.mp m
    exact y t k
  intro u m
  obtain ⟨t,p,e⟩ := s.inverse.match_gate hn b hk a m
  exact mem_image.mpr ⟨t,p,(l t p).unique e.flip hk a p⟩

theorem joint_at (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    D.joint i = (both D).filter (fun t => i ∈ D.adjacentAreas t) := by
  ext t
  rw [mem_filter,shared_iff hk a,D.at_area,D.at_joint,and_comm]

theorem degrees (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (i : D.Area) :
    (D.joint i).card=(E.joint (s.f i)).card := by
  obtain ⟨g,r,v,y⟩ := s.gates hk a hn b
  rw [joint_at hk a,joint_at hn b,← y,filter_image,
    card_image_of_injOn (v.mono (by exact filter_subset _ _))]
  exact congrArg card (filter_congr (fun t p => r t p i))

theorem private_count (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (i : D.Area) :
    (D.figures i).q-(D.joint i).card =
      (E.figures (s.f i)).q-(E.joint (s.f i)).card := by
  rw [← (labels D hk a i).2.1,← (labels E hn b (s.f i)).2.1,
    s.cells,s.degrees hk a hn b]

end Iso

end Skeleton

end Hex.Honey.Books
