import Wings
import LeafCases

/-! A two-terminal region has a unique body in the contact frame. -/
namespace Hex.Honey
open Finset
namespace Grow

def twig : List Pt := [(0,0),(-1,0),(0,-1)]
def branch2 : Stock := [twig]

theorem last_rays (u : I)
    (m : ¬(dir u=(1,0) ∨ Adj (dir u) (1,0)))
    (n : ¬(dir u=(0,1) ∨ Adj (dir u) (0,1))) : dir u ∈ twig := by
  revert u
  decide +kernel
end Grow

namespace World
open Grow
open scoped Classical
variable (D : World) {k : ℕ} {i : D.Area} {t : D.Gate}

theorem two_leaf (hk : 3 ≤ k) (a : Optimal D.A k)
    (q : (D.figures i).q=2) : D.BranchList i t branch2 := by
  have h := D.optimal_compact hk a i
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z :=
    (D.sector i).area
  have b := (D.clip_card h).2
  intro F r
  have p : i.val={F.f 0} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show F.f 0 ∈ i.val from r.pos))
    (by rw [card_singleton];omega)).symm
  refine ⟨twig,by simp [branch2],eq_of_subset_of_card_le ?_ ?_⟩
  · intro x m
    by_cases y : x=F.f 0
    · exact y.symm ▸ mem_image_of_mem _ (List.mem_toFinset.mpr (show (0:Pt) ∈ twig by decide))
    have v : x ∈ D.eyes i :=
      (mem_union.mp (mem_sdiff.mp m).1).resolve_left (by simpa only [p,mem_singleton] using y)
    obtain ⟨u,_,l⟩ := (D.sector i).in_visible.mp v
    obtain ⟨_,w,g,d⟩ := in_contact.mp l
    have f : w=F.f 0 := mem_singleton.mp (p ▸ g)
    rw [f] at d
    obtain ⟨j,o⟩ := F.back d.symm
    rw [zero_add] at o
    have non (v : Pt) (l : F.f v ∈ D.room t.val) : ¬(dir j=v ∨ Adj (dir j) v) := by
      intro e
      apply D.body_free h r x (mem_sdiff.mpr ⟨m,fun u => y (mem_singleton.mp u)⟩) _ l
      rw [o]
      exact e.imp (congrArg F.f) F.adj
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (last_rays j (non _ r.left) (non _ r.right)),o.symm⟩
  rw [D.body_count h r.link,card_image_of_injective _ F.inj,
    show twig.toFinset.card=3 by decide +kernel]
  omega
end World
end Hex.Honey