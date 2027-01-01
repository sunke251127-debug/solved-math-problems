import RosetteCrown

/-! The core is defined intrinsically by the region and all incident shared terminals. Every cell of the normalized starter belongs to the original board. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat Outpost Rosette
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

variable {s : D.Gate} {c : Bool} {F : Chart c} {x : Print}

noncomputable def centerPatch (r : D.Area) :=
  D.clip r ∪ (D.joint r).biUnion (fun t => D.room t.val)

theorem patch_inside : D.centerPatch r ⊆ D.A :=
  union_subset (D.clip_is_inside _) (biUnion_subset.mpr fun t _ => D.room_sub t.val)

theorem end_exact (hk : 3≤k) (a : Optimal D.A k) (p : D.Portion r t F x)
    (m : (Rosette.gate x).toFinset.card=2*D.numRegion t) :
    D.room t.val=(Rosette.gate x).toFinset.image F.f := by
  exact (eq_of_subset_of_card_le p.room (by rw [card_image_of_injective _ F.inj,m,
    (D.trim_optimal hk a t).size])).symm

theorem endpoints (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (e : D.forks 3={t,u}) (n : t≠u)
    (f : s ∈ D.joint r) (i : s≠t) (j : s≠u) :
    D.joint r={t,u,s} := by
  have l := D.root_near hk a p.pos (show t ∈ D.forks 3 by rw [e];simp)
  have q := D.root_near hk a p.pos (show u ∈ D.forks 3 by rw [e];simp)
  ext v
  rw [mem_insert,mem_insert,mem_singleton]
  constructor
  · intro h
    by_cases u₁ : v=t
    · exact .inl u₁
    by_cases u₂ : v=u
    · exact .inr (.inl u₂)
    exact .inr (.inr (D.spare_unique hk a p e n h f u₁ u₂ i j))
  rintro (rfl|rfl|rfl)
  · exact l
  · exact q
  exact f

theorem frame_exact (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (e : D.forks 3={t,u}) (n : t≠u)
    (f : s ∈ D.joint r) (i : s≠t) (j : s≠u)
    (h : D.OpenFrame r t u s F Rosette.top) :
    D.centerPatch r=kernelCells.image F.f ∧ starter.image F.f ⊆ D.A := by
  have y := D.endpoints hk a p e n f i j
  have x := D.end_exact hk a h.2.2 (by rw [D.pair_away hk a e i j f];exact card_gate.2.2)
  have l := (D.at_fork 3).mp (show t ∈ D.forks 3 by rw [e];simp)
  have q := (D.at_fork 3).mp (show u ∈ D.forks 3 by rw [e];simp)
  have raw : D.centerPatch r=kernelCells.image F.f := by
    rw [centerPatch,y,biUnion_insert,biUnion_insert,singleton_biUnion,
      kernelCells,image_union,image_union,image_union,h.1,x]
    rcases h.2.1 with ⟨v,w⟩|⟨v,w⟩
    · rw [D.end_exact hk a v (by rw [l];exact card_gate.1),
        D.end_exact hk a w (by rw [q];exact card_gate.2.1)]
      ac_rfl
    rw [D.end_exact hk a v (by rw [q];exact card_gate.1),
      D.end_exact hk a w (by rw [l];exact card_gate.2.1)]
    ac_rfl
  refine ⟨raw,?_⟩
  have inside {v : Print} {g : D.Gate} (b : D.Portion r g F v) :
      (wings v).toFinset.image F.f ⊆ D.A := by
    intro d m
    obtain ⟨p,z,rfl⟩ := mem_image.mp m
    exact (b.arms p (List.mem_toFinset.mp z)).1
  rw [starter,image_union,image_union,image_union,← raw]
  rcases h.2.1 with ⟨v,w⟩|⟨v,w⟩ <;>
    exact union_subset (union_subset (union_subset (D.patch_inside)
      (inside v)) (inside w)) (inside h.2.2)

end World
end Hex.Honey
