import TrineStock
import TernaryGate
import Obstruction

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow Seat
variable {F : Chart (D.hue t.val)}

theorem hook_frame (h : D.Trim t) (b : D.Dock r t F)
    {A : Finset Pt} (y : A.image F.f=D.room t.val)
    (n : i≠r) (m : t ∈ D.split.neighbors i) (d : (D.figures i).D=0) :
    ∃ s, Hook A s ∧ ∃ G, D.Dock i t G ∧ G.f=F.f ∘ s.pose.map := by
  obtain ⟨s,c,G,u,e⟩ := D.other_frame h m F
  have z : G.f 0=F.f s.1 := by rw [e,Function.comp_apply,Seat.home]
  have x : F.f s.1 ∈ i.val := z ▸ u.pos
  have v : F.f 0 ∈ r.val := b.pos
  have a : s.1 ∉ A := fun g => disjoint_left.mp (D.diff i t) x
    (y ▸ mem_image_of_mem F.f g)
  have p : s.1 ≠ 0 := fun g => n ((regions D.rest).unique_cell x (g.symm ▸ v))
  have q : ¬Adj 0 s.1 := fun g => n ((regions D.rest).unique_adj x v (F.adj g).symm)
  refine ⟨s,⟨c,p,q,a,?_,?_,?_⟩,G,u,e⟩
  · apply image_injective F.inj
    rw [F.image_nbr,y,← z,show (0 : Pt)=(0,0) from rfl,u.pair.two h.slim,image_insert,image_singleton,e,
      Function.comp_apply,Function.comp_apply,Seat.first_ray,Seat.second_ray]
  · intro g
    apply u.no_forward h d
    rw [e,Function.comp_apply,← y]
    exact mem_image_of_mem F.f g
  · intro g
    apply u.swap.no_forward h d
    change G.f (-1,2) ∈ _
    rw [e,Function.comp_apply,← y]
    exact mem_image_of_mem F.f g

theorem tripod_layout (ok : germs.all (trineStep tripods)=true) (h : D.Trim t) (d : D.numRegion t=3) (b : D.Dock r t F)
    (ni : i≠r) (nj : j≠r) (n : i≠j)
    (mi : t ∈ D.split.neighbors i) (mj : t ∈ D.split.neighbors j)
    (x : (D.figures i).D=0) (u : (D.figures j).D=0) :
    ∃ R ∈ tripods, D.room t.val=R.room.toFinset.image F.f ∧
      (∃ G, D.Dock i t G ∧ G.f=F.f ∘ R.west.pose.map) ∧
      (∃ G, D.Dock j t G ∧ G.f=F.f ∘ R.east.pose.map) := by
  let A := (D.room t.val).image F.inverse.f
  have y : A.image F.f=D.room t.val := F.recover _
  have w : Flat A := flat_iff_holeFree.mpr
    (F.inverse.hex (flat_iff_holeFree.mp (D.end_flat (D.gate t))))
  have f : A.card=6 := by
    unfold A
    rw [card_image_of_injective _ F.inverse.inj,h.size,d]
  have v : Balanced A := (F.balanced_image _).mp (y.symm ▸ D.end_balanced (D.gate t))
  have a : 0 ∉ A := fun g => disjoint_left.mp (D.diff r t) b.pos (y ▸ mem_image_of_mem F.f g)
  have first : nbr 0 ∩ A=basePair.toFinset := by
    apply image_injective F.inj
    rw [F.image_nbr,y,show (0 : Pt)=(0,0) from rfl,b.pair.two h.slim]
    simp only [basePair,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,image_singleton]
  obtain ⟨s,l,G,g,e⟩ := D.hook_frame h b y ni mi x
  obtain ⟨p,q,K,c,o⟩ := D.hook_frame h b y nj mj u
  have z : G.f 0=F.f s.1 := by rw [e,Function.comp_apply,Seat.home]
  have z' : K.f 0=F.f p.1 := by rw [o,Function.comp_apply,Seat.home]
  have t₁ : F.f s.1 ∈ i.val := z ▸ g.pos
  have t₂ : F.f p.1 ∈ j.val := z' ▸ c.pos
  have n₁ : s.1 ≠ p.1 := fun k => n ((regions D.rest).unique_cell t₁ (k.symm ▸ t₂))
  have n₂ : ¬Adj s.1 p.1 := fun k => n ((regions D.rest).unique_adj t₁ t₂ (F.adj k))
  obtain ⟨R,m,y',rfl',rfl''⟩ := trine_complete germs_all ok w f a first v l q n₁ n₂
  rw [y'] at y
  subst s p
  exact ⟨R,m,y.symm,⟨G,g,e⟩,⟨K,c,o⟩⟩

end Hex.Honey.World
