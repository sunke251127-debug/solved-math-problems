import NonaBody

/-! In a nine with a three-way contact the other end of the
central cell is the opposite pair. The frame needs only nine cells. -/
namespace Hex.Honey.Grow

def rearThree : List Pt := [(0,0),(-1,0),(0,-1)]
def Triple.crown (R : Triple) : List Pt := rearThree ++ R.room

theorem rear_nbr (b : I) :
    (0:Pt)+dir b ∈ rearThree ∨
    ((0:Pt)+dir b=(1,0) ∨ Adj ((0:Pt)+dir b) (1,0)) ∨
    ((0:Pt)+dir b=(0,1) ∨ Adj ((0:Pt)+dir b) (0,1)) := by
  revert b
  decide +kernel

end Hex.Honey.Grow

namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u : D.Gate} {k : ℕ}

variable {F G : Chart (D.hue t.val)}
noncomputable def crownAt (r : D.Area) (t : D.Gate) :=
  D.branchBody r t ∪ D.room t.val

theorem show_at_triple {s : Seat} (q : (D.sector i).Compact)
    (g : D.Dock i t G) (e : G.f=F.f ∘ s.pose.map) : D.Display i t F s := by
  have hc : G.f 0=F.f s.1 := by rw [e,Function.comp_apply,Seat.home]
  have k : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  refine ⟨?_,?_⟩
  · rw [← hc]
    exact (D.sector i).tag_eq.mpr ⟨g.pos,g.tag⟩
  rw [D.front_pair q g,e,← k,map_list,image_image]

structure SmallCrown (r : D.Area) (t : D.Gate) (k : ℕ) : Prop where
  large : 3≤k
  best : Optimal D.A k
  main : (D.figures r).q=2
  linked : t ∈ D.joint r
  arity : D.numRegion t=3

theorem NineStar.small_crown {D : World} {r : D.Area} {t : D.Gate}
    (h : D.NineStar r t) : D.SmallCrown r t 9 :=
  ⟨by decide,h.best,h.main,h.linked,h.arity⟩

namespace SmallCrown
variable {D} (x : D.SmallCrown r t k)
include x

theorem center_cell (b : D.Dock r t F) : r.val={F.f 0} := by
  have a := D.region_list x.large x.best.2.2.1 x.best.2.2.2 r
  have e : r.val.card=(D.figures r).x+(D.figures r).y+(D.figures r).z := (D.sector r).area
  have := x.main
  unfold Region.listed at a
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr b.pos)
    (by rw [card_singleton];omega)).symm

theorem rear (b : D.Dock r t F) : D.branchBody r t=rearThree.toFinset.image F.f := by
  have c := D.optimal_compact x.large x.best r
  apply eq_of_subset_of_card_le
  · intro p m
    by_cases e : p=F.f 0
    · exact mem_image.mpr ⟨0,List.mem_toFinset.mpr (by decide),e.symm⟩
    have f := D.body_free c b p (mem_sdiff.mpr ⟨m,fun u => e (mem_singleton.mp u)⟩)
    have j : p ∉ r.val := by rw [x.center_cell b,mem_singleton];exact e
    obtain ⟨u,_,y⟩ := (D.sector r).in_visible.mp ((mem_union.mp (mem_sdiff.mp m).1).resolve_left j)
    obtain ⟨_,q,d,a⟩ := in_contact.mp y
    have z : q=F.f 0 := mem_singleton.mp (x.center_cell b ▸ d)
    subst q
    obtain ⟨k,rfl⟩ := F.back a.symm
    rcases rear_nbr k with w|w|w
    · exact mem_image_of_mem _ (List.mem_toFinset.mpr w)
    · exact (f _ b.left (w.imp (congrArg F.f) F.adj)).elim
    exact (f _ b.right (w.imp (congrArg F.f) F.adj)).elim
  rw [D.body_count c b.link,(D.clip_counts x.large x.best r).1 x.main,
    card_image_of_injective _ F.inj]
  decide

theorem crown_size :
    D.crownAt r t ⊆ D.A ∧ (D.crownAt r t).card=9 := by
  have h := D.trim_optimal x.large x.best t
  have m : Disjoint (D.branchBody r t) (D.room t.val) :=
    disjoint_left.mpr (fun _ a => D.body_off a)
  refine ⟨union_subset (sdiff_subset.trans (D.clip_card (h.small r)).1) (D.room_sub t.val),?_⟩
  rw [crownAt,card_union_of_disjoint m,D.body_count (h.small r) (D.at_joint.mp x.linked).1,
    (D.clip_counts x.large x.best r).1 x.main,h.size,x.arity]

theorem gets_crown {R : Triple} (b : D.Dock r t F)
    (e : D.room t.val=R.room.toFinset.image F.f) :
    D.crownAt r t=R.crown.toFinset.image F.f := by
  rw [Triple.crown,List.toFinset_append,image_union,crownAt,x.rear b,e]

end SmallCrown

namespace NineArm
variable {D} (w : D.NineArm t i)
include w

theorem across (n : i≠r) (m : t ∈ D.split.neighbors r) :
    Apart (D.crownAt r t \ (D.sector i).sight t) w.body := by
  apply ((w.far n m).symm.add w.back).symm.sub
  intro p a
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  exact mem_union.mpr ((mem_union.mp b).imp_right fun d => mem_sdiff.mpr ⟨d,c⟩)

theorem clear (n : i≠r) (m : t ∈ D.split.neighbors r) :
    Disjoint (D.crownAt r t) w.body :=
  disjoint_union_left.mpr ⟨(w.far n m).disj,w.outside.symm⟩

theorem placed {c : Bool} {K : Chart c} {A : List Pt} {s : Seat} (hk : 3≤k) (a : Optimal D.A k)
    (n : i≠r) (b : t ∈ D.split.neighbors r) (c : D.crownAt r t=A.toFinset.image K.f)
    (g : D.Dock i t G) (e : G.f=K.f ∘ s.pose.map) :
    ∃ X ∈ branchW, w.body=(turned s X).toFinset.image K.f ∧
      Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
  obtain ⟨X,m,r⟩ := w.at_hub hk a G g
  have y : w.body=(turned s X).toFinset.image K.f := by
    rw [r,e,turned,map_list,image_image]
  have k : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have h : (D.sector i).sight t=(Seat.cap s).toFinset.image K.f := by
    rw [D.front_pair (D.optimal_compact hk a i) g,e,← k,map_list,image_image]
  refine ⟨X,m,y,?_⟩
  apply Apart.back K
  rw [image_sdiff _ _ K.inj,← c,← h,← y]
  exact w.across n b

end NineArm
end Hex.Honey.World
