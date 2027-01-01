import RosetteCover
import OutpostArm

/-! Keep the occupied cells of an eleven-cell stub as well as the geometric separation witness. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat Outpost Rosette
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem clip_is_inside (i : D.Area) : D.clip i ⊆ D.A := by
  refine union_subset (D.area_sub i) ?_
  intro x m
  obtain ⟨t,_,w⟩ := (D.sector i).in_visible.mp m
  exact D.room_sub t.val (mem_filter.mp w).1

def Worn (r : D.Area) (t : D.Gate) (F : Chart (D.hue t.val)) (v : Badge) : Prop :=
  (∀ x ∈ v.hint, D.Inked r t (F.f x)) ∧
  (∀ x ∈ v.room, F.f x ∈ D.room t.val) ∧
  (∀ x ∈ v.arms, F.f x ∈ D.A ∧ D.Paint r t (F.f x))

variable {F : Chart (D.hue t.val)} {K : List Badge} {B X : List Pt}

theorem wear_badge (h : (D.sector r).Compact) (b : D.Dock r t F)
    (s : D.room t.val=B.toFinset.image F.f) (z : K.any (kept (beyond B) X)=true)
    (g : ∀ x ∈ X, F.f x ∈ D.A ∧ D.Inked r t (F.f x)) :
    ∃ S ∈ K, D.Worn r t F S := by
  obtain ⟨v,l,y,w,u⟩ := Rosette.choose z
  refine ⟨v,l,?_,?_,?_⟩
  · intro x d
    rcases List.mem_append.mp (y _ d) with a|a
    · exact D.ink_end h b s a
    exact (g x a).2
  · intro x d
    rw [s]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mp (w x d)).1)
  intro x d
  have c := g _ (u _ d)
  exact ⟨c.1,c.2.1⟩

theorem wear_point (n : i≠r) (m : t ∈ D.split.neighbors i)
    (w : t ∈ D.split.neighbors r) {x : Pt} (h : x ∈ D.branchBody i t) :
    x ∈ D.A ∧ D.Inked r t x :=
  ⟨D.clip_is_inside i (mem_sdiff.mp h).1,D.ink_area n m w h⟩

theorem one_badge (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (d : D.numRegion t=2) (b : D.Dock r t F) :
    ∃ S ∈ Rosette.short, D.Worn r t F S := by
  have m := D.at_area.mpr b.link
  have w := D.at_joint.mpr ⟨b.link,d.ge⟩
  have y := card_erase_of_mem m
  rw [D.area_card,d] at y
  obtain ⟨i,u⟩ := card_pos.mp (show 0<((D.adjacentAreas t).erase r).card by omega)
  obtain ⟨n,x⟩ := mem_erase.mp u
  obtain ⟨L,v,o,G,g,e⟩ := D.shared_layout (D.trim_optimal hk a t) d n (D.at_area.mp x) b
  obtain ⟨S,j,z,f⟩ := D.stub_arm hk a p w o n g e
  refine D.wear_badge (D.optimal_compact hk a r) b o (Rosette.one v j z) ?_
  exact fun q h => D.wear_point n g.link b.link (f _ h)

theorem two_badge (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (m : t ∈ D.forks 3) (b : D.Dock r t F) :
    ∃ S ∈ Rosette.long, D.Worn r t F S := by
  have w := D.root_near hk a p.pos m
  obtain ⟨i,j,ni,nj,n,mi,mj,xi,xj⟩ := D.elbow_pair hk a p.pos m
  obtain ⟨R,d,y,⟨G,g,e⟩,K,c,o⟩ := D.tripod_layout germSteps (D.trim_optimal hk a t)
    ((D.at_fork 3).mp m) b ni nj n mi mj xi xj
  obtain ⟨S,l,z,f⟩ := D.stub_arm hk a p w y ni g e
  obtain ⟨T,h,v,r⟩ := D.stub_arm hk a p w y nj c o
  have u : Outpost.apart (S.map R.west.pose.map) (T.map R.east.pose.map)=true :=
    List.all_eq_true.mpr fun _ t => List.all_eq_true.mpr fun _ q =>
      skip_by_chart (G:=F) (D.body_separated n mi mj _ (f _ t) _ (r _ q))
  refine D.wear_badge (D.optimal_compact hk a _) b y (Rosette.two d l h z v u) ?_
  intro q test
  rcases List.mem_append.mp test with m|m
  · exact D.wear_point ni g.link b.link (f _ m)
  exact D.wear_point nj c.link b.link (r _ m)

end World
end Hex.Honey
