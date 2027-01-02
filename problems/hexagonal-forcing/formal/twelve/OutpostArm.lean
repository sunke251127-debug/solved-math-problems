import OutpostMenu
import OutpostPaint

/-! Every remote stub in a terminal chart satisfies the same clearance tests as the finite list. The same tests work for both colour classes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
open Outpost
variable {F G : Chart (D.hue t.val)} {B U V : List Pt} {s : Seat}

theorem stub_arm (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (w : t ∈ D.joint r) (e : D.room t.val=B.toFinset.image F.f)
    (n : i≠r) (g : D.Dock i t G) (f : G.f=F.f ∘ s.pose.map) :
    ∃ L ∈ stubs, fence (L.map s.pose.map) B s=true ∧
      ∀ x ∈ L.map s.pose.map, F.f x ∈ D.branchBody i t := by
  obtain ⟨L,b,h⟩ := D.model_piece hk a (D.four_remote hk a p w n g.link) g
  have v (x) (m : x ∈ L.map s.pose.map) : F.f x ∈ D.branchBody i t := by
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp m
    rw [f] at h
    exact h _ q
  refine ⟨L,b,List.all_eq_true.mpr ?_,v⟩
  intro x m
  split
  · rfl
  next u =>
    have j : F.f x ∈ D.branchBody i t \ {G.f 0} := by
      rw [f,Function.comp_apply,Seat.home]
      exact mem_sdiff.mpr ⟨v x m,by rw [mem_singleton];exact F.ne u⟩
    refine List.all_eq_true.mpr fun y l => skip_by_chart (G:=F)
      (D.body_free (D.optimal_compact hk a i) g _ j _ ?_)
    exact e.symm ▸ mem_image_of_mem _ (List.mem_toFinset.mpr l)

theorem twin_marks (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (d : D.numRegion t=2) (b : D.Dock r t F) :
    ∃ S ∈ twins, ∀ x ∈ S, D.Inked r t (F.f x) := by
  have m := D.at_area.mpr b.link
  have w := D.at_joint.mpr ⟨b.link,d.ge⟩
  have y := card_erase_of_mem m
  rw [D.area_card,d] at y
  obtain ⟨i,u⟩ := card_pos.mp (show 0<((D.adjacentAreas t).erase r).card by omega)
  obtain ⟨n,x⟩ := mem_erase.mp u
  obtain ⟨L,v,o,G,g,e⟩ := D.shared_layout (D.trim_optimal hk a t) d n (D.at_area.mp x) b
  obtain ⟨S,j,z,f⟩ := D.stub_arm hk a p w o n g e
  refine hit_kept (binary v j z) ?_
  intro q l
  rcases List.mem_append.mp l with h|h
  · exact D.ink_end (D.optimal_compact hk a r) b o h
  exact D.ink_area n g.link b.link (f _ h)

theorem triple_marks (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (m : t ∈ D.forks 3) (b : D.Dock r t F) :
    ∃ S ∈ threes, ∀ x ∈ S, D.Inked r t (F.f x) := by
  have w := D.root_near hk a p.pos m
  obtain ⟨i,j,ni,nj,n,mi,mj,xi,xj⟩ := D.elbow_pair hk a p.pos m
  obtain ⟨R,d,y,⟨G,g,e⟩,K,c,o⟩ := D.tripod_layout germSteps (D.trim_optimal hk a t)
    ((D.at_fork 3).mp m) b ni nj n mi mj xi xj
  obtain ⟨S,l,z,f⟩ := D.stub_arm hk a p w y ni g e
  obtain ⟨T,h,v,r⟩ := D.stub_arm hk a p w y nj c o
  have u : Outpost.apart (S.map R.west.pose.map) (T.map R.east.pose.map)=true :=
    List.all_eq_true.mpr fun _ t => List.all_eq_true.mpr fun _ q =>
      skip_by_chart (G:=F) (D.body_separated n mi mj _ (f _ t) _ (r _ q))
  refine hit_kept (ternary d l h z v u) ?_
  intro q test
  simp only [List.mem_append] at test
  rcases test with (test|test)|test
  · exact D.ink_end (D.optimal_compact hk a _) b y test
  · exact D.ink_area ni g.link b.link (f _ test)
  exact D.ink_area nj c.link b.link (r _ test)

end World
end Hex.Honey
