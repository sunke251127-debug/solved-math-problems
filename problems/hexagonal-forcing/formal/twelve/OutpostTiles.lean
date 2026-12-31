import OutpostHub

/-! Two rooted eleven-cell pieces suffice for every arm seen from a shared port of the four-port center. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000


namespace Grow.Outpost

def cap0 : List Pt := [
  (-2,0),(-2,1),(-1,-2),(-1,0),(0,-3),(0,-2),(0,-1),(0,0),(1,-2),(2,-3),(2,-2)]
def cap1 : List Pt := [
  (-3,0),(-3,2),(-2,-1),(-2,0),(-2,1),(-2,2),(-1,0),(0,-2),(0,-1),(0,0),(1,-2)]
def stubs : Stock := [cap0,cap1]

theorem in_model : ∀ x ∈ cap0, postA.pose.map x ∈ hubCells ∧ postA.pose.map x ∉ Seat.cap postA := by
  have h : cap0.all (fun x => decide (postA.pose.map x ∈ hubCells ∧
      postA.pose.map x ∉ Seat.cap postA))=true := by decide +kernel
  exact fun x w => of_decide_eq_true (List.all_eq_true.mp h x w)

theorem in_mirror :
    ∀ x ∈ cap1, postA.pose.map (x.2,x.1) ∈ hubCells ∧ postA.pose.map (x.2,x.1) ∉ Seat.cap postA := by
  have h : cap1.all (fun x => decide (postA.pose.map (x.2,x.1) ∈ hubCells ∧
      postA.pose.map (x.2,x.1) ∉ Seat.cap postA))=true := by decide +kernel
  exact fun x w => of_decide_eq_true (List.all_eq_true.mp h x w)

end Grow.Outpost
namespace World
open Grow Outpost
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {F G : Chart (D.hue t.val)}

theorem same_door (h : (D.sector i).Compact) (a : D.Dock i t F) (b : D.Dock i t G) :
    F.f=G.f ∨ F.swap.f=G.f := by
  have x := (D.sector i).unique_touch h ((D.sector i).tag_eq.mpr ⟨a.pos,a.tag⟩)
    ((D.sector i).tag_eq.mpr ⟨b.pos,b.tag⟩)
  have v := (a.two_cells h).trans (b.two_cells h).symm
  have y : F.f (1,0)=G.f (1,0) ∨ F.f (1,0)=G.f (0,1) := by
    have f : F.f (1,0) ∈ ({G.f (1,0),G.f (0,1)} : Finset Pt) := v ▸ mem_insert_self ..
    simpa using f
  have z : F.f (0,1)=G.f (1,0) ∨ F.f (0,1)=G.f (0,1) := by
    have f : F.f (0,1) ∈ ({G.f (1,0),G.f (0,1)} : Finset Pt) := by rw [← v];simp
    simpa using f
  have n := F.ne (show ((1,0) : Pt) ≠ (0,1) by decide)
  rcases y with y|y
  · exact .inl (F.three G x y (z.resolve_left (fun e => n (y.trans e.symm))))
  exact .inr (F.swap.three G x (z.resolve_right (fun e => n (y.trans e.symm))) y)

theorem model_piece (hk : 3≤k) (a : Optimal D.A k) (p : i ∈ D.hubs) (b : D.Dock i t F) :
    ∃ L ∈ stubs, ∀ x ∈ L, F.f x ∈ D.branchBody i t := by
  obtain ⟨_,B,y,v⟩ := D.opposing_dock hk a p b.link
  have h := D.optimal_compact hk a i
  obtain ⟨G,g,e⟩ := D.show_dock h b.link v
  have f (x : Pt) (w : postA.pose.map x ∈ hubCells ∧ postA.pose.map x ∉ Seat.cap postA) :
      G.f x ∈ D.branchBody i t := by
    rw [e,Function.comp_apply,branchBody,y,v.2]
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (List.mem_toFinset.mpr w.1),?_⟩
    intro m
    obtain ⟨u,l,z⟩ := mem_image.mp m
    exact w.2 ((B.inj z) ▸ List.mem_toFinset.mp l)
  rcases D.same_door h b g with d|d
  · refine ⟨cap0,by simp [stubs],fun x m => ?_⟩
    rw [d]
    exact f x (in_model x m)
  refine ⟨cap1,by simp [stubs],fun x m => ?_⟩
  have q := f (x.2,x.1) (in_mirror x m)
  rw [← d] at q
  exact q

end World

end Hex.Honey
