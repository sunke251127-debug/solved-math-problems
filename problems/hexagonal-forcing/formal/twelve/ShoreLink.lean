import ShoreEdge

/-! A terminal side induces a connected union of cells. Deleting its unique outside contact recovers the entire component. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {U : Finset D.Gate} {V : Finset D.Area} {x y : Pt}

theorem shore_link (c : D.IsCut i t U V) : Meets (D.sectionCells U V) := by
  intro P step x m a y n
  have s := D.shore_sub U V
  have w : ∃ z ∈ D.room t.val, P z := by
    by_contra! g
    obtain ⟨p,b⟩ := (regions D.rest).non i
    have f : Stable D.A (fun u => u ∈ D.sectionCells U V ∧ P u) := by
      rintro u _ v l j ⟨r,q⟩
      have d : v ∈ D.sectionCells U V := by
        by_contra k
        exact g u (D.shore_edge c r l j k).1 q
      exact ⟨d,step _ r _ d j q⟩
    exact disjoint_left.mp (D.shore_off c) b
      (D.flat.linked _ f x (s m) ⟨m,a⟩ p (D.area_sub i b)).1
  obtain ⟨z,r,h⟩ := w
  have all (u) (b : u ∈ D.room t.val) : P u :=
    (D.end_flat (D.gate t)).linked P
      (fun _ v _ d e => step _ (D.shore_ends c v) _ (D.shore_ends c d) e) _ r h _ b
  have f : Stable D.A (fun u => u ∈ D.sectionCells U V → P u) := by
    intro u l v _ j e b
    by_cases d : u ∈ D.sectionCells U V
    · exact step _ d _ b j (e d)
    exact all _ (D.shore_edge c b l j.symm d).1
  exact D.flat.linked _ f x (s m) (fun _ => a) y (s n) n

open Pendants

theorem shore_pin (hk : 3≤k) (a : Optimal D.A k)
    (c : D.IsCut i t U V) (p : x ∈ i.val) (w : y ∈ D.room t.val) (f : Adj x y) :
    BoundaryAt D.A (D.sectionCells U V) x := by
  intro u b v e s r
  obtain ⟨g,d⟩ := D.shore_edge c b e s r
  exact (D.sector i).unique_touch (i:=t) (D.optimal_compact hk a i)
    (in_contact.mpr ⟨d,u,g,s.symm⟩) (in_contact.mpr ⟨p,y,w,f⟩)

theorem shore_component (hk : 3≤k) (a : Optimal D.A k)
    (c : D.IsCut i t U V) (p : x ∈ i.val) (w : y ∈ D.room t.val) (f : Adj x y) :
    component (D.A.erase x) y=D.sectionCells U V := by
  have b := D.shore_pin hk a c p w f
  have s : D.sectionCells U V ⊆ D.A.erase x := by
    intro q m
    refine mem_erase.mpr ⟨?_,D.shore_sub U V m⟩
    rintro rfl
    exact disjoint_left.mp (D.shore_off c) p m
  ext v
  rw [in_component]
  have h := D.shore_ends c w
  refine ⟨fun ⟨_,d⟩ => d (fun u => u ∈ D.sectionCells U V) ?_ h,?_⟩
  · intro q _ z j e r
    by_contra u
    exact (mem_erase.mp j).1 (b _ r _ (mem_erase.mp j).2 e u)
  intro m
  exact ⟨s m,fun P step => fun r => D.shore_link c P
    (fun _ l _ d e => step _ (s l) _ (s d) e) _ h r _ m⟩

end Hex.Honey.World
