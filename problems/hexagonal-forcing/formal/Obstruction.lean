import Dock

/-! A zero-defect region is not compatible with an inward extension.
If the pair does not lie in a triangle, at least one of its cells
has terminal degree one. -/
namespace Hex.Honey.World.Dock
open Finset
open scoped Classical
variable {D : World} {i j : D.Area} {t : D.Gate} {F : Chart (D.hue t.val)}
    (A : D.Dock i t F)
include A

theorem excluded (h : D.Trim t) {x y z : Pt} (a : ¬ Adj (0,0) x)
    (u : x=y ∨ Adj x y) (n : y ≠ (0,0))
    (b : F.f y ∈ D.room t.val ∪ D.rest) (m : F.f z ∈ D.room t.val) (w : Adj y z) :
    F.f x ∉ D.seen i :=
  D.blocks_sight (h.small i) A.pos A.pair.touch
    (u.imp (congrArg F.f) F.adj) (F.no_adj a) b (F.ne n) (degree_pos.mpr ⟨_,m,F.adj w⟩)

theorem avoids (h : D.Trim t) {x y : Pt} (a : ¬ Adj (0,0) x) (u : x=y ∨ Adj x y)
    (p : i ≠ j) (s : t ∈ D.split.neighbors j) (m : F.f y ∈ D.seen j) :
    F.f x ∉ D.seen i := by
  intro b
  exact D.no_link (h.small i) b (D.sight_at (h.small i) A.pos A.pair.touch b (F.no_adj a))
    A.link (.inr ⟨j,p,s,fun _ v => D.seen_site m v⟩) (u.imp (congrArg F.f) F.adj)

theorem halo_block (h : D.Trim t) (m : F.f (2,0) ∈ D.room t.val ∪ D.rest) :
    F.f (2,0) ∉ swell (D.bare i) := by
  intro b
  have l : F.f (2,0) ∈ i.val → False := fun u => F.ne (by decide +kernel : (2,0) ≠ ((0,0):Pt))
    ((D.sector i).unique_touch (h.small i) (i:=t)
      (in_contact.mpr ⟨u,_,A.left,F.adj (by decide +kernel)⟩)
      ((D.sector i).tag_eq.mpr ⟨A.pos,A.tag⟩))
  rcases in_swell.mp b with r|⟨x,r,y⟩
  · exact l ((D.sector i).csub r)
  rcases mem_union.mp m with m|m
  · exact (D.sector i).core_far (h.small i) r (i:=t) m y
  obtain ⟨u,g⟩ := zone_here m
  have e : i=u := (regions D.rest).unique_adj ((D.sector i).csub r) g y
  subst u
  exact l g

theorem no_forward (h : D.Trim t) (d : (D.figures i).D=0) :
    F.f (2,-1) ∉ D.room t.val := by
  intro v
  have y := A.pair.forward h.slim v
  have e : F.f (3,-1) ∉ D.seen i := A.excluded h (by decide +kernel)
    (.inr (by decide +kernel)) (by decide +kernel)
    (mem_union_left D.rest v) A.left (by decide +kernel)
  rcases (A.window h d).forced (fun m => e (mem_union_left _ m)) with b|b
  · exact A.excluded h (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel)
      y v (by decide +kernel) b
  · exact A.excluded h (by decide +kernel) (.inl rfl) (by decide +kernel)
      y v (by decide +kernel) b

theorem leaf (h : D.Trim t) (d : (D.figures i).D=0) (n : F.f (1,1) ∉ D.room t.val) :
    nbr (F.f (1,0)) ∩ D.room t.val={F.f (0,1)} ∨
    nbr (F.f (0,1)) ∩ D.room t.val={F.f (1,0)} := by
  by_cases m : F.f (2,0) ∈ D.room t.val
  · have r := D.end_runs (D.gate t) D.rest_sub (D.room_sep.mono_right (D.terminals.suball t))
    have l : F.f (0,2) ∉ D.room t.val := fun w => A.pair.both h.slim r m w n
    exact .inr (A.swap.pair.tip h.slim (A.swap.no_forward h d) l n)
  exact .inl (A.pair.tip h.slim (A.no_forward h d) m n)

theorem reach (h : D.Trim t) (d : (D.figures i).D=0)
    (m : F.f (2,0) ∈ D.rest) :
    F.f (1,-2) ∈ D.seen i ∨ F.f (2,-2) ∈ D.seen i := by
  have e : F.f (3,-1) ∉ D.seen i := A.excluded h (by decide +kernel)
    (.inr (by decide +kernel)) (by decide +kernel)
    (mem_union_right _ m) A.left (by decide +kernel)
  exact (A.window h d).forced fun u => e (mem_union_left _ u)

theorem break_side (h : D.Trim t) (d : (D.figures i).D=0)
    (m : F.f (2,0) ∈ D.room t.val) (n : F.f (3,-1) ∈ D.room t.val) :
    F.f (0,-1) ∉ D.bare i := by
  have z := A.pair.beyond h.slim n m
  apply (A.window h d).side_clear (A.halo_block h (mem_union_left _ m))
  · exact A.excluded h (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel)
      z n (by decide +kernel)
  · exact A.excluded h (by decide +kernel) (.inl rfl) (by decide +kernel) z n (by decide +kernel)
  · exact A.excluded h (by decide +kernel) (.inl rfl) (by decide +kernel)
      (mem_union_left _ n) m (by decide +kernel)
end Hex.Honey.World.Dock
