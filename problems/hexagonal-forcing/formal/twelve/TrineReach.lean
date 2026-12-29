import TrineOutside
import Obstruction

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow
variable {F : Chart (D.hue t.val)}

theorem front_fence (h : D.Trim t) (d : (D.figures i).D=0) (g : D.Dock i t F) :
    F.f (1,-2) ∈ D.seen i ∨ F.f (2,-2) ∈ D.seen i ∨ F.f (3,-1) ∈ D.seen i := by
  by_cases b : F.f (3,-1) ∈ D.bare i
  · exact .inr (.inr (mem_union_left _ b))
  exact ((g.window h d).forced b).imp_right Or.inl

theorem back_fence (h : D.Trim t) (d : (D.figures i).D=0) (g : D.Dock i t F)
    (m : F.f (2,0) ∈ D.room t.val ∪ D.rest) (n : F.f (0,2) ∈ D.room t.val ∪ D.rest) :
    ∃ p ∈ forkBack, F.f p ∈ D.seen i := by
  by_contra! no
  rcases (g.window h d).back with v|v
  · exact (g.swap.window h d).side_clear (g.swap.halo_block h n)
      (no (-2,2) (by decide +kernel)) (no (-2,3) (by decide +kernel))
      (no (-1,3) (by decide +kernel)) v
  exact (g.window h d).side_clear (g.halo_block h m)
    (no (2,-2) (by decide +kernel)) (no (3,-2) (by decide +kernel))
    (no (3,-1) (by decide +kernel)) v

theorem meets_fence (h : D.Trim t) (d : (D.figures i).D=0) (g : D.Dock i t F)
    {L : List Pt} (b : L=forkRight ∨ L=forkLeft ∨ (L=forkBack ∧
      F.f (2,0) ∈ D.room t.val ∪ D.rest ∧ F.f (0,2) ∈ D.room t.val ∪ D.rest)) :
    ∃ p ∈ L, p≠0 ∧ F.f p ∈ D.branchBody i t := by
  have clean : ∀ l ∈ [forkRight,forkLeft,forkBack], ∀ p ∈ l, p ≠ 0 ∧ ¬Adj (0,0) p :=
    by decide +kernel
  have l : L ∈ [forkRight,forkLeft,forkBack] := by simp only [List.mem_cons,List.not_mem_nil];tauto
  have q : ∃ p ∈ L, F.f p ∈ D.seen i := by
    rcases b with rfl|rfl|⟨rfl,y,z⟩
    · rcases D.front_fence h d g with v|v|v
      · exact ⟨(1,-2),by decide +kernel,v⟩
      · exact ⟨(2,-2),by decide +kernel,v⟩
      exact ⟨(3,-1),by decide +kernel,v⟩
    · rcases D.front_fence h d g.swap with v|v|v
      · exact ⟨(-2,1),by decide +kernel,v⟩
      · exact ⟨(-2,2),by decide +kernel,v⟩
      exact ⟨(-1,3),by decide +kernel,v⟩
    exact D.back_fence h d g y z
  obtain ⟨p,m,z⟩ := q
  exact ⟨p,m,(clean _ l p m).1,D.dock_remote h g z (clean _ l p m).2⟩

theorem occupies_fence (h : D.Trim t) (d : (D.figures i).D=0) (a : D.Dock r t F)
    (n : i≠r) (v : i≠j)
    {B : List Pt} {s u : Seat} {G K : Chart (D.hue t.val)}
    (room : D.room t.val=B.toFinset.image F.f)
    (g : D.Dock i t G) (e : G.f=F.f ∘ s.pose.map)
    (c : D.Dock j t K) (w : K.f=F.f ∘ u.pose.map) :
    ∀ L ∈ fences B s u, ∃ p ∈ L, F.f p ∈ D.branchBody i t := by
  have hm (x) (z : x ∈ u.1::(0,0)::B) : F.f x ∈ D.room t.val ∪ D.rest := by
    simp only [List.mem_cons] at z
    rcases z with rfl|rfl|z
    · exact mem_union_right _ (D.through_seat c w).2
    · exact mem_union_right _ (zone_sub r a.pos)
    exact mem_union_left _ (room.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr z))
  intro L b
  obtain ⟨M,l,rfl⟩ := List.mem_map.mp b
  have b' : M=forkRight ∨ M=forkLeft ∨ (M=forkBack ∧
      G.f (2,0) ∈ D.room t.val ∪ D.rest ∧ G.f (0,2) ∈ D.room t.val ∪ D.rest) := by
    rw [List.mem_cons,List.mem_cons] at l
    rcases l with y|y|y
    · exact .inl y
    · exact .inr (.inl y)
    right;right
    split at y
    next b =>
      rw [e,Function.comp_apply,Function.comp_apply]
      exact ⟨List.mem_singleton.mp y,hm _ b.1,hm _ b.2⟩
    simp at y
  obtain ⟨p,m,f,o⟩ := D.meets_fence h d g b'
  have p' : F.f (s.pose.map p) ∈ D.branchBody i t := by rw [e,Function.comp_apply] at o;exact o
  refine ⟨s.pose.map p,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩,p'⟩
  apply List.all_eq_true.mpr
  intro x z
  apply skip_by_chart (G:=F)
  simp only [List.mem_cons] at z
  rcases z with rfl|rfl|z
  · exact D.body_separated v g.link c.link _ p' _ (D.through_seat c w).1
  · exact D.body_separated n g.link a.link _ p' _ (D.dock_home a)
  have u : F.f (s.pose.map p) ∉ ({G.f 0} : Finset Pt) := by
    have y : G.f p=F.f (s.pose.map p) := by rw [e];rfl
    rw [mem_singleton,← y]
    exact G.ne f
  exact D.body_free (h.small i) g _ (mem_sdiff.mpr ⟨p',u⟩) _
    (room.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr z))

end Hex.Honey.World
