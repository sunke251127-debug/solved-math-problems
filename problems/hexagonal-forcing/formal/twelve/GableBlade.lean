import GableSpoke

/-! A menu can represent a leaf alone or a parent together with its unique outward leaf. The opposite arm always comes from the nine-cell crown analysis. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ} {Z P Q W : Stock}

def Drawn (t : D.Gate) (j : D.Area) (X : Finset Pt) (W : Stock) :=
  ∀ G, D.Dock j t G → ∃ Y ∈ W, X=Y.toFinset.image G.f

structure Blade (t : D.Gate) (j : D.Area) (W : Stock) where
  body : Finset Pt
  src : t ∈ D.split.neighbors j
  within : body ⊆ D.A
  far : ∀ {r}, j≠r → t ∈ D.split.neighbors r → Apart (D.branchBody r t) body
  back : Apart body (D.room t.val \ (D.sector j).sight t)
  across : ∀ {i}, (x : D.NineArm t i) → i≠j → Apart x.body body
  menu : D.Drawn t j body W

noncomputable def leaf_blade (a : Optimal D.A 10) (s : t ∈ D.split.neighbors j)
    (h : D.Drawn t j (D.branchBody j t) W) : D.Blade t j W where
  body := D.branchBody j t
  src := s
  within := sdiff_subset.trans (D.clip_card (D.optimal_compact (by decide) a _)).1
  far := fun e q => D.body_separated e.symm q s
  back := D.body_back
  across := fun x e => (x.far e s).symm
  menu := h

noncomputable def Spoke.blade {D : World} {t : D.Gate} {j : D.Area} (x : D.Spoke t j)
    (a : Optimal D.A 10) (h : D.Drawn t j x.body W) :
    D.Blade t j W :=
  ⟨x.body,x.inside,x.subset a,x.far,x.back,fun y e => (x.from_left y e.symm).symm,h⟩

noncomputable def NineArm.blade {D : World} {t : D.Gate} {j : D.Area} (x : D.NineArm t j)
    (a : Optimal D.A 10) : D.Blade t j branchW :=
  ⟨x.body,x.inside,(x.short (by decide) a).1,x.far,x.back,fun y e => y.separate x e,
    x.at_hub (by decide) a⟩

namespace Blade
variable {D} (y : D.Blade t j W)

theorem clear (e : j≠r) (b : t ∈ D.split.neighbors r) :
    Apart (D.crownAt r t \ (D.sector j).sight t) y.body := by
  apply ((y.far e b).symm.add y.back).symm.sub
  intro p a
  obtain ⟨v,u⟩ := mem_sdiff.mp a
  exact mem_union.mpr ((mem_union.mp v).imp_right fun d => mem_sdiff.mpr ⟨d,u⟩)

theorem placed {c : Bool} {K : Chart c} {A : List Pt} {s : Seat} (a : Optimal D.A 10)
    (n : j≠r) (b : t ∈ D.split.neighbors r) (d : D.crownAt r t=A.toFinset.image K.f)
    (v : D.Display j t K s) :
    ∃ X ∈ W, y.body=(turned s X).toFinset.image K.f ∧
      Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
  obtain ⟨G,g,e⟩ := D.show_dock (D.optimal_compact (by decide) a _) y.src v
  obtain ⟨X,m,r⟩ := y.menu G g
  have w : y.body=(turned s X).toFinset.image K.f := by
    rw [r,e,turned,map_list,image_image]
  refine ⟨X,m,w,?_⟩
  apply Apart.back K
  rw [image_sdiff _ _ K.inj,← d,← v.2,← w]
  exact y.clear n b

end Blade

end World
end Hex.Honey
