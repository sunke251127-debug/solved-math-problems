import GableShow

/-! Use all 22 ordered tripod proposals. In the two cases with a 22-unit centre the positive-defect region is at the end of the second arm, so the chart is first moved to the other leaf. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ} {Z P Q W : Stock}

open Gable

theorem see_trip {c : Bool} {F : Chart c} {R : Triple} {s v p : Seat} (a : Optimal D.A 10)
    (x : D.NineArm t i) (y : D.Blade t j W) (l : t ∈ D.split.neighbors r)
    (e : i≠r) (d : j≠r) (n : i≠j)
    (b : D.Drawn t r (D.branchBody r t) P) (z : Approved Z)
    (m : Trip Z W P R s v p) (o : D.room t.val=R.room.toFinset.image F.f)
    (f : D.Display r t F s) (g : D.Display i t F v)
    (h : D.Display j t F p) : Within Z D.A := by
  obtain ⟨E,G,u,v,w,k,m⟩ := m
  exact D.see_arms a x y l e d n b z m (D.align_room o u)
    (D.show_move f v) (D.show_move g w) (D.show_move h k)

theorem centered (a : Optimal D.A 10)
    (x : D.NineArm t i) (y : D.Blade t j W) (l : t ∈ D.split.neighbors r)
    (e : i≠r) (d : j≠r) (n : i≠j) (w : D.numRegion t=3)
    (b : D.Drawn t r (D.branchBody r t) P) (z : Approved Z)
    (m : ∀ R ∈ tripods, Here Z W P R) (u : (D.figures i).D=0) (v : (D.figures j).D=0) :
    Within Z D.A := by
  have h := D.trim_optimal (by decide) a t
  obtain ⟨F,f⟩ := D.dock_exists (h.small r) l
  obtain ⟨R,g,o,⟨G,y₁,e₁⟩,K,y₂,e₂⟩ :=
    D.tripod_layout trine_tables.rooms h w f e d n x.inside y.src u v
  exact D.see_trip a x y l e d n b z (m _ g) o (D.contact_origin (h.small _) f)
    (D.show_at_triple (h.small _) y₁ e₁) (D.show_at_triple (h.small _) y₂ e₂)

theorem outermost (a : Optimal D.A 10)
    (x : D.NineArm t i) (y : D.Blade t j W) (l : t ∈ D.split.neighbors r)
    (e : i≠r) (d : j≠r) (n : i≠j) (w : D.numRegion t=3)
    (b : D.Drawn t r (D.branchBody r t) P) (z : Approved Z)
    (m : ∀ R ∈ tripods, There Z W P R) (u : (D.figures i).D=0) (v : (D.figures r).D=0) :
    Within Z D.A := by
  have h := D.trim_optimal (by decide) a t
  obtain ⟨F,f⟩ := D.dock_exists (h.small j) y.src
  obtain ⟨R,g,o,⟨G,y₁,e₁⟩,K,y₂,e₂⟩ :=
    D.tripod_layout trine_tables.rooms h w f n d.symm e x.inside l u v
  exact D.see_trip a x y l e d n b z (m _ g) o
    (D.show_at_triple (h.small _) y₂ e₂) (D.show_at_triple (h.small _) y₁ e₁)
    (D.contact_origin (h.small _) f)

end World
end Hex.Honey
