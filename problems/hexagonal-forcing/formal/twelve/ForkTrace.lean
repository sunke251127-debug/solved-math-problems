import ForkStamp

/-! An inspected hitting set meets the geometric shadow. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

open Seat
variable {B Z : List Pt} {c : Bool} {F : Chart c}

theorem trace_shadow (ok : germs.all (trineStep tripods)=true)
    (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) (m : t ∈ D.forks 3)
    (e : D.clip r=B.toFinset.image F.f) (f : inspect3 B Z=true) :
    ∃ x ∈ Z, D.Shadow3 r t (F.f x) := by
  have h := (D.trim_optimal hk a t).small r
  have l := (D.at_joint.mp (D.root_near hk a p m)).1
  obtain ⟨s,G,g,v⟩ := D.dock_relative h l F
  obtain ⟨n,b,y,z,w⟩ := D.real_ear h e g v
  obtain ⟨S,u,j⟩ := D.shadow_stamp ok hk a p m g
  have d : past3 B s S=true := by
    refine List.all_eq_true.mpr (fun x a => List.all_eq_true.mpr (fun q f => ?_))
    have h := (j _ a).1.clear (F.f q) (y q f)
    rw [v,Function.comp_apply] at h
    exact skip_by_chart (G:=F) h
  obtain ⟨x,c,q⟩ := inspection3 f n b u d
  refine ⟨x,c,?_⟩
  rcases q with rfl|rfl|⟨i,o,rfl⟩
  · exact .inl z
  · exact .inl w
  have g := (j _ o).2
  rwa [v,Function.comp_apply] at g

end Hex.Honey.World
