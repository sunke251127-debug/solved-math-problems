import ForkShadow

/-! The witness in the finite mark table can always be chosen in the geometric shadow of the gate. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {F : Chart (D.hue t.val)}

theorem shadow_stamp (ok : germs.all (trineStep tripods)=true)
    (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (m : t ∈ D.forks 3) (b : D.Dock r t F) :
    ∃ S ∈ stamps3, ∀ x ∈ S, D.PointsTo r t (F.f x) ∧ D.Shadow3 r t (F.f x) := by
  have h := D.trim_optimal hk a t
  obtain ⟨i,j,ni,nj,n,mi,mj,xi,xj⟩ := D.elbow_pair hk a p m
  obtain ⟨R,d,y,⟨G,g,e⟩,K,c,o⟩ :=
    D.tripod_layout ok h ((D.at_fork 3).mp m) b ni nj n mi mj xi xj
  have x := D.occupies_fence h xi b ni n y g e c o
  have u := D.occupies_fence h xj b nj n.symm y c o g e
  obtain ⟨l,q,w,z,S,v,f⟩ := stamp_applies (P:=fun x => F.f x ∈ D.branchBody i t)
    (Q:=fun x => F.f x ∈ D.branchBody j t) d x u
    (fun _ _ s t => skip_by_chart (G:=F) (D.body_separated n mi mj _ s _ t))
  refine ⟨S,v,fun k hj => ?_⟩
  have r' := f k hj
  simp only [beyond3,List.mem_cons,List.mem_filter,decide_eq_true_eq] at r'
  rcases r' with rfl|rfl|rfl|rfl|⟨r',k'⟩
  · exact ⟨D.points_arm ni mi b.link w,.inr ⟨i,ni,mi,(mem_sdiff.mp w).1⟩⟩
  · exact ⟨D.points_arm nj mj b.link z,.inr ⟨j,nj,mj,(mem_sdiff.mp z).1⟩⟩
  · have a := (D.through_seat g e).1
    exact ⟨D.points_arm ni mi b.link a,.inr ⟨i,ni,mi,(mem_sdiff.mp a).1⟩⟩
  · have a := (D.through_seat c o).1
    exact ⟨D.points_arm nj mj b.link a,.inr ⟨j,nj,mj,(mem_sdiff.mp a).1⟩⟩
  have b' : F.f k ∈ D.room t.val := y.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr r')
  refine ⟨D.points_end b.link (mem_sdiff.mpr ⟨b',?_⟩),.inl b'⟩
  rw [← b.two_cells (h.small r),mem_insert,mem_singleton]
  exact fun v => k' (by simpa [basePair] using v.imp (fun a => F.inj a) (fun a => F.inj a))

end Hex.Honey.World
