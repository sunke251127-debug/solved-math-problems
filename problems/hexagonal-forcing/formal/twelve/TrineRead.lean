import TrineInspect
import TrineStamp

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow Seat
variable {B Z : List Pt} {s : Seat} {c : Bool} {F : Chart c}
variable {G : Chart (D.hue t.val)}

theorem dock_relative (h : (D.sector r).Compact) (w : t ∈ D.split.neighbors r)
    (F : Chart c) :
    ∃ s : Seat, ∃ G, D.Dock r t G ∧ G.f=F.f ∘ s.pose.map := by
  obtain ⟨G,g⟩ := D.dock_exists h w
  let R := F.inverse.comp G
  let s : Seat := (R.f 0,R.a 0)
  rcases R.seat_basis with v|v
  · refine ⟨s,G,g,?_⟩
    change R.f=s.pose.map at v
    rw [← v]
    exact funext fun p => (F.redo (G.f p)).symm
  refine ⟨s,G.swap,g.swap,?_⟩
  change R.swap.f=s.pose.map at v
  rw [← v]
  exact funext fun p => (F.redo (G.swap.f p)).symm

theorem real_ear (h : (D.sector r).Compact) (e : D.clip r=B.toFinset.image F.f)
    (g : D.Dock r t G) (v : G.f=F.f ∘ s.pose.map) :
    s.1 ∈ B ∧ ear3 B s=true ∧ (∀ x ∈ stump3 B s, F.f x ∈ D.branchBody r t) ∧
    F.f (lo s) ∈ D.room t.val ∧ F.f (hi s) ∈ D.room t.val := by
  have k : G.f 0=F.f s.1 := by rw [v,Function.comp_apply,home]
  have b : G.f (1,0)=F.f (lo s) := by rw [v,Function.comp_apply,first_ray]
  have c : G.f (0,1)=F.f (hi s) := by rw [v,Function.comp_apply,second_ray]
  have y : F.f (lo s) ∈ D.room t.val := b ▸ g.left
  have z : F.f (hi s) ∈ D.room t.val := c ▸ g.right
  have eq := g.two_cells h
  rw [b,c] at eq
  have mem (p : Pt) (d : F.f p ∈ D.clip r) : p ∈ B := by
    rw [e] at d
    obtain ⟨x,m,u⟩ := mem_image.mp d
    exact F.inj u ▸ List.mem_toFinset.mp m
  have a := D.sight_in_clip g.link
  rw [← eq] at a
  have q (x) (l : x ∈ stump3 B s) : F.f x ∈ D.branchBody r t := by
    obtain ⟨m,u⟩ := List.mem_filter.mp l
    obtain ⟨d,f⟩ := of_decide_eq_true u
    refine mem_sdiff.mpr ⟨e.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr m),?_⟩
    rw [← eq,mem_insert,mem_singleton]
    exact fun j => j.elim (F.ne d) (F.ne f)
  have w : F.f s.1 ∈ D.clip r := k ▸ (show G.f 0 ∈ D.clip r from mem_union_left _ g.pos)
  refine ⟨mem _ w,?_,q,y,z⟩
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨mem _ (a (mem_insert_self ..)),
    mem _ (a (by simp))⟩,List.all_eq_true.mpr (fun x m => ?_)⟩
  split
  · rfl
  next n =>
    have l : F.f x ∈ D.branchBody r t \ {G.f 0} :=
      mem_sdiff.mpr ⟨q x m,by rw [k,mem_singleton];exact F.ne n⟩
    have j := D.body_free h g _ l
    exact Bool.and_eq_true_iff.mpr ⟨skip_by_chart (G:=F) (j _ y),skip_by_chart (G:=F) (j _ z)⟩

theorem label_ear (ok : germs.all (trineStep tripods)=true)
    (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) (m : t ∈ D.forks 3)
    (e : D.clip r=B.toFinset.image F.f) (f : inspect3 B Z=true) :
    ∃ x ∈ Z, D.pointer3 r (F.f x)=t.val := by
  have h := (D.trim_optimal hk a t).small r
  have l := (D.at_joint.mp (D.root_near hk a p m)).1
  obtain ⟨s,G,g,v⟩ := D.dock_relative h l F
  obtain ⟨n,b,y,z,w⟩ := D.real_ear h e g v
  obtain ⟨S,u,j⟩ := D.stamp3 ok hk a p m g
  have d : past3 B s S=true := by
    refine List.all_eq_true.mpr (fun x a => List.all_eq_true.mpr (fun q f => ?_))
    have h := (j _ a).clear (F.f q) (y q f)
    rw [v,Function.comp_apply] at h
    exact skip_by_chart (G:=F) h
  have atEnd (x : Pt) (z : F.f x ∈ D.room t.val) : D.pointer3 r (F.f x)=t.val := by
    rw [pointer3,D.room_label z (has_corner _ 0)]
    exact D.route_self ((D.near ..).mpr l)
  obtain ⟨x,c,q⟩ := inspection3 f n b u d
  refine ⟨x,c,?_⟩
  rcases q with rfl|rfl|⟨i,o,rfl⟩
  · exact atEnd _ z
  · exact atEnd _ w
  have g := (j _ o).dest
  rwa [v,Function.comp_apply] at g

theorem bound_ears (ok : germs.all (trineStep tripods)=true)
    (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    {S : Stock} {n : ℕ} (w : Within S (D.clip r)) (h : OnStock (TrineBound n) S) :
    (D.forks 3).card≤n := by
  obtain ⟨B,l,c,F,e⟩ := w
  obtain ⟨Z,b,f⟩ := h _ l
  have m : (D.forks 3).image Subtype.val ⊆ Z.toFinset.image (D.pointer3 r ∘ F.f) := by
    intro v g
    obtain ⟨t,u,rfl⟩ := mem_image.mp g
    obtain ⟨x,d,y⟩ := D.label_ear ok hk a p u e f
    exact mem_image.mpr ⟨x,List.mem_toFinset.mpr d,y⟩
  have v := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective] at v
  exact v.trans (card_image_le.trans ((List.toFinset_card_le (l:=Z)).trans b))

end Hex.Honey.World
