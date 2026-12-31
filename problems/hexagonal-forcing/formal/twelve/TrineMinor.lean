import TrineColour
import TrineLimit

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

open Grow Seat
variable {B Z : List Pt} {s : Seat} {c : Bool} {F : Chart c}

theorem coloured_dock (h : (D.sector r).Compact) (w : t ∈ D.split.neighbors r)
    (F : Chart c) :
    ∃ s : Seat, tint s.2=(!(xor c (D.hue t.val))) ∧ ∃ G, D.Dock r t G ∧ G.f=F.f ∘ s.pose.map := by
  obtain ⟨G,g⟩ := D.dock_exists h w
  let R := F.inverse.comp G
  let s : Seat := (R.f 0,R.a 0)
  have o : tint s.2=(!(xor c (D.hue t.val))) := by
    change tint (R.a 0)=_
    rw [R.shade,show tint 0=true by decide +kernel]
    rfl
  rcases R.seat_basis with v|v
  · refine ⟨s,o,G,g,?_⟩
    change R.f=s.pose.map at v
    rw [← v]
    exact funext fun p => (F.redo (G.f p)).symm
  refine ⟨s,o,G.swap,g.swap,?_⟩
  change R.swap.f=s.pose.map at v
  rw [← v]
  exact funext fun p => (F.redo (G.swap.f p)).symm

theorem thin_colour (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (m : t ∈ D.forks 3)
    (e : D.clip r=B.toFinset.image F.f) (f : thinSide B Z=true) :
    (!(xor c (D.hue t.val)))=true := by
  have h := (D.trim_optimal hk a t).small r
  have l := (D.at_joint.mp (D.root_near hk a p m)).1
  obtain ⟨s,d,G,g,v⟩ := D.coloured_dock h l F
  obtain ⟨n,b,y,_⟩ := D.real_ear h e g v
  obtain ⟨S,u,j⟩ := D.stamp3 T.rooms hk a p m g
  rw [← d]
  refine (thin_rule f n b).2 S u (List.all_eq_true.mpr (fun x z =>
    List.all_eq_true.mpr (fun q w => ?_)))
  have h := (j _ z).clear (F.f q) (y q w)
  rw [v,Function.comp_apply] at h
  exact skip_by_chart (G:=F) h

theorem thin_count (hk : 3≤k) (a : Optimal D.A k)
    (e : D.clip r=B.toFinset.image F.f) (f : thinSide B Z=true)
    (b : Bool) (x : (!(xor c b))=true) : (D.ports b r).card≤Z.length := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have y : D.ports b r ⊆ Z.toFinset.image (D.pointer3 r ∘ F.f) := by
    intro v d
    obtain ⟨j,u⟩ := D.atPort.mp d
    have w : v ∈ D.tops := by rw [← D.both b];exact mem_union_left _ u
    let t : D.Gate := ⟨v,w⟩
    have o : D.hue t.val=b := (D.side_eq (D.separated (by omega) l) (D.gate t)).mp u
    have h := (D.trim_optimal hk a t).small r
    have m := (D.near r t).mp j
    obtain ⟨s,cl,G,g,v'⟩ := D.coloured_dock h m F
    obtain ⟨n,k,_,z,_⟩ := D.real_ear h e g v'
    have hh := (thin_rule f n k).1 (by rw [cl,o,x])
    refine mem_image.mpr ⟨lo s,List.mem_toFinset.mpr hh,?_⟩
    rw [Function.comp_apply,pointer3,D.room_label z (has_corner _ 0)]
    exact D.route_self j
  exact (card_le_card y).trans (card_image_le.trans (List.toFinset_card_le (l:=Z)))

theorem minor_fifth (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (q : (D.figures r).q=5) (m : t ∈ D.forks 3) :
    (D.ports (D.hue t.val) r).card≤2 := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  obtain ⟨B,w,c,F,e⟩ := D.matched_loose hk a q (by omega) (by decide) loose3 gridRun5
  rcases thin_fifths B w with h|⟨Z,n,b⟩
  · obtain ⟨x,u,_⟩ := D.label_ear T.rooms hk a p m e h
    simp at u
  exact (D.thin_count hk a e b _ (D.thin_colour T hk a p m e b)).trans n

end Hex.Honey.World
