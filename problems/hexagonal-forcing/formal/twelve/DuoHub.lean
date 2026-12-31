import HubShapes

/-! A four-port hub with both contacts opposite in colour to a
distinguished third contact. Read all three in the same chart. -/
namespace Hex.Honey
open Finset
namespace Grow
open Seat

def threeMarks (t u v : Seat) (g : Pose) : Bool :=
  markFit postA t g && markFit postB u g && markFit postC v g

def threeSlots (L : List Seat) : Bool :=
  L.all fun s => L.all fun t => L.all fun u =>
    decide (t=u ∨ tint s.2=tint t.2 ∨ tint s.2=tint u.2) ||
      axial.any (fun g => aligned hubCells (model [(0,0)] L) g &&
        (threeMarks s t u g || threeMarks s u t g))

set_option maxHeartbeats 4000000 in
theorem three_phases :
    threeSlots (Lanes.lane 0 0 rim4_0)=true ∧
    threeSlots (Lanes.lane 0 1 rim4_0)=true ∧
    threeSlots (Lanes.lane 1 0 rim4_0)=true := by decide +kernel

theorem read_marks {L : List Seat} {s t u : Seat} (v : threeSlots L=true)
    (x : s ∈ L) (y : t ∈ L) (z : u ∈ L) (a : t ≠ u)
    (r : tint s.2 ≠ tint t.2) (q : tint s.2 ≠ tint u.2) :
    ∃ g, aligned hubCells (model [(0,0)] L) g=true ∧
      (threeMarks s t u g=true ∨ threeMarks s u t g=true) := by
  have h := Bool.or_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ x) _ y) _ z)
  obtain ⟨g,_,b⟩ := List.any_eq_true.mp (h.resolve_left (by simp [a,r,q]))
  obtain ⟨t,m⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨g,t,Bool.or_eq_true_iff.mp m⟩

end Grow
namespace World
open Grow
open scoped Classical
set_option maxHeartbeats 900000
variable (D : World) {j : D.Area} {t u v : D.Gate} {c : Bool} {k : ℕ}

def ThreeDisplays (j : D.Area) (t u v : D.Gate) (F : Chart c) :=
  D.Display j t F postA ∧ D.Display j u F postB ∧ D.Display j v F postC

def ThreeForm (j : D.Area) (t u v : D.Gate) : Prop :=
  ∃ (c : Bool) (F : Chart c), D.clip j=hubCells.toFinset.image F.f ∧
    (D.ThreeDisplays j t u v F ∨ D.ThreeDisplays j t v u F)

theorem three_by_phase (F : Chart c) {L : List Seat}
    (h : (D.sector j).Compact) (a : t ∈ D.split.neighbors j) (b : u ∈ D.split.neighbors j)
    (w : v ∈ D.split.neighbors j) (l : u≠v)
    (n : D.hue t.val ≠ D.hue u.val) (d : D.hue t.val ≠ D.hue v.val)
    (e : D.bare j=([(0,0)] : List Pt).toFinset.image F.f)
    (r : (D.sector j).Assembly F L) (q : threeSlots L=true) : D.ThreeForm j t u v := by
  have m : D.clip j=(Seat.model [(0,0)] L).toFinset.image F.f :=
    (D.sector j).cells_of_model F h e r
  obtain ⟨pick,i,y,s⟩ := r
  let x : (D.sector j).near := ⟨t,a⟩
  let p : (D.sector j).near := ⟨u,b⟩
  let z : (D.sector j).near := ⟨v,w⟩
  have ok (j) : pick j ∈ L := List.mem_toFinset.mp (s.symm ▸ mem_image_of_mem _ (mem_univ j))
  have tint_ne (j : (D.sector j).near) (o : D.hue t.val ≠ D.hue j.val.val) :
      tint (pick x).2 ≠ tint (pick j).2 := by
    intro b
    have g := (y x).2.2.2
    have f := (y j).2.2.2
    rw [F.shade,b,← F.shade,f] at g
    exact o ((show ∀ x y : Bool, (!x)=(!y) → x=y by decide) _ _ g.symm)
  have r : pick p≠pick z := fun h => l (congrArg Subtype.val (i h))
  obtain ⟨g,o,f⟩ := read_marks q (ok x) (ok p) (ok z) r (tint_ne p n) (tint_ne z d)
  refine ⟨_,F.comp g.chart,?_,?_⟩
  · change D.clip j=hubCells.toFinset.image (F.f ∘ g.chart.f)
    rw [m,← same_iff.mp o,map_list,image_image,funext g.action]
  simp only [threeMarks,Bool.and_eq_true_iff] at f
  rcases f with ⟨⟨o,b⟩,w⟩|⟨⟨o,b⟩,w⟩
  · exact .inl ⟨D.show_move (D.show_seat (y x)) o,D.show_move (D.show_seat (y p)) b,
      D.show_move (D.show_seat (y z)) w⟩
  exact .inr ⟨D.show_move (D.show_seat (y x)) o,D.show_move (D.show_seat (y z)) b,
    D.show_move (D.show_seat (y p)) w⟩

theorem three_form (hk : 3≤k) (a : Optimal D.A k) (m : j ∈ D.hubs)
    (x : t ∈ D.split.neighbors j) (w : u ∈ D.split.neighbors j)
    (y : v ∈ D.split.neighbors j) (l : u≠v)
    (n : D.hue t.val ≠ D.hue u.val) (f : D.hue t.val ≠ D.hue v.val) :
    D.ThreeForm j t u v := by
  obtain ⟨q,d⟩ := D.atHub.mp m
  have h := D.optimal_compact hk a j
  have r := D.region_list hk a.2.2.1 a.2.2.2 j
  unfold Region.listed at r
  have z : (D.sector j).core.card=1 := ((D.sector j).bare_card h).trans
    (show (D.figures j).z=1 by omega)
  obtain ⟨B,g,c,F,e⟩ := Grow.sector _ level1 h d z
  rw [pool1,List.mem_singleton] at g
  subst B
  rcases ((D.sector j).arranged F h d e q checked4_0).2 with g|g|g
  · exact D.three_by_phase F h x w y l n f e g three_phases.1
  · exact D.three_by_phase F h x w y l n f e g three_phases.2.1
  exact D.three_by_phase F h x w y l n f e g three_phases.2.2
end World
end Hex.Honey
