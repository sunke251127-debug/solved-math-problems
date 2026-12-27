import ChartVertex

/-! The two finite tests used for the source/sink lemma. -/
namespace Hex.Honey
open Finset
theorem map_list {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (L : List α) :
    (L.map f).toFinset=L.toFinset.image f := by ext; simp

namespace Seat

def paint (b : Bool) (p : Pt) : List Pt :=
  if b then [p,p+(-1,0),p+(0,-1)] else [p,p+(-1,0),p+(-1,1)]

theorem paint_eq (b : Bool) (p : Pt) :
    (paint b p).toFinset.image (fun w => (b,w))=colour (corners p) b := by
  have tip_list : ∀ b : Bool,
      ((paint b 0).toFinset.image (fun w => (b,w)))=colour (corners 0) b := by
    decide +kernel
  have tr : (paint b 0).map (fun a => p+a)=paint b p := by
    cases b <;> simp [paint]
  rw [← tr,map_list]
  have y : ((paint b 0).toFinset.image (fun a => p+a)).image (fun w => (b,w)) =
      ((paint b 0).toFinset.image (fun w => (b,w))).image (moved p) := by
    rw [image_image,image_image]
    rfl
  rw [y,tip_list,colour,colour]
  have r : (corners 0).image (moved p)=corners p := by
    rw [corners,image_image]
    apply image_congr
    intro i _
    simp [Function.comp,corner,moved]
  rw [← r,filter_image]
  rfl

def population (L : List Pt) (b : Bool) := (L.flatMap (paint b)).toFinset.card

theorem population_eq (L : List Pt) (b : Bool) :
    population L b=half L.toFinset b := by
  have x : (L.flatMap (paint b)).toFinset.image (fun w => (b,w)) =
      colour (verts L.toFinset) b := by
    ext v
    constructor
    · intro h
      obtain ⟨z,a,rfl⟩ := mem_image.mp h
      obtain ⟨p,m,g⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp a)
      have u := mem_image_of_mem (fun w => (b,w)) (List.mem_toFinset.mpr g)
      rw [paint_eq] at u
      exact in_colour.mpr ⟨mem_verts.mpr ⟨p,List.mem_toFinset.mpr m,(in_colour.mp u).1⟩,rfl⟩
    intro h
    obtain ⟨g,a⟩ := in_colour.mp h
    obtain ⟨p,m,r⟩ := mem_verts.mp g
    have u := in_colour.mpr ⟨r,a⟩
    rw [← paint_eq] at u
    obtain ⟨z,lz,rfl⟩ := mem_image.mp u
    exact mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_,List.mem_toFinset.mp m,List.mem_toFinset.mp lz⟩))
  rw [population,half,← x,card_image_of_injective _ (by exact fun a b h => congrArg Prod.snd h)]

def evenTest (L : List Pt) := decide (population L true=population L false)

theorem even_iff (L : List Pt) : evenTest L=true ↔ Balanced L.toFinset := by
  rw [evenTest,decide_eq_true_eq,population_eq,population_eq,Balanced]

end Seat
namespace World
open scoped Classical
variable (D : World) {i : D.Area} {c : Bool} (F : Chart c)

theorem ports_hue (s : D.Separated) (i : D.Area) (b : Bool) :
    (D.ports b i).card=(((D.sector i).near.filter fun t => (D.sector i).hue t=b)).card := by
  have e : D.ports b i=(((D.sector i).near.filter fun t => (D.sector i).hue t=b)).image
      Subtype.val := by
    ext u
    rw [D.atPort,mem_image]
    constructor
    · rintro ⟨x,y⟩
      let t : D.Gate := ⟨u,D.inTops.mpr (D.in_gate y)⟩
      exact ⟨t,mem_filter.mpr ⟨(D.near i t).mp x,(D.side_eq s (D.gate t)).mp y⟩,rfl⟩
    rintro ⟨t,y,rfl⟩
    obtain ⟨x,b⟩ := mem_filter.mp y
    exact ⟨(D.near ..).mpr x,(D.side_eq s (D.gate t)).mpr b⟩
  rw [e,card_image_of_injective _ Subtype.val_injective]

theorem even_model (h : (D.sector i).Compact) {B : List Pt}
    (e : D.bare i=B.toFinset.image F.f) {L : List Seat} (a : (D.sector i).Assembly F L) :
    Seat.evenTest (Seat.model B L)=true := by
  have m := D.clip_balanced h
  rw [Seat.even_iff,← F.balanced_image,← (D.sector i).cells_of_model F h e a]
  exact m

theorem port_model (s : D.Separated) {L : List Seat} (a : (D.sector i).Assembly F L) :
    (D.ports c i).card=(Seat.part L).card := by
  rw [D.ports_hue]
  · exact (D.sector i).paint_count F a
  exact s
end World
end Hex.Honey
