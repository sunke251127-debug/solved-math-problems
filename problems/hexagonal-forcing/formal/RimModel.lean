import Positions
/-! Every compatible placement comes from one of three explicit lists. -/
namespace Hex.Honey
open Finset
namespace Seat
def model (B : List Pt) (L : List Seat) : List Pt := B ++ L.flatMap cells
def check (q : ℕ) (B : List Pt) (L : List Seat) (x y : Seat) : Bool :=
  covers B L && Lanes.valid clash x y L && decide (L.length ≤ 3*q)
def part (L : List Seat) : Finset Seat := L.toFinset.filter fun s => tint s.2=true
end Seat
namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {c : Bool} (F : Chart c)
open Seat
def Assembly (L : List Seat) : Prop :=
  ∃ pick : Q.near → Seat, Function.Injective pick ∧
    (∀ i, Q.Placed F i.val (pick i)) ∧ L.toFinset=univ.image pick

theorem placed_list (h : Q.Compact) (full : Q.core.Nonempty)
    {B : List Pt} (e : Q.core=B.toFinset.image F.f) {L : List Seat}
    {q : ℕ} (n : Q.qnum=q) (w : covers B L=true) :
    ∃ pick : Q.near → Seat, Function.Injective pick ∧
      (∀ i, Q.Placed F i.val (pick i)) ∧ (univ.image pick).card=q ∧
      (∀ s ∈ univ.image pick, ∀ t ∈ univ.image pick, clash s t=true → False) ∧
      ∀ s ∈ univ.image pick, s ∈ L := by
  choose pick hits use using fun i : Q.near => Q.place_open F h full e w i.property
  have left (i) : F.f (lo (pick i)) ∈ Q.T.set i.val := by
    apply (mem_filter.mp (show _ ∈ Q.sight i.val from ?_)).1
    rw [(use i).2.2.1]
    simp
  have right (i) : F.f (hi (pick i)) ∈ Q.T.set i.val := by
    apply (mem_filter.mp (show _ ∈ Q.sight i.val from ?_)).1
    rw [(use i).2.2.1]
    simp
  have inj : Function.Injective pick := by
    intro i j g
    exact Subtype.ext (Q.T.unique_cell (left i) (g.symm ▸ left j))
  let U := univ.image pick
  have size : U.card=q := by
    rw [show U=univ.image pick from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact n
  have fail : ∀ s ∈ U, ∀ t ∈ U, clash s t=true → False := by
    intro s m t v f
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨j,_,rfl⟩ := mem_image.mp v
    simp only [clash,Bool.and_eq_true,decide_eq_true_eq] at f
    have z : i.val=j.val := by
      rcases f.2 with z|z
      · exact Q.T.unique_cell (right i) (z.symm ▸ left j)
      · exact Q.T.unique_adj (right i) (left j) (F.adj z)
    exact f.1 (congrArg pick (Subtype.ext z))
  have cover : ∀ s ∈ U, s ∈ L := by
    intro s m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact hits i
  exact ⟨pick,inj,use,size,fail,cover⟩

theorem arranged (h : Q.Compact) (d : Q.data.D=0)
    {B : List Pt} (e : Q.core=B.toFinset.image F.f) {L : List Seat}
    {x y : Seat} {q : ℕ} (n : Q.qnum=q) (r : check q B L x y=true) :
    L.length=3*q ∧ (Q.Assembly F (Lanes.lane 0 0 L) ∨ Q.Assembly F (Lanes.lane 0 1 L) ∨
      Q.Assembly F (Lanes.lane 1 0 L)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨w,a⟩,b⟩ := r
  obtain ⟨pick,inj,use,size,fail,cover⟩ := Q.placed_list F h (Q.neutral h d).2.1 e n w
  let U := univ.image pick
  obtain ⟨eq,choice⟩ := Lanes.packed clash U fail x y L a cover (by rw [size];exact b)
  rw [size] at eq
  refine ⟨eq,?_⟩
  rcases choice with o|o|o
  · exact .inl ⟨pick,inj,use,o.symm⟩
  · exact .inr (.inl ⟨pick,inj,use,o.symm⟩)
  · exact .inr (.inr ⟨pick,inj,use,o.symm⟩)

open scoped Classical in
theorem paint_count {L : List Seat} (a : Q.Assembly F L) :
    (Q.near.filter (fun t => Q.hue t=c)).card=(part L).card := by
  obtain ⟨pick,inj,u,e⟩ := a
  have color (i : Q.near) : tint (pick i).2=true ↔ Q.hue i.val=c := by
    have f := (u i).2.2.2
    rw [F.shade] at f
    cases c <;> cases g : tint (pick i).2 <;> simp [g] at f ⊢ <;> exact f
  have s : Q.near.filter (fun t => Q.hue t=c)=
      (univ.filter fun i : Q.near => Q.hue i.val=c).image Subtype.val := by
    ext i
    simp [and_comm]
  rw [s,card_image_of_injective _ Subtype.val_injective,part,e,filter_image,
    card_image_of_injective _ inj]
  exact congrArg Finset.card (filter_congr fun i _ => (color i).symm)

theorem cells_of_model (h : Q.Compact) {B : List Pt} (e : Q.core=B.toFinset.image F.f)
    {L : List Seat} (a : Q.Assembly F L) :
    Q.A ∪ Q.visible=(model B L).toFinset.image F.f := by
  obtain ⟨pick,_,u,a⟩ := a
  have atL (s) : s ∈ L ↔ ∃ i, pick i=s := by
    rw [← List.mem_toFinset,a,mem_image]
    simp
  have inside (p) : p ∈ (model B L).toFinset.image F.f ↔
      p ∈ Q.core ∨ ∃ i : Q.near, F.f (pick i).1=p ∨ p ∈ Q.sight i.val := by
    rw [e]
    simp only [model,List.toFinset_append,image_union,mem_union]
    apply or_congr_right
    simp only [mem_image,List.mem_toFinset,List.mem_flatMap,atL,cells,List.mem_cons,
      List.not_mem_nil,or_false]
    constructor
    · rintro ⟨x,⟨s,⟨i,rfl⟩,g⟩,rfl⟩
      refine ⟨i,?_⟩
      rw [(u i).2.2.1]
      rcases g with rfl|rfl|rfl <;> simp
    rintro ⟨i,g⟩
    rw [(u i).2.2.1,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl
    · exact ⟨_,⟨_,⟨i,rfl⟩,.inl rfl⟩,rfl⟩
    · exact ⟨_,⟨_,⟨i,rfl⟩,.inr (.inl rfl)⟩,rfl⟩
    · exact ⟨_,⟨_,⟨i,rfl⟩,.inr (.inr rfl)⟩,rfl⟩
  ext p
  rw [inside,mem_union,Q.in_visible]
  constructor
  · rintro (m|⟨t,b,g⟩)
    · by_cases v : p ∈ Q.core
      · exact .inl v
      obtain ⟨t,b⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt (Q.short_core h m).mpr v))
      let i : Q.near := ⟨t,Q.incident m b⟩
      exact .inr ⟨i,.inl (Q.unique_touch h (Q.tag_eq.mpr ⟨(u i).1,(u i).2.1⟩)
        (Q.tag_eq.mpr ⟨m,b⟩))⟩
    exact .inr ⟨⟨t,b⟩,.inr g⟩
  rintro (m|⟨i,g|g⟩)
  · exact .inl (Q.csub m)
  · exact .inl (g ▸ (u i).1)
  · exact .inr ⟨_,i.property,g⟩

end Sector
end Hex.Honey
