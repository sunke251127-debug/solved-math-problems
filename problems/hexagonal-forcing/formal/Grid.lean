import CycleCount
import Honey

/-! Coordinate geometry of the honeycomb. Cell directions and corners
are counterclockwise; corner i is between side i and side i+1. -/
namespace Hex.Honey
open Finset
abbrev I := Fin 6
abbrev Seg := Pt × Pt
def net : Net V Seg := ⟨fun e => B e.1,fun e => W e.2⟩
def delta (i : I) := offsets (1-i)
def tip (i : I) : V :=
  if i.val%2=0 then B (delta i).1 else W (delta i).2
def moved (p : Pt) (v : V) : V := (v.1,p+v.2)
def shifted (p : Pt) (e : Seg) : Seg := (p+e.1,p+e.2)
def side (p : Pt) (i : I) : Seg := shifted p (delta i)
def corner (p : Pt) (i : I) : V := moved p (tip i)
def sides (p : Pt) : Finset Seg := univ.image (side p)
def corners (p : Pt) : Finset V := univ.image (corner p)
def edges (A : Finset Pt) := A.biUnion sides
def verts (A : Finset Pt) := A.biUnion corners
def Adj (p q : Pt) := ∃ i : I, p+dir i=q
instance (p : Pt) : DecidablePred (Adj p) := fun _ => by unfold Adj;infer_instance
def nbr (p : Pt) := univ.image fun i : I => p+dir i
def Meets (A : Finset Pt) : Prop :=
  ∀ P : Pt → Prop, (∀ a ∈ A, ∀ b ∈ A, Adj a b → P a → P b) →
    ∀ x ∈ A, P x → ∀ y ∈ A, P y

variable {A D : Finset Pt} {p q : Pt} {e : Seg} {v : V} {i j : I}

@[simp] theorem mem_sides : e ∈ sides p ↔ ∃ i, side p i=e := by simp [sides]
@[simp] theorem mem_corners : v ∈ corners p ↔ ∃ i, corner p i=v := by simp [corners]
@[simp] theorem mem_nbr : q ∈ nbr p ↔ Adj p q := by simp [nbr,Adj]
theorem mem_edges : e ∈ edges A ↔ ∃ p ∈ A, e ∈ sides p := mem_biUnion
theorem mem_verts : v ∈ verts A ↔ ∃ p ∈ A, v ∈ corners p := mem_biUnion
theorem has_side (p : Pt) (i : I) : side p i ∈ sides p := mem_sides.mpr ⟨i,rfl⟩
theorem has_corner (p : Pt) (i : I) : corner p i ∈ corners p := mem_corners.mpr ⟨i,rfl⟩
theorem has_edge (h : p ∈ A) (i : I) : side p i ∈ edges A :=
  mem_edges.mpr ⟨p,h,has_side ..⟩
theorem has_vertex (h : p ∈ A) (i : I) : corner p i ∈ verts A :=
  mem_verts.mpr ⟨p,h,has_corner ..⟩
theorem edges_mono (h : A ⊆ D) : edges A ⊆ edges D :=
  fun _ m => by
    obtain ⟨a,g,r⟩ := mem_edges.mp m
    exact mem_edges.mpr ⟨a,h g,r⟩
theorem verts_mono (h : A ⊆ D) : verts A ⊆ verts D :=
  fun _ m => by
    obtain ⟨a,g,r⟩ := mem_verts.mp m
    exact mem_verts.mpr ⟨a,h g,r⟩

theorem edge_repr (p q : Pt) : (p,q) ∈ edges A ↔ Edge (fun v => v ∈ A) p q := by
  rw [mem_edges]
  constructor
  · rintro ⟨a,m,t⟩
    obtain ⟨i,g⟩ := mem_sides.mp t
    exact ⟨a,m,1-i,(congrArg Prod.fst g).symm,(congrArg Prod.snd g).symm⟩
  · rintro ⟨a,m,i,rfl,rfl⟩
    refine ⟨a,m,mem_sides.mpr ⟨1-i,?_⟩⟩
    rw [side,delta,show 1-(1-i)=i from (show ∀ j : I, 1-(1-j)=j by decide +kernel) i]
    rfl

theorem shifted_inj (p : Pt) : Function.Injective (shifted p) := by
  intro a b h
  simp [shifted] at h
  exact Prod.ext h.1 h.2

theorem moved_inj (p : Pt) : Function.Injective (moved p) := by
  intro a b h
  simp [moved] at h
  exact Prod.ext h.1 h.2

theorem side_inj (p : Pt) : Function.Injective (side p) := by
  have t : ∀ i j, delta i=delta j → i=j := by decide +kernel
  exact fun i j h => t i j (shifted_inj p h)

theorem corner_inj (p : Pt) : Function.Injective (corner p) := by
  have t : ∀ i j, tip i=tip j → i=j := by decide +kernel
  exact fun i j h => t i j (moved_inj p h)

@[simp] theorem sides_card (p : Pt) : (sides p).card=6 := by
  rw [sides,card_image_of_injective _ (side_inj p),card_univ,Fintype.card_fin]
@[simp] theorem corners_card (p : Pt) : (corners p).card=6 := by
  rw [corners,card_image_of_injective _ (corner_inj p),card_univ,Fintype.card_fin]

theorem side_opposite (p : Pt) (i : I) :
    side (p+dir i) (i+3) = side p i := by
  have t : ∀ i : I, (dir i + (delta (i+3)).1,dir i + (delta (i+3)).2) = delta i := by
    decide +kernel
  unfold side shifted
  rw [add_assoc,add_assoc]
  exact congrArg (shifted p) (t i)

theorem dir_inj : Function.Injective dir := by
  have t : ∀ i j, dir i=dir j → i=j := by decide +kernel
  exact fun _ _ => t _ _

theorem dir_nonzero (i : I) : dir i ≠ 0 := by
  exact (show ∀ j, dir j ≠ 0 by decide +kernel) i

theorem Adj.symm (h : Adj p q) : Adj q p := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i+3,?_⟩
  have t : ∀ i : I, dir i + dir (i+3) = 0 := by decide +kernel
  rw [add_assoc,t,add_zero]

theorem Adj.ne (h : Adj p q) : p ≠ q := by
  obtain ⟨i,rfl⟩ := h
  exact fun t => dir_nonzero i (add_left_cancel (t.symm.trans (add_zero p).symm))

theorem next_adj (p : Pt) (i : I) : Adj (p+dir i) (p+dir (i+1)) := by
  have h : ∀ j : I, dir j+dir (j+2)=dir (j+1) := by decide +kernel
  exact ⟨i+2,by rw [add_assoc,h]⟩

theorem side_ends (p : Pt) (i : I) :
    (net.left (side p i)=corner p i ∧ net.right (side p i)=corner p (i-1)) ∨
    (net.left (side p i)=corner p (i-1) ∧ net.right (side p i)=corner p i) := by
  have h : ∀ j : I, (net.left (delta j)=tip j ∧ net.right (delta j)=tip (j-1)) ∨
      (net.left (delta j)=tip (j-1) ∧ net.right (delta j)=tip j) := by decide +kernel
  rcases h i with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg (moved p) a,congrArg (moved p) b⟩
  · exact .inr ⟨congrArg (moved p) a,congrArg (moved p) b⟩

theorem side_hit (p : Pt) (i : I) (v : V) :
    net.hit v (side p i) ↔ corner p i = v ∨ corner p (i-1) = v := by
  unfold Net.hit
  rcases side_ends p i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact or_comm

theorem sides_ends (h : e ∈ sides p) :
    net.left e ∈ corners p ∧ net.right e ∈ corners p := by
  obtain ⟨i,rfl⟩ := mem_sides.mp h
  rcases side_ends p i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨has_corner ..,has_corner ..⟩
theorem edges_ends (h : e ∈ edges A) :
    net.left e ∈ verts A ∧ net.right e ∈ verts A := by
  obtain ⟨p,m,g⟩ := mem_edges.mp h
  have a := sides_ends g
  exact ⟨mem_verts.mpr ⟨p,m,a.1⟩,mem_verts.mpr ⟨p,m,a.2⟩⟩

theorem v_iff (A : Finset Pt) (v : V) :
    v ∈ verts A ↔ ∃ e ∈ edges A, net.hit v e := by
  constructor
  · intro h
    obtain ⟨p,m,z⟩ := mem_verts.mp h
    obtain ⟨i,rfl⟩ := mem_corners.mp z
    exact ⟨_,has_edge m i,(side_hit ..).mpr (.inl rfl)⟩
  · rintro ⟨e,he,h⟩
    rcases h with t|t
    · exact t ▸ (edges_ends he).1
    · exact t ▸ (edges_ends he).2

theorem live_repr (A : Finset Pt) (v : V) :
    v ∈ verts A ↔ Live (fun p => p ∈ A) v := by
  rw [v_iff]
  constructor
  · rintro ⟨⟨a,b⟩,m,i⟩
    exact ⟨a,b,(edge_repr ..).mp m,i.imp Eq.symm Eq.symm⟩
  · rintro ⟨a,b,m,i⟩
    exact ⟨(a,b),(edge_repr ..).mpr m,i.imp Eq.symm Eq.symm⟩
end Hex.Honey
