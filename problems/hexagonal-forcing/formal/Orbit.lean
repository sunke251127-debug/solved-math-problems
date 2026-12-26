import Grid
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {p q : Pt} {e : Seg} {v : V} {i j : I}

theorem corner_swap (p : Pt) (i : I) : corner (p+dir i) (i+2) = corner p i := by
  have t : ∀ j : I, moved (dir j) (tip (j+2)) = tip j := by decide +kernel
  have g : moved p (moved (dir i) (tip (i+2)))=corner p i := congrArg (moved p) (t i)
  simpa only [corner,moved,add_assoc] using g

theorem corner_other (p : Pt) (i : I) : corner (p+dir (i+1)) (i+4) = corner p i := by
  have t : ∀ j : I, moved (dir (j+1)) (tip (j+4)) = tip j := by decide +kernel
  have g : moved p (moved (dir (i+1)) (tip (i+4)))=corner p i := congrArg (moved p) (t i)
  simpa only [corner,moved,add_assoc] using g

theorem same_corner (i : I) (h : corner q i = corner p i) : q=p :=
  add_right_cancel (show q+(tip i).2=p+(tip i).2 from congrArg Prod.snd h)

theorem corner_unique (h : corner q j=corner p i) :
    q=p ∧ j=i ∨ q=p+dir i ∧ j=i+2 ∨ q=p+dir (i+1) ∧ j=i+4 := by
  have t : ∀ i j : I, (tip j).1=(tip i).1 → j=i ∨ j=i+2 ∨ j=i+4 := by decide +kernel
  have a := congrArg Prod.fst h
  rcases t i j a with rfl|rfl|rfl
  · exact .inl ⟨same_corner _ h,rfl⟩
  · exact .inr (.inl ⟨same_corner _ (h.trans (corner_swap p i).symm),rfl⟩)
  · exact .inr (.inr ⟨same_corner _ (h.trans (corner_other p i).symm),rfl⟩)

theorem corner_cell (p q : Pt) (i : I) :
    corner p i ∈ corners q ↔ q=p ∨ q=p+dir i ∨ q=p+dir (i+1) := by
  rw [mem_corners]
  constructor
  · rintro ⟨j,r⟩
    exact (corner_unique r).imp And.left (Or.imp And.left And.left)
  · rintro (rfl|rfl|rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨_,corner_swap p i⟩
    · exact ⟨_,corner_other p i⟩

theorem corner_verts (p : Pt) (i : I) (A : Finset Pt) :
    corner p i ∈ verts A ↔ p∈A ∨ p+dir i ∈ A ∨ p+dir (i+1) ∈ A := by
  rw [mem_verts]
  simp_rw [corner_cell]
  grind

theorem share_corner (a : v ∈ corners p) (b : v ∈ corners q) : p=q ∨ Adj p q := by
  obtain ⟨i,rfl⟩ := mem_corners.mp a
  rcases (corner_cell ..).mp b with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨i,rfl⟩
  · exact .inr ⟨i+1,rfl⟩

theorem on_cell (P : V → Prop)
    (h : ∀ e ∈ sides p, P (net.left e) ↔ P (net.right e)) :
    ∀ v ∈ corners p, P v ↔ P (corner p 0) := by
  have step (i : I) : P (corner p i) ↔ P (corner p (i-1)) := by
    have a := h _ (has_side p i)
    rcases side_ends p i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at a
    · exact a
    · exact a.symm
  have m1 : P (corner p 1) ↔ P (corner p 0) := step 1
  have m2 : P (corner p 2) ↔ P (corner p 0) := (step 2).trans m1
  have m3 : P (corner p 3) ↔ P (corner p 0) := (step 3).trans m2
  have m4 : P (corner p 4) ↔ P (corner p 0) := (step 4).trans m3
  have m5 : P (corner p 5) ↔ P (corner p 0) := (step 5).trans m4
  intro v z
  obtain ⟨i,rfl⟩ := mem_corners.mp z
  have c : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases c i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Iff.rfl
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5

theorem Meets.good (m : Meets A) : net.Good (verts A) (edges A) := by
  refine ⟨fun e he => ⟨(edges_ends he).1,(edges_ends he).2,by simp [net,B,W]⟩,?_⟩
  intro P h u hu init v hv
  have around (p : Pt) (hp : p ∈ A) := on_cell (p:=p) P
    (fun e t => h e (mem_edges.mpr ⟨p,hp,t⟩))
  obtain ⟨p,hp,s⟩ := mem_verts.mp hu
  obtain ⟨q,hq,t⟩ := mem_verts.mp hv
  apply (around q hq v t).mpr
  refine m (fun a => P (corner a 0)) ?_ p hp ((around p hp u s).mp init) q hq
  rintro a ha b hb ⟨i,rfl⟩ x
  exact (around _ hb (corner a i) ((corner_cell ..).mpr (.inr (.inl rfl)))).mp
    ((around _ ha _ (has_corner a i)).mpr x)

theorem cont_meets (h : net.Connects (verts A) (edges A)) : Meets A := by
  intro P step p hp base q hq
  let Q := fun v => ∃ t ∈ A, v ∈ corners t ∧ P t
  have localQ (a) (m : a ∈ A) (v) (r : v ∈ corners a) : Q v ↔ P a := by
    constructor
    · rintro ⟨t,mt,z,u⟩
      rcases share_corner z r with eq|ad
      · exact eq ▸ u
      · exact step t mt a m ad u
    · exact fun z => ⟨a,m,r,z⟩
  have link (e) (he : e ∈ edges A) : Q (net.left e) ↔ Q (net.right e) := by
    obtain ⟨a,ha,s⟩ := mem_edges.mp he
    obtain ⟨l,r⟩ := sides_ends s
    exact (localQ a ha _ l).trans (localQ a ha _ r).symm
  exact (localQ q hq _ (has_corner q 0)).mp
    (h Q link _ (has_vertex hp 0) ⟨p,hp,has_corner ..,base⟩ _ (has_vertex hq 0))

theorem some_vertex (non : A.Nonempty) : (verts A).Nonempty := by
  obtain ⟨p,m⟩ := non
  exact ⟨_,has_vertex m 0⟩
end Hex.Honey
