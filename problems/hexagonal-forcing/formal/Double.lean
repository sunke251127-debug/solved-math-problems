import Sector
namespace Hex.Honey.Sector
open Finset
open scoped Classical
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p q : Pt} {i j : Y} {k : I}

theorem filled (h : p ∈ Q.A) (a : (Q.tags p).card=2) :
    corners p ⊆ verts (Q.T.merge (Q.tags p)) := by
  have m := Q.corners_total h
  rw [a] at m
  have z := eq_of_subset_of_card_le inter_subset_left
    (show (corners p).card ≤ (corners p ∩ verts (Q.T.merge (Q.tags p))).card by
      rw [corners_card];exact m)
  exact inter_eq_left.mp z

omit [Fintype Y] in
theorem full_side (h : p ∈ Q.A) (g : p+dir k ∈ Q.A)
    (u : corner p k ∈ verts (Q.T.set j)) (v : corner p (k-1) ∈ verts (Q.T.set j)) :
    False := by
  have a := disjoint_left.mp (Q.apart j) h
  have b := disjoint_left.mp (Q.apart j) g
  rw [corner_verts] at u v
  rw [(show ∀ i : I, i-1+1=i by decide +kernel)] at v
  have r := (Q.regular j).pattern p h
  have h1 := (true_bits ..).mpr ((v.resolve_left a).resolve_right b)
  have h2 := (true_bits ..).mpr ((u.resolve_left a).resolve_left b)
  exact b ((true_bits ..).mp (r.2.1 k h1 h2))

theorem carry (m : p ∈ Q.A) (n : q ∈ Q.A) (g : Adj p q) (a : (Q.tags p).card=2) :
    Q.tags p=Q.tags q := by
  refine eq_of_subset_of_card_le ?_ ((Q.max_two n).trans a.ge)
  intro i b
  by_contra o
  obtain ⟨j,l,ne,z⟩ := card_eq_two.mp a
  obtain ⟨k,rfl⟩ := g
  have t (v) (s : v ∈ corners p) (r : v ∈ corners (p+dir k)) :
      ∃ y ∈ Q.tags p, y ≠ i ∧ v ∈ verts (Q.T.set y) := by
    have x := Q.filled m a s
    rw [Q.T.mergeV] at x
    obtain ⟨y,e,u⟩ := mem_biUnion.mp x
    refine ⟨y,e,?_,u⟩
    rintro rfl
    exact o (Q.tag.mpr ((touch_iff (disjoint_left.mp (Q.apart y) n)).mp
      ⟨v,mem_inter.mpr ⟨r,u⟩⟩))
  have l1 : corner p k ∈ corners (p+dir k) := (corner_cell ..).mpr (.inr (.inl rfl))
  have l2 : corner p (k-1) ∈ corners (p+dir k) := by
    rw [corner_cell,(show ∀ i : I, i-1+1=i by decide +kernel)]
    exact .inr (.inr rfl)
  obtain ⟨u,eu,ui,uc⟩ := t _ (has_corner ..) l1
  obtain ⟨v,ev,vi,vc⟩ := t _ (has_corner ..) l2
  have eq : u=v := by
    rw [z] at eu ev b
    simp only [mem_insert,mem_singleton] at eu ev b
    grind
  rw [← eq] at vc
  exact Q.full_side m n uc vc

theorem double_case (a : Q.y ≠ 0) :
    Q.x=0 ∧ Q.z=0 ∧ Q.qnum=2 ∧ 1 ≤ Q.y := by
  obtain ⟨p,m⟩ := card_pos.mp (Nat.pos_of_ne_zero a)
  obtain ⟨b,z⟩ := Q.at_layer.mp m
  have f (q) (h : q ∈ Q.A) : Q.tags p=Q.tags q :=
    (Q.flat.linked (fun x => Q.tags p=Q.tags x)
      (fun _ u _ v d t => t.trans (Q.carry u v d (t ▸ z))) _ b rfl _ h)
  have eq : Q.near=Q.tags p := by
    ext i
    refine ⟨?_,Q.incident b⟩
    intro g
    obtain ⟨q,h,x⟩ := Q.chosen g
    rw [f q h]
    exact x
  have zero (r : ℕ) (n : r ≠ 2) : (Q.layer r).card=0 := by
    rw [card_eq_zero]
    ext q
    rw [Q.at_layer]
    simp only [notMem_empty,iff_false]
    rintro ⟨g,t⟩
    rw [← f _ g,z] at t
    exact n t.symm
  exact ⟨zero 1 (by decide),zero 0 (by decide),by rw [qnum,eq,z],Nat.pos_of_ne_zero a⟩
end Hex.Honey.Sector
