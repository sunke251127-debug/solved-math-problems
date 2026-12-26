import Geometry
import CoatBound

namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {x z q l j : ℕ}

theorem two_along (d : Disjoint A D) (a : 0 < along A D) : 2 ≤ along A D := by
  obtain ⟨v,g⟩ := card_pos.mp a
  obtain ⟨m,n⟩ := mem_inter.mp g
  obtain ⟨p,t,c⟩ := mem_verts.mp n
  have z := mixed_twice (disjoint_singleton_right.mpr (disjoint_right.mp d t))
  rw [mix,apex_one] at z
  have b : 0 < (apex A ∩ corners p).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨m,c⟩⟩
  have u : apex A ∩ corners p ⊆ apex A ∩ verts D :=
    inter_subset_inter (Subset.refl _) (fun _ h => mem_verts.mpr ⟨p,t,h⟩)
  exact le_trans (by omega : 2 ≤ (apex A ∩ corners p).card) (card_le_card u)

theorem contact_capacity (d : Disjoint A D) (a : 0 < twice A D) :
    2+joinN A D ≤ along A D := by
  have e := along_formula d
  have t := two_along d (by omega)
  omega

theorem Flat.offset (f : Flat A) (d : Disjoint A D)
    (m : Meets (A ∪ coat A D ∪ D)) (n : chi D=q)
    (a : 2*q+joinN (A ∪ coat A D) D ≤ along (A ∪ coat A D) D)
    (w : twice A D+l=segs A D) (s : 2*l ≤ segs A D)
    (e : joinN A D=j) (g : 2*j ≤ l) (u : j=0 → l=0)
    (h : x+j=q+l) (b : A.card=z+l) :
    Nonempty (Offset x z q) := by
  let U := coat A D
  let P := A ∪ U
  have k := f.linked.coated D
  have mp : chi P ≤ 1 := k.upper
  have t : U.card+twice A D+joinN A D ≤ (apex A).card := f.charge_bound d
  have r : U.card ≤ spanE U+joinN A D := f.coat_span d
  have y := apex_per P
  have o := per_all U
  have c : segs A D + segs A U=2*per A := coat_segs d
  have aa : per P+segs A U=per A+per U := join_per (coat_left A D)
  have l1 := f.shell
  exact ⟨{
    b := A.card
    l := l
    j := j
    s := segs A D
    p := 2*per A
    p' := 2*per P
    w := (apex A).card-(twice A D+j)
    a := U.card
    e := spanE U
    holes := (1-chi P).toNat
    turns := (apex P).card
    length := g
    zero := u
    contacts := h
    base := b
    even_runs := s
    perimeter := by omega
    records := by omega
    distinct_slots := by omega
    components := by omega
    closed := by intro hj;exact .inl (by omega)
    added := by omega
    curvature := by omega
    spacing := by
      have y' := join_chi (disjoint_union_left.mpr ⟨d,coat_right A D⟩)
      have a' : along P D ≤ (apex P).card := card_le_card inter_subset_left
      have mm := m.upper
      unfold P U at *
      omega
  }⟩
end Hex.Honey
