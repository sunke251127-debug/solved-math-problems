import FourReady

/-! Assemble the four sockets in order, keeping the panel hypotheses abstract. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

variable {u v : Seat} {T : Finset Pt}

theorem StarStage.join4 (g : StarStage B B M (insert s (insert t (insert u (insert v ∅)))) p 0)
    (n₁ : s ∉ insert t (insert u (insert v ∅ : Finset Seat)))
    (n₂ : t ∉ insert u (insert v ∅ : Finset Seat)) (n₃ : u ∉ (insert v ∅ : Finset Seat))
    (x : WideLimb (portCells s) X (tint s.2) 3) (y : WideLimb (portCells t) Y (tint t.2) 3)
    (z : WideLimb (portCells u) Z (tint u.2) 3) (w : WideLimb (portCells v) T (tint v.2) 3)
    (j : Apart (B \ portCells s) X) (l : Apart (B \ portCells t) Y)
    (r : Apart (B \ portCells u) Z) (m : Apart (B \ portCells v) T)
    (ab : Apart X Y) (ac : Apart X Z) (ad : Apart X T)
    (bc : Apart Y Z) (bd : Apart Y T) (cd : Apart Z T) :
    StarStage B (B ∪ X ∪ Y ∪ Z ∪ T) M ∅ p 12 := by
  have a := g.attach n₁ x j
  have b := a.attach n₂ y (left_more l ab)
  have c := b.attach n₃ z (left_more (left_more r ac) bc)
  exact c.attach (notMem_empty _) w (left_more (left_more (left_more m ad) bd) cd)

theorem union_sizes4 (c : B.card=13) (a : X.card=22) (b : Y.card=22) (d : Z.card=22)
    (e : T.card=22) (p : Disjoint B X) (q : Disjoint (B ∪ X) Y)
    (r : Disjoint (B ∪ X ∪ Y) Z) (s : Disjoint (B ∪ X ∪ Y ∪ Z) T) :
    (B ∪ X ∪ Y ∪ Z ∪ T).card=H 12 := by
  rw [card_union_of_disjoint s,card_union_of_disjoint r,card_union_of_disjoint q,
    card_union_of_disjoint p,c,a,b,d,e,formula]
  decide

theorem fresh4 {K X Y Z T : List Pt}
    (c : K.Nodup) (a : X.Nodup) (b : Y.Nodup) (d : Z.Nodup) (e : T.Nodup)
    (p : Disjoint K.toFinset X.toFinset) (q : Disjoint (K.toFinset ∪ X.toFinset) Y.toFinset)
    (r : Disjoint (K.toFinset ∪ X.toFinset ∪ Y.toFinset) Z.toFinset)
    (s : Disjoint (K.toFinset ∪ X.toFinset ∪ Y.toFinset ∪ Z.toFinset) T.toFinset) :
    (K ++ X ++ Y ++ Z ++ T).Nodup := by
  have u := join_fresh c a p
  have v := join_fresh u b (by rw [List.toFinset_append];exact q)
  have w := join_fresh v d (by rw [List.toFinset_append,List.toFinset_append];exact r)
  exact join_fresh w e (by simp only [List.toFinset_append];exact s)

end Hex.Honey
