import AsterSmall
import AsterKind

/-! A compatible quadruple produces an order-ten optimum. The common zone has degree at least four so the resulting tree is forced. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

variable {u v : Seat} {T : Finset Pt}

theorem join10 (g : StarStage B B M (insert s (insert t (insert u (insert v ∅)))) p 0)
    (n₁ : s ∉ insert t (insert u (insert v ∅ : Finset Seat)))
    (n₂ : t ∉ insert u (insert v ∅ : Finset Seat)) (n₃ : u ∉ (insert v ∅ : Finset Seat))
    (x : WideLimb (portCells s) X (tint s.2) 1) (y : WideLimb (portCells t) Y (tint t.2) 3)
    (z : WideLimb (portCells u) Z (tint u.2) 3) (w : WideLimb (portCells v) T (tint v.2) 3)
    (j : Apart (B \ portCells s) X) (l : Apart (B \ portCells t) Y)
    (r : Apart (B \ portCells u) Z) (m : Apart (B \ portCells v) T)
    (ab : Apart X Y) (ac : Apart X Z) (ad : Apart X T)
    (bc : Apart Y Z) (bd : Apart Y T) (cd : Apart Z T) :
    StarStage B (B ∪ X ∪ Y ∪ Z ∪ T) M ∅ p 10 := by
  have a := g.attach n₁ x j
  have b := a.attach n₂ y (left_more l ab)
  have c := b.attach n₃ z (left_more (left_more r ac) bc)
  exact c.attach (notMem_empty _) w (left_more (left_more (left_more m ad) bd) cd)

theorem sizes10 (c : B.card=13) (a : X.card=5) (b : Y.card=22) (d : Z.card=22)
    (e : T.card=22) (p : Disjoint B X) (q : Disjoint (B ∪ X) Y)
    (r : Disjoint (B ∪ X ∪ Y) Z) (s : Disjoint (B ∪ X ∪ Y ∪ Z) T) :
    (B ∪ X ∪ Y ∪ Z ∪ T).card=H 10 := by
  rw [card_union_of_disjoint s,card_union_of_disjoint r,card_union_of_disjoint q,
    card_union_of_disjoint p,c,a,b,d,e,formula]
  decide


theorem finish (z : StarStage B A M ∅ p 10)
    (m : M.card=4) (c : A.card=H 10) : Kind A := by
  obtain ⟨⟨P,N⟩,e,h,t,w⟩ := z.witness
  change P=areaOf A at e
  subst P
  let D : World := ⟨A,N,z.flat,h⟩
  have a : Optimal D.A 10 := needed_optimum (by decide : 1≤10) c z.flat rfl h w.need
  obtain ⟨i,g⟩ := World.trace_degree (D:=D) (by decide) a t
  rw [m] at g
  exact of_degree a g



variable {a u v w : Grow.Panel}
theorem optimal (g : StarStart)
    (x : Small a) (y : StarPanel postB u) (z : StarPanel postC v)
    (t : StarPanel south4 w) (e : Clear4 a.cells u.cells v.cells w.cells) :
    Kind (starList a.cells u.cells v.cells w.cells).toFinset ∧
    (starList a.cells u.cells v.cells w.cells).Nodup := by
  have d₁ := disjoint_union_left.mpr ⟨y.free,e.ab.disj⟩
  have d₂ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨z.free,e.ac.disj⟩,e.bc.disj⟩
  have d₃ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨t.free,e.ad.disj⟩,e.bd.disj⟩,e.cd.disj⟩
  have c : hubCells.Nodup := by decide +kernel
  refine ⟨?_,fresh4 c x.data.2.1 y.data.2.1 z.data.2.1 t.data.2.1 x.free d₁ d₂ d₃⟩
  have r := join10 (start_four g) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    x.limb y.limb z.limb t.limb x.far y.far z.far t.far e.ab e.ac e.ad e.bc e.bd e.cd
  have k := sizes10 (show hubCells.toFinset.card=13 by decide +kernel)
    x.size y.size z.size t.size x.free d₁ d₂ d₃
  simp only [starList,List.toFinset_append]
  exact finish r (by decide +kernel) k

end Aster
end Hex.Honey
