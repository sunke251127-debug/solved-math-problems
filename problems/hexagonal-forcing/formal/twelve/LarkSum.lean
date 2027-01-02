import LarkBounds

/-! Sums of complete sets of drawings. Each summand is invariant under all grid motions and disjoint from the others. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

variable {U V : Finset Pt → Prop} {a : ℕ} {c : Tally}

structure Sizes (U : Finset Pt → Prop) (n m : ℕ) : Prop where
  all : CountsClasses U n
  hands : DirectCount U m
  fixed : Stable U

theorem Sizes.merge (l : Sizes U n m) (r : Sizes V p q)
    (d : ∀ A, U A → V A → False) : Sizes (fun A => U A ∨ V A) (n+p) (m+q) :=
  ⟨unite l.all r.all d,direct_union l.hands r.hands l.fixed r.fixed d,
    fun e x => x.imp (l.fixed e) (r.fixed e)⟩

theorem Sizes.copy (z : Sizes U n m) (h : ∀ A, V A ↔ U A) : Sizes V n m :=
  (show V=U by exact funext fun A => propext (h A)).symm ▸ z

theorem sizes (q : Frequencies a c) :
    Sizes (OfTree a) c.n (c.keep+c.swap+2*(c.n-(c.keep+c.swap))) :=
  ⟨q.1,q.2.2.2.2.2,stable_tree⟩

theorem double_sizes
    (x : Frequencies 6 ⟨13398,261,0,85⟩) (y : Frequencies 7 ⟨36187,0,0,0⟩)
    (z : Frequencies 30 ⟨72437,324,47,272⟩) : Sizes Double 122022 243640 := by
  have sub := (sizes y).merge (sizes z) (fun _ => disjoint_trees (by decide +kernel))
  have all := (sizes x).merge sub (fun _ h t => t.elim
    (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h))
  exact all.copy (fun _ => double_iff)

theorem nested_sizes
    (x : Frequencies 2 ⟨22464,0,0,0⟩) (y : Frequencies 8 ⟨37115,0,0,0⟩)
    (z : Frequencies 9 ⟨51199,0,0,0⟩) (w : Frequencies 18 ⟨124360,0,0,0⟩) :
    Sizes Nested 235138 470276 := by
  have last := (sizes z).merge (sizes w) (fun _ => disjoint_trees (by decide +kernel))
  have mid := (sizes y).merge last (fun _ h t => t.elim
    (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h))
  have all := (sizes x).merge mid (fun _ h t => t.elim (disjoint_trees (by decide +kernel) h)
    (fun v => v.elim (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h)))
  exact all.copy (fun _ => nested_iff)

theorem long_sizes (x : Sizes Double 122022 243640) (y : Sizes Nested 235138 470276) :
    Sizes Longest 357160 713916 :=
  (x.merge y (fun _ => long_disjoint)).copy fun _ => long_iff

end Completion

end Hex.Honey.Grow.Saddle.Gauge
