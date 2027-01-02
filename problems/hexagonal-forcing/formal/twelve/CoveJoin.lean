import CoveCost
import KeySplit

/-! Keep the arithmetic fingerprints separate from the lists of occupied cells. Append proves each flattened list in its original order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

variable {I J' : Stock} {a : ℕ} {P Q : List ℤ} {p' q' : List ℕ}

structure PieceRows (D : List Pt) (s : Seat) (Z W : Stock) (L : List Panel)
    (P : List ℤ) (p' : List ℕ) : Prop where
  wide : Wide D s Z W L
  score_eq : L.map line=P
  index_eq : L.map Panel.ix=p'

theorem PieceRows.add (x : PieceRows D s Z W L P p') (y : PieceRows D s I J' M Q q') :
    PieceRows D s (Z++I) (W++J') (L++M) (P++Q) (p'++q') := by
  refine ⟨x.wide.add y.wide,?_,?_⟩
  · rw [List.map_append,x.score_eq,y.score_eq]
  rw [List.map_append,x.index_eq,y.index_eq]

theorem PieceRows.cart (x : PieceRows D s Z W L P p') (u : P.Nodup) (v : p'.Nodup) :
    Cart D s W 6 49 11 L :=
  x.wide.pack.checked x.wide.screen (by rw [x.index_eq];exact v) (by rw [x.score_eq];exact u)

theorem shifted_scores (a d : ℕ) (p : sparse d (P.map fun z => z+(a:ℤ))=true) : P.Nodup :=
  (sparse_keys d p).of_map _

end Grow.Saddle.Gauge

end Hex.Honey
