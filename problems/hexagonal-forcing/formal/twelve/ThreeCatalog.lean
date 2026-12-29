import ThreeStock

/-! Exact contact checks for the three pairs supply completeness. The count is checked before taking any union of catalogues. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}

variable {W F C G H : Finset Pt} {a e : Trio} {I J' : List Trio} {P : List Pose}


def ClearAll (L M : List Panel) : Prop :=
  ∀ x ∈ L, ∀ y ∈ M, Apart x.cells.toFinset y.cells.toFinset → clearPair x y=true

theorem ClearAll.checked {C : List (List (ℕ × ℕ))} (v : certified L M C=true) :
    ClearAll L M := fun _ i _ j => clear_of_apart v i j

theorem ClearAll.append (s : ClearAll L M) (t : ClearAll N M) : ClearAll (L++N) M :=
  fun _ i => (List.mem_append.mp i).elim (s _) (t _)

theorem ThreeSheet.cover (c : ThreeSheet D a L M N)
    (p : ClearAll L M) (q : ClearAll L N) (r : ClearAll M N) :
    TriJoin (layouts3 D L M N) D a := by
  intro W i w X j u Y k v s t l
  obtain ⟨x,g,b⟩ := c.first.screen _ i w
  obtain ⟨y,h,d⟩ := c.second.screen _ j u
  obtain ⟨z,f,e⟩ := c.third.screen _ k v
  have m := ok3_iff.mpr ⟨p _ g _ h (by rw [b,d];exact s),q _ g _ f (by rw [b,e];exact t),
    r _ h _ f (by rw [d,e];exact l)⟩
  refine ⟨_,mem_three.mpr ⟨_,g,_,h,_,f,m,rfl⟩,?_⟩
  rw [join3,List.toFinset_append,List.toFinset_append,List.toFinset_append,b,d,e]
  exact Congruent.refl _

structure Group3 where
  positions : Trio
  stock : Stock
  number : ℕ

structure Correct3 (D : List Pt) (b : Group3) : Prop where
  mark : ∀ E ∈ b.stock, Tagged E.toFinset D b.positions
  apart : b.stock.Pairwise Distinct
  joins : TriJoin b.stock D b.positions
  size : b.stock.length=b.number

theorem ThreeSheet.certify (c : ThreeSheet D a L M N) (h : AllTurns D P)
    (w : TrioTest P a) (p : ClearAll L M) (q : ClearAll L N) (r : ClearAll M N)
    (t : rows3 L M N=n) : Correct3 D ⟨a,layouts3 D L M N,n⟩ :=
  ⟨fun _ i => c.marked i,c.separate h w,c.cover p q r,(length3 D L M N).trans t⟩

theorem carry3 {Z' : Stock} (j : TriJoin Z D a) (v : ∀ E ∈ Z, E ∈ Z') :
    TriJoin Z' D a := by
  intro W i w X l u Y k b s t p
  obtain ⟨C,m,h⟩ := j W i w X l u Y k b s t p
  exact ⟨C,v _ m,h⟩

end Saddle
end Grow
end Hex.Honey
