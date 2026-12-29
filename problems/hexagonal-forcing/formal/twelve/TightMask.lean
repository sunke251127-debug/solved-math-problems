import ThreeCatalog

/-! A set bit is also a witness. The field is injective on the verified strip, so exact occupancy and halo masks replace a quadratic list of rejected pairs. -/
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


def inStrip (p : Pt) := -16 ≤ p.1 ∧ p.1 < 32 ∧ -24 ≤ p.2

theorem strip_inj (a : inStrip p) (b : inStrip q) (v : field p=field q) : p=q := by
  unfold field at v
  unfold inStrip at a b
  exact Prod.ext (by omega) (by omega)

def stencil (q : Pt) := [q,q+dir 0,q+dir 1,q+dir 2,q+dir 3,q+dir 4,q+dir 5]

theorem stencil_adj (m : p ∈ stencil q) : p=q ∨ Adj p q := by
  simp only [stencil,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl e
  · exact .inr (Adj.symm ⟨0,rfl⟩)
  · exact .inr (Adj.symm ⟨1,rfl⟩)
  · exact .inr (Adj.symm ⟨2,rfl⟩)
  · exact .inr (Adj.symm ⟨3,rfl⟩)
  · exact .inr (Adj.symm ⟨4,rfl⟩)
  exact .inr (Adj.symm ⟨5,rfl⟩)

def paint : List Pt → ℕ
  | [] => 0
  | p::l => (2^field p) ||| paint l

theorem paint_bit {i : ℕ} {D : List Pt} (v : (paint D).testBit i=true) :
    ∃ p ∈ D, field p=i := by
  induction D with
  | nil => simp [paint] at v
  | cons q D ih =>
    rw [paint,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at v
    rcases v with h|h
    · exact ⟨_,List.mem_cons_self ..,h⟩
    obtain ⟨p,j,w⟩ := ih h
    exact ⟨p,List.mem_cons_of_mem _ j,w⟩

def marksOnly (x : Panel) :=
  x.marks=paint x.cells ∧ ∀ p ∈ x.cells, inStrip p

def haloOnly (y : Panel) :=
  y.halo=paint (y.cells.flatMap stencil) ∧ ∀ p ∈ y.cells.flatMap stencil, inStrip p

theorem masks_complete (a : marksOnly x) (b : haloOnly y)
    (v : Apart x.cells.toFinset y.cells.toFinset) : clearPair x y=true := by
  apply beq_iff_eq.mpr
  rw [a.1,b.1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_contra r
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false r)
  obtain ⟨p,h,e⟩ := paint_bit m
  obtain ⟨q,t,f⟩ := paint_bit n
  obtain rfl := strip_inj (a.2 _ h) (b.2 _ t) (e.trans f.symm)
  obtain ⟨z,u,g⟩ := List.mem_flatMap.mp t
  exact v p (List.mem_toFinset.mpr h) z (List.mem_toFinset.mpr u) (stencil_adj g)

def MarksOnly (L : List Panel) := ∀ x ∈ L, marksOnly x

def HalosOnly (L : List Panel) := ∀ x ∈ L, haloOnly x

theorem HalosOnly.add (h : HalosOnly L) (k : HalosOnly M) : HalosOnly (L++M) :=
  fun _ i => (List.mem_append.mp i).elim (h _) (k _)

theorem MarksOnly.add (h : MarksOnly L) (k : MarksOnly M) : MarksOnly (L++M) :=
  fun _ i => (List.mem_append.mp i).elim (h _) (k _)

theorem tight_all (h : MarksOnly L) (k : HalosOnly M) : ClearAll L M :=
  fun _ i _ j => masks_complete (h _ i) (k _ j)

end Saddle
end Grow
end Hex.Honey
