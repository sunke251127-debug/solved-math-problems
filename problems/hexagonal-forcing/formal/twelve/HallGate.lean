import HallEnd

/-! The minimal balanced one-sided vertex sets coincide with the source and sink blocks. The right hand test is expressed entirely in the original lattice graph. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {b : D.Block} {t u : D.Gate} {k : ℕ}
variable {U : Finset V} {e : Seg} {c : Bool} {v z : V} {X Y A : Finset Pt}

theorem block_equal (b : D.Block) :
    (colour b.val true).card=(colour b.val false).card := by
  apply colour_eq _ (D.matched_once (D.block_sub b))
  intro e p
  have h := D.inPairs.mp p
  obtain ⟨l,r⟩ := edges_ends (D.edge_sub h)
  rw [D.labelled,D.labelled,D.matched h]
  simp [l,r]

theorem tight_gate (t : D.Gate) : ∃ c, Tight D.A t.val.val c := by
  rcases D.gate t with x|x
  · refine ⟨false,D.block_sub _,D.block_non _,D.block_equal _,?_⟩
    intro e f m
    have z := D.order_edge f
    rw [(D.labelled.mp (show net.right e ∈ t.val.val from m)).2] at z
    exact D.labelled.mpr ⟨(edges_ends f).1,x _ z⟩
  refine ⟨true,D.block_sub _,D.block_non _,D.block_equal _,?_⟩
  intro e f m
  have z := D.order_edge f
  rw [(D.labelled.mp (show net.left e ∈ t.val.val from m)).2] at z
  exact D.labelled.mpr ⟨(edges_ends f).2,x _ z⟩

theorem block_rigid {a : D.Block} (r : b.val ⊆ a.val) : b=a :=
  (D.rep_lab b).symm.trans (D.labelled.mp (r (D.rep_in b))).2

def AtomicEnd (A : Finset Pt) (U : Finset V) :=
  (∃ c, Tight A U c) ∧ ∀ W ⊆ U, ∀ c, Tight A W c → W=U

theorem end_iff_atomic :
    (∃ t : D.Gate, t.val.val=U) ↔ AtomicEnd D.A U := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨D.tight_gate t,fun W h c b => ?_⟩
    obtain ⟨u,p⟩ := D.has_end b
    exact Subset.antisymm h ((D.block_rigid (p.trans h)) ▸ p)
  rintro ⟨⟨c,h⟩,f⟩
  obtain ⟨t,r⟩ := D.has_end h
  obtain ⟨d,w⟩ := D.tight_gate t
  exact ⟨t,f _ r d w⟩

end Hex.Honey.World
