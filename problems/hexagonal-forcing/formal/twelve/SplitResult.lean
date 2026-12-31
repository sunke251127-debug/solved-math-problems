import SplitTriple

/-! Combining the direct independent-set spectrum with the spatial certificates for one order-38 board. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
variable {m n x y z i j l : ℕ} {L : List Pt} {P : Poly} {V : List ℕ}

def Recorded38 (A : Finset Pt) (m n : ℕ) (V : List ℕ)
    (W : Multiset (Multiset ℕ)) :=
  Optimal A 38 ∧ (maxima A).card=m ∧ frequency A 38=n ∧
  (∀ d, (Shores.read A d).card=tally d V) ∧
    ∀ D : World, D.A=A → D.forkSizes=W

theorem certify38 (c : Report L 329 P) (g : Congruent L.toFinset A)
    (b : Poly.first P=38) (h : Poly.total P=m) (a : Poly.atD P 38=n)
    (w : (R.map Ticket.room).Nodup) (e : R.length=76)
    (u : ∀ z ∈ R, z.Valid A) (o : (R.flatMap counts).Perm V)
    (t : r ∈ R) (v : s ∈ R) (d : r.room≠s.room)
    (f : TrioTest 329 r x y z) (p : TrioTest 329 s i j l) :
    Recorded38 A m n V {{x,y,z},{i,j,l}} := by
  have C : Optimal A 38 := g.convey (c.best (by rw [formula];decide) b)
  have N : FullMap A 38 R := ⟨by decide,C,w,e,u⟩
  refine ⟨C,g.max_count.trans (c.count.trans h),
    (g.frequencies _).trans ((c.bins _).trans a),fun m => table_read m N o,?_⟩
  intro D F
  subst A
  have size : D.A.card=329 := C.2.2.2.trans (formula _)
  rw [← size] at f p
  obtain ⟨t',a',g',w'⟩ := trio_result (D:=D) C (by decide) (u _ t) f
  obtain ⟨v',b',h',z'⟩ := trio_result (D:=D) C (by decide) (u _ v) p
  have diff : t'≠v' := by intro q;subst v';exact d (g'.symm.trans h')
  rw [D.pair_sizes diff (pair_of (by decide) C a' b' diff),w',z']

theorem Recorded38.compare {U W : Multiset (Multiset ℕ)}
    (c : Recorded38 A m n V U) (d : Recorded38 B i j V W) (e : U≠W) :
    ∃ D E : World, D.A=A ∧ E.A=B ∧ Optimal D.A 38 ∧ Optimal E.A 38 ∧
      SameSizes D E ∧ D.forkSizes≠E.forkSizes := by
  obtain ⟨M,p⟩ := c.1.2.1
  obtain ⟨N,q⟩ := d.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr c.1.1,p⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr d.1.1,q⟩
  exact ⟨D,E,rfl,rfl,c.1,d.1,⟨c.1.2.2.2.trans d.1.2.2.2.symm,
    fun r => (c.2.2.2.1 r).trans (d.2.2.2.1 r).symm⟩,by rw [c.2.2.2.2 D rfl,d.2.2.2.2 E rfl];exact e⟩

end Shores.Delta
end Hex.Honey
