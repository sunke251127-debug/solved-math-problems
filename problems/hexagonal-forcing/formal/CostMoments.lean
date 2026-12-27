import SpectrumCheck
import RegionRows

/-! Unnormalised moments on actual maximum independent sets.
The function form also permits factorial moments and a constant rate. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {A : Finset Pt} {X : Finset V} {i h : ℕ} {p : Poly}

noncomputable def priceOf (A : Finset Pt) (X : Finset V) : ℕ :=
  if m : ∃ i, PinPrice A X i then Nat.find m else 0

theorem price_unique (v : PinPrice A X i) : priceOf A X=i := by
  have u : ∃ i, PinPrice A X i := ⟨i,v⟩
  rw [priceOf,dif_pos u]
  have g := Nat.find_spec u
  obtain ⟨S,t,e⟩ := v.1
  obtain ⟨T,w,d⟩ := g.1
  exact le_antisymm ((g.2 S t).trans e.le) ((v.2 T w).trans d.le)

noncomputable def costSum (A : Finset Pt) (F : ℕ → ℕ) :=
  ∑ X ∈ maxima A, F (priceOf A X)

def evalBins (F : ℕ → ℕ) : Poly → ℕ
  | [] => 0
  | a::q => a*F 0+evalBins (fun j => F (j+1)) q

theorem bins_sum (p : Poly) (F : ℕ → ℕ) :
    (∑ j ∈ range p.length, Poly.atD p j * F j)=evalBins F p := by
  induction p generalizing F with
  | nil => simp [evalBins]
  | cons a p ih =>
    rw [List.length_cons,sum_range_succ',add_comm,evalBins,← ih]
    rfl

theorem cost_sum_of {β : Type} {r : β → β → Prop} [Fintype β] (C : Coding A β r)
    (e : ∀ j, frequency A j=Poly.atD p j) (F : ℕ → ℕ) :
    costSum A F=evalBins F p := by
  have u : maxima A=(range p.length).biUnion (bin A) := by
    ext X
    rw [in_maxima,mem_biUnion]
    constructor
    · intro m
      obtain ⟨f,y,rfl⟩ := C.decode m
      have a := in_bin.mpr ⟨m,C.price y⟩
      refine ⟨_,mem_range.mpr ?_,a⟩
      by_contra! b
      exact (show 0 < frequency A _ from card_pos.mpr ⟨_,a⟩).ne'
        ((e _).trans (zero_above _ _ b))
    rintro ⟨_,_,z⟩
    exact (in_bin.mp z).1
  rw [costSum,u,sum_biUnion,← bins_sum]
  · refine sum_congr rfl (fun j _ => ?_)
    rw [← e j,frequency,← Nat.cast_id (bin A j).card,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X h => congrArg F (price_unique (in_bin.mp h).2)
  intro i _ j _ n
  rw [Function.onFun,disjoint_left]
  intro X v w
  exact n ((price_unique (in_bin.mp v).2).symm.trans (price_unique (in_bin.mp w).2))

namespace Grow
theorem Report.moments {L : List Pt} {k : ℕ} (x : Report L h p) (g : Optimal L.toFinset k)
    (a b : ℕ) (r : evalBins id p=a) (s : evalBins (fun j => j*(j-1)) p=b) :
    costSum L.toFinset id=a ∧ costSum L.toFinset (fun j => j*(j-1))=b := by
  obtain ⟨M,m⟩ := g.2.1
  let D : World := ⟨L.toFinset,M,flat_iff_holeFree.mpr g.1,m⟩
  exact ⟨(cost_sum_of D.coding x.bins _).trans r,(cost_sum_of D.coding x.bins _).trans s⟩

end Grow
end Hex.Honey
