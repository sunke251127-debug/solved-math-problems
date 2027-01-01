import LeadFloor
import RadialTable

/-! Finite checks for domino endpoints and for a repeatable two-ended piece. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial

open Frontier QuotientData
variable {h n m d : ℕ} {T : QuotientData h n m d} {B : List Pt}
  {S : Finset Pt} {i : Fin m}

theorem domino (ls : T.toLayout.lists B) {p q : Pt} (adj : Adj p q)
    (who : S={p,q}) (sub : S ⊆ B.toFinset)
    (mark : ∀ v ∈ B, ∀ j : I, corner v j ∈ verts S ↔ T.block (corner v j)=i) :
    T.Socket S i := by
  have eq := T.toLayout.exact_cells ls
  refine ⟨by rw [who];exact flat_pair adj,?_,?_⟩
  · intro v m
    rw [eq,← live_repr]
    exact verts_mono sub m
  intro v l
  rw [eq,← live_repr] at l
  obtain ⟨p,w,x⟩ := mem_verts.mp l
  obtain ⟨j,rfl⟩ := mem_corners.mp x
  exact mark _ (List.mem_toFinset.mp w) j

theorem two_choices {R : Matrix m} {a z k : ℕ} {X Y : List (Row m)}
    (s : simple R i false) (q : ∀ j ∉ decode m a, j=i)
    (base : Floor R (fullMask m) z (k-1) X=true) (extra : Floor R a z k Y=true) :
    Discounts R z (fun g => k-debit (g i)) := by
  intro g
  cases e : g i
  · exact ⟨fullMask m,X,by simp,by simpa [debit,e] using base⟩
  refine ⟨a,Y,?_,by simpa [debit,e] using extra⟩
  intro j p
  rw [q _ p]
  exact ⟨s,e⟩

theorem assembled {R : Matrix m} {a z k : ℕ} {p : Row m} {X Y : List (Row m)}
    (valid : R.valid X=true) (e : X=p::Y)
    (first : p.free=a ∧ p.pending=z ∧ k≤Poly.first p.answer) : Floor R a z k X=true := by
  subst X
  rw [Floor,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨first,valid⟩

end Radial
end Hex.Honey
