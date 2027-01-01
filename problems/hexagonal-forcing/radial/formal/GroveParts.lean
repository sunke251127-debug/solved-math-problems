import GroveTall

/-! A cover by rows with explicit positive subtree sizes and five possibly empty child slots. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
abbrev Rows := Multiset (Multiset ℕ)
def shorts (h : ℕ) (U : Multiset ℕ) := (U.map (shortRow h)).sum
def talls (h : ℕ) (K : Rows) := (K.map (tallRow h)).sum

def RangeOK (h : ℕ) (U : Multiset ℕ) (K : Rows) :=
  (∀ j ∈ U, 0<j ∧ times j<h) ∧ (∀ C ∈ K, C.card=5 ∧ unitWidth (node C)<h)

theorem Core.parts (p : Core D r k) (F : Finset D.Area) (o : r ∉ F) :
    ∃ (U : Multiset ℕ) (K : Rows), RangeOK D.A.card U K ∧
      ∑ i ∈ F, line D i=shorts D.A.card U+talls D.A.card K := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,0,by simp [RangeOK,shorts,talls]⟩
  | @insert i F d ih =>
    rw [mem_insert,not_or] at o
    obtain ⟨U,K,⟨um,km⟩,s⟩ := ih o.2
    rw [sum_insert d,s]
    have j := Ne.symm o.1
    rcases p.kind j with ⟨w,f,t,g⟩|⟨w,f,t⟩
    · obtain ⟨a,b,c,z⟩ := p.short j w f t g
      refine ⟨a ::ₘ U,K,⟨?_,km⟩,?_⟩
      · intro v r
        rcases Multiset.mem_cons.mp r with rfl|m
        · exact ⟨b,c⟩
        exact um _ m
      rw [z,shorts,shorts,Multiset.map_cons,Multiset.sum_cons,add_assoc]
    obtain ⟨C,l,y,z⟩ := p.tall j w f t
    refine ⟨U,C ::ₘ K,⟨um,?_⟩,?_⟩
    · intro v r
      rcases Multiset.mem_cons.mp r with rfl|m
      · exact ⟨l,y⟩
      exact km _ m
    simp only [z,talls,Multiset.map_cons,Multiset.sum_cons]
    ac_rfl

theorem Core.ledger (p : Core D r k) :
    ∃ U K, RangeOK D.A.card U K ∧
      book D=line D r+(shorts D.A.card U+talls D.A.card K) := by
  obtain ⟨U,K,a,b⟩ := p.parts (univ.erase r) (notMem_erase _ _)
  refine ⟨U,K,a,?_⟩
  unfold book
  rw [← add_sum_erase _ _ (mem_univ r),b]

end Forests
end Hex.Honey
