import ShoreOrders
import ShortFork

/-! Read the degree, the deficit and the clipped area without relying on an accidental order of equal-sized regions. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

variable {x : Frame} {w : List ℕ} {r c d b : ℕ}

theorem length_at (z : Realizes D x) (a : Optimal D.A 10) :
    Fintype.card D.Area=x.1.length := by
  obtain ⟨P,h⟩ := z
  have v := congrArg Multiset.card (profiles_read P a h)
  simpa only [profiles,decorated,Multiset.card_map,Multiset.coe_card,List.length_map,
    List.length_range,← Finset.card_def,card_univ] using v

def RowAt (x : Frame) (p : ℕ) :=
  let u := atSize x.1 p
  (u,degree p x.2,cost p x.2,ports u,defect u)

noncomputable def state (D : World) (i : D.Area) :=
  (i.val.card,(D.joint i).card,(D.demand i).toNat,(D.figures i).q,(D.figures i).D)

theorem state_at (P : Numbering D x.1) (h : stack x.2=actualBook P)
    (a : Optimal D.A 10) (i : D.Area) : state D i=RowAt x (P.idx i) := by
  obtain ⟨_,s,l⟩ := labels D (by decide) a i
  simp only [state,RowAt,P.cell,degree_read P a h,← cost_read P a h,Int.toNat_natCast,s,l]

theorem state_of (z : Realizes D x) (a : Optimal D.A 10) (i : D.Area) :
    ∃ p < x.1.length, state D i=RowAt x p := by
  obtain ⟨P,h⟩ := z
  exact ⟨_,P.loc i,state_at (x:=x) P h a i⟩

theorem state_exists (z : Realizes D x) (a : Optimal D.A 10) (h : r < x.1.length) :
    ∃ i : D.Area, state D i=RowAt x r := by
  obtain ⟨P,g⟩ := z
  obtain ⟨i,rfl⟩ := P.full r h
  exact ⟨i,state_at (x:=x) P g a i⟩

theorem state_iff {v q : ℕ} (a : Optimal D.A 10) :
    state D i=(c,d,b,q,v) ↔
      i.val.card=c ∧ (D.joint i).card=d ∧ D.demand i=(b:ℤ) ∧
        (D.figures i).q=q ∧ (D.figures i).D=v := by
  have := D.demand_pos (by decide) a i
  simp only [state,Prod.mk.injEq]
  omega

end Hex.Honey.Books
