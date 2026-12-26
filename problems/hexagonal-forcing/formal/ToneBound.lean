import OnePay
import HubPay
import ContactCount

/-! Select the cheaper colour in an ordinary region. In a non-root
hourglass, select the colour of the terminal toward the root. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

def Saves (o i : D.Area) (r : D.Area → ℕ) (c : Bool) :=
  if i ∈ D.hubs ∧ i ≠ o then
    ∃ j, r j < r i ∧ ∃ b ∈ D.ports c i, b ∈ D.sites j
  else (D.openCells i c).card ≤ (D.openCells i (!c)).card

theorem picking (o : D.Area) :
    ∃ r : D.Area → ℕ, ∃ p : D.Area → Bool, ∀ i, D.Saves o i r (p i) := by
  obtain ⟨r,t⟩ := D.split.to_root o
  have h (i : D.Area) : ∃ c, D.Saves o i r c := by
    by_cases e : i ∈ D.hubs ∧ i ≠ o
    · obtain ⟨v,z,j,g,l⟩ := t i e.2
      have b := (D.near i v).mpr z
      have u := (D.near j v).mpr g
      have w := mem_union.mp ((Finset.ext_iff.mp (D.both true) v.val).mpr v.property)
      have ex (c) (n : v.val ∈ D.starts c) : D.Saves o i r c := by
        rw [Saves,if_pos e]
        exact ⟨j,l,v.val,D.atPort.mpr ⟨b,n⟩,u⟩
      exact w.elim (fun n => ⟨_,ex true n⟩) (fun n => ⟨_,ex _ n⟩)
    simp only [Saves, if_neg e]
    rcases le_total (D.openCells i true).card (D.openCells i false).card with m|m
    · exact ⟨true,m⟩
    · exact ⟨false,m⟩
  choose p h using h
  exact ⟨r,p,h⟩

theorem region_payment (a : D.Separated) {o : D.Area} {r : D.Area → ℕ}
    {p : D.Area → Bool} (u : D.Saves o i r (p i)) :
    2*(D.billSet p r i).card+8*D.innerArea i+6 ≤
      2*(D.figures i).q+4*(D.figures i).D+(if i=o ∧ o ∈ D.hubs then 2 else 0) := by
  have add : 4+2*D.innerArea i ≤ (D.figures i).q+(D.figures i).D ∧
      2*D.innerArea i ≤ (D.figures i).D := D.bill i
  by_cases y : (D.figures i).y=0
  · by_cases m : i ∈ D.hubs ∧ i ≠ o
    · obtain ⟨q,d⟩ := D.atHub.mp m.1
      rw [Saves,if_pos m] at u
      obtain ⟨j,n,b,v,z⟩ := u
      have := D.hub_single a m.1 v z (p:=p) (r:=r) n
      omega
    rw [Saves,if_neg m] at u
    have e : (D.openCells i (p i)).card+(D.openCells i (!(p i))).card=(D.figures i).x := by
      cases p i
      · rw [add_comm];exact D.open_total a i y
      · exact D.open_total a i y
    have b := D.pay_single a y p r
    by_cases h : i ∈ D.hubs
    · have w : i=o := by_contra (fun z => m ⟨h,z⟩)
      rw [if_pos (show i=o ∧ o ∈ D.hubs from ⟨w,w ▸ h⟩)]
      obtain ⟨q,d⟩ := D.atHub.mp h
      have := ((D.figures i).shape_four q d).1
      omega
    have l : (D.figures i).x+8*D.innerArea i+6 ≤ 2*(D.figures i).q+4*(D.figures i).D :=
      ((D.sector i).contact_bill y (D.two_hues a i) (mt D.atHub.mpr h)).2
    omega
  have w := D.pay_double y p r
  have q : (D.figures i).q=2 := ((D.sector i).double_case y).2.2.1
  omega

theorem all_payments (a : D.Separated) (o : D.Area) :
    forcing D.A+4*(∑ i,D.innerArea i)+2*Fintype.card D.Area+1 ≤
      Fintype.card D.Gate+2*(∑ i,(D.figures i).D)+(if o ∈ D.hubs then 1 else 0) := by
  letI : Nonempty D.Area := ⟨o⟩
  obtain ⟨r,p,t⟩ := D.picking o
  have v := D.forced_sum a p r
  have e := sum_le_sum (s:=univ) fun i _ => D.region_payment a (p:=p) (t i)
  have u : (∑ i : D.Area, if i=o ∧ o ∈ D.hubs then 2 else 0) =
      if o ∈ D.hubs then 2 else 0 := by
    by_cases g : o ∈ D.hubs <;> simp [g]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,u] at e
  simp only [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at e
  have := D.total_ends
  split_ifs at * <;> omega


end Hex.Honey.World
