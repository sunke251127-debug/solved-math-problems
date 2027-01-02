import TideStats
import TideTwo

/-! An inverse theorem independent of the order, the area and the coordinates. Three numbers from the volume histogram suffice. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

abbrev Totals := ℕ × ℕ × ℕ
abbrev Parameters := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def totals (A : Finset Pt) : Totals :=
  ((entries A).toNat,(regular A).toNat,(read A 2).card)

def decode (s : Totals) : Parameters :=
  let z := s.2.1/2
  let neg := if s.1<2*z+2*((z-3)/4) then 1 else 0
  let k := z-neg
  let n := s.1-2*k
  let d := n-2*((k-3)/4)
  let v := s.2.2+n-2*k
  (k,d,neg,s.2.2,2*k-s.2.2-v,v)

theorem decoding {d b v l g : ℕ} (hk : 3≤k) (u : d≤2)
    (m : l≤1) (w : 0<l → (k-3)%4=3)
    (c : g+b+v=2*k) (f : g+2*((k-3)/4)+d=2*k+v) :
    decode (2*k+2*((k-3)/4)+d,2*k+2*l,g)=(k,d,l,g,b,v) := by
  have y : (2*k+2*l)/2=k+l := by omega
  have h : (if 2*k+2*((k-3)/4)+d<2*(k+l)+2*((k+l-3)/4) then 1 else 0)=l := by
    rcases (show l=0 ∨ l=1 from by omega) with rfl|rfl
    · rw [if_neg (by omega)]
    · have := w (by decide)
      rw [if_pos (by omega)]
  have b₁ : k+l-l=k := Nat.add_sub_cancel ..
  have b₂ : 2*k+2*((k-3)/4)+d-2*k=2*((k-3)/4)+d := by omega
  have b₃ : g+(2*((k-3)/4)+d)-2*k=v := by omega
  have b₄ : 2*k-g-v=b := by omega
  have b₅ : 2*((k-3)/4)+d-2*((k-3)/4)=d := by omega
  simp only [decode,y,h,b₁,b₂,b₃,b₄,b₅]

theorem recover_parameters (hk : 3≤k) (a : Optimal D.A k) :
    decode (totals D.A)=(k,(∑ j,(D.figures j).D),D.losses.card,
      (D.forks 1).card,(D.forks 2).card,(D.forks 3).card) := by
  obtain ⟨x,y,z⟩ := D.end_tally hk a
  obtain ⟨m,n⟩ := D.negative_once hk a
  have r := decoding hk z m (fun p => n (card_pos.mp p)) x y
  rw [totals,entries_eq hk a,regular_eq hk a,two_count hk a]
  convert r using 2

theorem recover_order {l : ℕ} (hk : 3≤k) (a : Optimal D.A k)
    (hl : 3≤l) (b : Optimal E.A l) (s : totals D.A=totals E.A) : k=l := by
  have q := congrArg decode s
  rw [recover_parameters hk a,recover_parameters hl b] at q
  exact (Prod.mk.inj q).1

end Shores

end Hex.Honey
