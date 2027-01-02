import EstuaryLimit
import HarborPairs
import EstuaryCollision

/-! The first failure of reconstruction. This is a statement about drawings, with equality of directed counts at every size and actual distinct weighted trees. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

open Shores

theorem reading_iff (l : 3≤k) (u : k≤13) (a : Optimal D.A k) (b : Optimal E.A k) :
    CommonTree D E ↔ ∀ m ∈ readings k, (read D.A m).card=(read E.A m).card := by
  rw [(by_order l u).1 a b]
  simp_rw [exact_count (D:=D) l a,exact_count (D:=E) l b]

theorem complete_iff (l : 3≤k) (u : k≤13) (a : Optimal D.A k) (b : Optimal E.A k) :
    CommonTree D E ↔ ∀ m, (read D.A m).card=(read E.A m).card := by
  rw [(by_order l u).2 a b,funext_iff]
  simp_rw [exact_count (D:=D) l a,exact_count (D:=E) l b]

theorem before (l : 3≤k) (u : k≤13) : ¬Confusion k := by
  rintro ⟨D,E,p,q,t,b⟩
  exact b ((complete_iff l u p q).mpr t)

theorem failure (c : Harbors.Collision A B k) : Confusion k := by
  obtain ⟨p,q,r,_,_,h⟩ := c
  obtain ⟨M,t⟩ := p.2.1
  obtain ⟨N,w⟩ := q.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr p.1,t⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr q.1,w⟩
  exact ⟨D,E,p,q,r,h D E rfl rfl⟩

theorem recurring (n : ℕ) : Confusion (14+4*n) := by
  obtain ⟨_,_,_,_,c,_⟩ := Harbors.two_at_every_step n
  exact failure c

theorem threshold : IsLeast {k : ℕ | 3≤k ∧ Confusion k} 14 := by
  refine ⟨⟨by decide,failure Harbors.first_pair⟩,?_⟩
  rintro k ⟨l,c⟩
  by_contra! u
  exact before l (by omega) c

theorem first_double : IsLeast {k : ℕ | 3≤k ∧ Harbors.Double k} 14 := by
  refine ⟨⟨by decide,Harbors.two_at_every_step 0⟩,?_⟩
  rintro k ⟨l,A,B,C,F,c,_⟩
  exact threshold.2 (show k ∈ {k : ℕ | 3≤k ∧ Confusion k} from ⟨l,failure c⟩)

end Estuary

end Hex.Honey.Books
