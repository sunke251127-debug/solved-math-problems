import DuoTransfer
import DirectDouble
import TrineCore
import TrineSmall

/-! An all-orders rigidity theorem. This part is independent of
the enumeration and of the matrix of compatible placements. -/
namespace Hex.Honey
open Finset Grow
set_option autoImplicit false
variable {A B : Finset Pt} {k n : ℕ}

def NegativeMinimum (k : ℕ) (A : Finset Pt) :=
  Optimal A k ∧ ∃ D : World, D.A=A ∧ D.losses.Nonempty

theorem negative_asymmetric (hk : 1≤k) (a : NegativeMinimum k A) : Asymmetric A := by
  obtain ⟨p,D,rfl,t⟩ := a
  have v : 3≤k := by
    by_contra! h
    have b := (D.low_forks p hk (by omega)).2
    rw [b] at t
    exact not_nonempty_empty t
  intro g e x
  rw [← g.action]
  exact D.rigid_loss trine_tables v p t g.chart (by rw [funext g.action];exact e) x

theorem negative_no_flip (hk : 1≤k) (a : NegativeMinimum k A) :
    ¬ParityMotion true A A := (negative_asymmetric hk a).no_flip

theorem Congruent.keeps_negative (p : Congruent A B) (hk : 1≤k)
    (h : NegativeMinimum k A) : NegativeMinimum k B := by
  obtain ⟨a,D,rfl,t⟩ := h
  have v : 3≤k := by
    by_contra! w
    rw [(D.low_forks a hk (by omega)).2] at t
    exact not_nonempty_empty t
  have u := p.convey a
  obtain ⟨c,F,e⟩ := p
  obtain ⟨M,m⟩ := u.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr u.1,m⟩
  obtain ⟨⟨i,g⟩,z⟩ := t
  obtain ⟨j,r⟩ := World.place_area (D:=D) (E:=E) e i
  exact ⟨u,E,rfl,⟨_,World.place_loss (E:=E) e trine_tables v a u r z⟩⟩

theorem negative_direct (hk : 1≤k) (c : CountsClasses (NegativeMinimum k) n) :
    DirectCount (NegativeMinimum k) (2*n) :=
  c.doubled (fun p a => p.keeps_negative hk a) (fun _ a => negative_no_flip hk a)

theorem negative_ten_direct (c : CountsClasses NegativeTen n) :
    DirectCount NegativeTen (2*n) :=
  negative_direct (by decide : 1≤10) c

end Hex.Honey
