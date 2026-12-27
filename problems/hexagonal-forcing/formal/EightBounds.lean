import ColdBounds
import EightLong

/-! The eight-end root. Only the two admissible 128-row clips
can be sharp, with distinct hues on all activated columns. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

def Fits (i : D.Area) (K : Finset D.Gate) :=
  (D.figures i).q=8 ∧ (D.rows i).card=128 ∧ D.UniqueOn K

def SharpCorner (i : D.Area) (K : Finset D.Gate) :=
  let b := 2*(Y K.card ((D.zeroPorts i).card/2)).sum
  b ≤ D.cornerSum i K ∧ (D.cornerSum i K=b ↔ D.Fits i K)

theorem wide_strict (a : D.WideEight i) (p : D.zeroPorts i=∅) (q : K ⊆ D.joint i) :
    2*(Y K.card 0).sum < D.cornerSum i K := by
  obtain ⟨m,e,z,b⟩ := a
  by_cases n : 2 ≤ K.card
  · have h := D.cold_bound i K
    rw [D.baseline_eq q,p] at h
    simp only [inter_empty,card_empty,sdiff_empty,baseWeight,Nat.sub_zero,pow_zero,one_mul] at h
    exact (wide_price _ n).trans_le ((Nat.mul_le_mul_right _ m).trans h)
  rw [D.no_odd q p]
  rcases (show K.card=0 ∨ K.card=1 by omega) with h|h
  · rw [card_eq_zero.mp h,D.cash,card_empty]
    change 128 < _
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp h
  specialize b _ (q (mem_singleton_self _))
  have := D.cash_one i u
  rw [card_singleton]
  change 1616 < _
  omega

theorem eight_bound (w : (D.figures i).q=8) (p : (D.zeroPorts i).card=0)
    (a : D.ShortEight i ∨ D.WideEight i) (q : K ⊆ D.joint i) :
    D.SharpCorner i K := by
  unfold SharpCorner
  dsimp only
  rw [p,show 0/2=0 by decide]
  have f := card_eq_zero.mp p
  rcases a with a|a
  · rw [D.no_odd q f,Fits,and_iff_right w,and_iff_right a.1]
    exact a.test q
  have l := D.wide_strict a f q
  obtain ⟨_,_,m,_⟩ := a
  exact ⟨l.le,iff_of_false l.ne' (fun g => by have := g.2.1;omega)⟩

end Hex.Honey.World
