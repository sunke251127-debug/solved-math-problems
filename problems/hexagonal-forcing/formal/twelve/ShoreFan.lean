import ShoreSpine
import NinthBalance

/-! A three-region row determines the two zero ports and the exact credit on each of the three clips. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

variable {u : D.Gate} {r : D.Area} {c l m w : ℕ}

theorem zeros (a : Optimal D.A 10) (x : D.JoinAt j i t) (y : D.JoinAt j r u)
    (ne : t≠u) (n : (D.joint j).card=2) (d : D.demand j=2) :
    t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j := by
  have e : D.joint j={t,u} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset x.joint (singleton_subset_iff.mpr y.joint)) (by simp [n,ne])
  have b := D.joint_cost_two (by decide) a e ne
  have g : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have h := D.debit_range (by decide) g z (D.at_area.mpr x.parent)
  have f := D.debit_range (by decide) g z (D.at_area.mpr y.parent)
  rw [debit,x.count] at h
  rw [debit,y.count] at f
  exact ⟨mem_filter.mpr ⟨x.joint,by omega⟩,mem_filter.mpr ⟨y.joint,by omega⟩⟩

abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ

def FanRow (x : Frame) (j i r : ℕ) (z a b : Shape) :=
  x.1.length=3 ∧ j < 3 ∧ i < 3 ∧ r < 3 ∧ j≠i ∧ j≠r ∧ i≠r ∧
    RowAt x j=z ∧ RowAt x i=a ∧ RowAt x r=b

theorem fan_rows {x : Frame} {z v b : Shape} {J I R : ℕ} (a : Optimal D.A 10)
    (e : Realizes D x) (s : FanRow x J I R z v b) (f : z.2.1=2) :
    ∃ (j i r : D.Area) (t u : D.Gate), D.JoinAt j i t ∧ D.JoinAt j r u ∧ t≠u ∧
      state D j=z ∧ state D i=v ∧ state D r=b := by
  obtain ⟨c,jh,ih,rh,ji,jr,ir,p,q,o⟩ := s
  have C : Fintype.card D.Area=3 := (length_at e a).trans c
  obtain ⟨P,y⟩ := e
  obtain ⟨j,ej⟩ := P.full J (by omega)
  obtain ⟨i,ei⟩ := P.full I (by omega)
  obtain ⟨r,er⟩ := P.full R (by omega)
  have h := state_at (x:=x) P y a
  rw [← ej,← h] at p
  rw [← ei,← h] at q
  rw [← er,← h] at o
  rw [← p] at f
  change (D.joint j).card=2 at f
  obtain ⟨t,ht,u,hu,ne⟩ := one_lt_card.mp (show 1<(D.joint j).card by omega)
  obtain ⟨g,h,x₁,x₂,_,all⟩ := D.join_two (by decide) a C ht hu ne
  have choose (b : D.Area) (l : P.idx b≠J) : b=g ∨ b=h := by
    have m : b ∈ ({g,h,j} : Finset D.Area) := by rw [all];simp
    have n : b≠j := by rintro rfl;contradiction
    simpa [n] using m
  have b : i≠r := by rintro rfl;omega
  rcases choose i (by omega) with rfl|rfl <;> rcases choose r (by omega) with rfl|rfl
  · exact (b rfl).elim
  · exact ⟨_,_,_,_,_,x₁,x₂,ne,p,q,o⟩
  · exact ⟨_,_,_,_,_,x₂,x₁,ne.symm,p,q,o⟩
  exact (b rfl).elim

end Hex.Honey.Books
