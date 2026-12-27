import ClusterWidth
import ExactWidth

/-! Exact treewidth at minimum outer area, including arbitrary
numbers of interior cells and the two exceptional parameters. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

variable {k j h w : ℕ} {q : Pt}

theorem separated_wheels (hk : 2 ≤ k) (a : Hexagonal A) (m : HasPerfect A) (b : forcing A=k)
    (s : (outerLayer A).card=H k) (u : p ∈ enclosed A A) (v : q ∈ enclosed A A) (ne : p ≠ q) :
    Disjoint (verts (wheel p)) (verts (wheel q)) := by
  obtain ⟨M,t⟩ := m
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a,t⟩
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  have z : D.A.card=H k+(enclosed A A).card := by change A.card=_;omega
  have l : Lower (OrderStates D.le) k := b ▸ D.firm (witness_iff D.A)
  obtain ⟨i,r,one,_⟩ := D.outer_centres hk l z (in_enclosed.mp u).1 (in_enclosed.mp u).2
  obtain ⟨j,e,_,_⟩ := D.outer_centres hk l z (in_enclosed.mp v).1 (in_enclosed.mp v).2
  have diff : i ≠ j := by
    rintro rfl
    have x : p ∈ enclosed D.A (D.room i.val) :=
      in_enclosed.mpr ⟨by rw [r];exact in_wheel.mpr (.inl rfl),(in_enclosed.mp u).2⟩
    have y : q ∈ enclosed D.A (D.room i.val) :=
      in_enclosed.mpr ⟨by rw [e];exact in_wheel.mpr (.inl rfl),(in_enclosed.mp v).2⟩
    exact ne (card_le_one.mp one.le _ x _ y)
  rw [← r,← e]
  exact D.terminals.sep diff

theorem tight_width (hk : 1 ≤ k) (a : Hexagonal A) (m : HasPerfect A) (b : forcing A=k)
    (s : (outerLayer A).card=H k) :
    treewidth A = if (enclosed A A).card=0 then (if k=1 then 2 else 3) else 4 := by
  split
  next h =>
    have d : (enclosed A A).card+(outerLayer A).card=A.card :=
      card_filter_add_card_filter_not (s:=A) (Wrapped A)
    simpa only [b] using optimal_width a m (by rw [b];omega)
  next h =>
    have big : 2 ≤ k := by
      by_contra n
      have y := inner_cap_bound hk a m b s
      rw [show k=1 by omega,show innerLimit 1=0 by decide] at y
      omega
    refine le_antisymm ((flat_iff_holeFree.mpr a).isolated_width ?_)
      (width_four (card_pos.mp (Nat.pos_of_ne_zero h)))
    intro x u y v adj
    have z := apart_cells (separated_wheels big a m b s u v adj.ne)
    exact disjoint_left.mp z (in_wheel.mpr (.inr adj)) (in_wheel.mpr (.inl rfl))

theorem tight_profile (hk : 1 ≤ k) (h j w : ℕ) :
    (∃ A : Finset Pt, Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧ (outerLayer A).card=H k ∧
      A.card=h ∧ (enclosed A A).card=j ∧ treewidth A=w) ↔
    j ≤ innerLimit k ∧ h=H k+j ∧ w=(if j=0 then (if k=1 then 2 else 3) else 4) := by
  constructor
  · rintro ⟨A,a,m,b,s,rfl,rfl,rfl⟩
    have d : (enclosed A A).card+(outerLayer A).card=A.card :=
      card_filter_add_card_filter_not (s:=A) (Wrapped A)
    exact ⟨inner_cap_bound hk a m b s,by omega,tight_width hk a m b s⟩
  rintro ⟨l,rfl,rfl⟩
  obtain ⟨A,a,m,b,s,rfl⟩ := (outer_exact hk _).mpr l
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  exact ⟨A,a,m,b,s,by omega,rfl,tight_width hk a m b s⟩

end Hex.Honey
