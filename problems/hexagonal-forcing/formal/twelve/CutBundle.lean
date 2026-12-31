import CutSpread

/-! Bundle connected pieces over distinct pins, with their sizes read from a fixed weight function. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}
variable {R : Finset Pt} {L : Pt → Finset Pt}

structure Bundle (A K R : Finset Pt) (L : Pt → Finset Pt) (w : Pt → ℕ) : Prop where
  sub : K ⊆ A
  linked : Meets K
  pins : R ⊆ K
  leg : ∀ p ∈ R, Pendant A (L p) p
  off : ∀ p ∈ R, Disjoint (L p) K
  sep : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (L p) (L q)
  cover : ∀ x ∈ A, x ∉ K → ∃ p ∈ R, x ∈ L p
  mass : ∀ p ∈ R, (L p).card+1=w p
  zero : ∀ p ∈ K, p ∉ R → 1=w p

noncomputable def retract (R : Finset Pt) (L : Pt → Finset Pt) (x : Pt) : Pt :=
  if h : ∃ p ∈ R, x ∈ L p then h.choose else x

theorem Bundle.hit (a : Bundle A K R L w) (i : p ∈ R) (j : x ∈ L p) :
    retract R L x=p := by
  have z : ∃ q ∈ R, x ∈ L q := ⟨p,i,j⟩
  rw [retract,dif_pos z]
  exact Classical.byContradiction fun d => disjoint_left.mp (a.sep _ z.choose_spec.1 _ i d) z.choose_spec.2 j

theorem Bundle.home (a : Bundle A K R L w) (i : x ∈ K) : retract R L x=x := by
  refine dif_neg ?_
  rintro ⟨p,v,s⟩
  exact disjoint_left.mp (a.off p v) s i

theorem Bundle.onto (a : Bundle A K R L w) (i : x ∈ A) : retract R L x ∈ K := by
  by_cases t : x ∈ K
  · rwa [a.home t]
  obtain ⟨p,u,s⟩ := a.cover x i t
  rw [a.hit u s]
  exact a.pins u

theorem Bundle.within (a : Bundle A K R L w)
    (j : x ∈ fibre A (retract R L) p) : x=p ∨ (p ∈ R ∧ x ∈ L p) := by
  obtain ⟨i,f⟩ := in_fibre.mp j
  by_cases t : x ∈ K
  · exact .inl ((a.home t).symm.trans f)
  obtain ⟨q,s,v⟩ := a.cover x i t
  have g := (a.hit s v).symm.trans f
  exact .inr (g ▸ show q ∈ R ∧ x ∈ L q from ⟨s,v⟩)

theorem Bundle.with_leg (a : Bundle A K R L w) (i : p ∈ R) :
    fibre A (retract R L) p=insert p (L p) := by
  have b := a.leg p i
  ext x
  rw [mem_insert]
  constructor
  · intro j
    exact (a.within j).imp_right And.right
  rintro (rfl|j)
  · exact in_fibre.mpr ⟨b.outside,a.home (a.pins i)⟩
  exact in_fibre.mpr ⟨b.sub j,a.hit i j⟩

theorem Bundle.bare (a : Bundle A K R L w) (i : p ∈ K) (n : p ∉ R) :
    fibre A (retract R L) p={p} := by
  ext x
  rw [mem_singleton]
  constructor
  · exact fun j => (a.within j).resolve_right (fun h => n h.1)
  rintro rfl
  exact in_fibre.mpr ⟨a.sub i,a.home i⟩

end Pendants
end Hex.Honey
