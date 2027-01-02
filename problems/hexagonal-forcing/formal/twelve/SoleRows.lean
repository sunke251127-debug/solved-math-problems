import SoleModels

/-! Two budgets for the outer arms, with or without exchange symmetry. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

abbrev Point := ℕ × ℕ

def strip (n : ℕ) : Finset Point :=
  (range (n+1)).image fun j => (0,j)

def ahead (p : Point) : Point := (p.1+1,p.2)

def simple : ℕ → Finset Point
  | 0 => strip 0
  | n+1 => strip (n+1) ∪ (simple n).image ahead

def paired : ℕ → Finset Point
  | 0 => strip 0
  | 1 => strip 1
  | n+2 => strip (n+2) ∪ (paired n).image ahead

def raised (n : ℕ) := (paired (n+1)).erase (0,0)

theorem strip_mem : (x,y) ∈ strip n ↔ x=0 ∧ y≤n := by
  simp [strip]
  omega

theorem ahead_mem {S : Finset Point} :
    (x,y) ∈ S.image ahead ↔ 0<x ∧ (x-1,y) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,z,g⟩ := mem_image.mp h
    simp only [ahead,Prod.mk.injEq] at g
    rcases g with ⟨rfl,rfl⟩
    simp [z]
  rintro ⟨a,b⟩
  exact mem_image.mpr ⟨_,b,Prod.ext (by simp [ahead];omega) rfl⟩

theorem simple_mem (n x y : ℕ) : (x,y) ∈ simple n ↔ x+y≤n := by
  match n with
  | 0 => rw [simple,strip_mem];omega
  | n+1 => rw [simple,mem_union,strip_mem,ahead_mem,simple_mem n];omega

theorem paired_mem (n x y : ℕ) : (x,y) ∈ paired n ↔ 2*x+y≤n := by
  match n with
  | 0 | 1 => rw [paired,strip_mem];omega
  | n+2 => rw [paired,mem_union,strip_mem,ahead_mem,paired_mem n];omega

theorem raised_mem (n x y : ℕ) :
    (x,y) ∈ raised n ↔ 0<x+y ∧ 2*x+y≤n+1 := by
  rw [raised,mem_erase,paired_mem]
  simp only [ne_eq,Prod.mk.injEq]
  omega

theorem strip_card (n : ℕ) : (strip n).card=n+1 := by
  rw [strip,card_image_of_injective,card_range]
  intro u v h
  exact congrArg Prod.snd h

theorem append_card (n : ℕ) (S : Finset Point) :
    (strip n ∪ S.image ahead).card=S.card+n+1 := by
  have g : Disjoint (strip n) (S.image ahead) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ b c
    have := (strip_mem.mp b).1
    have := (ahead_mem.mp c).1
    omega
  have inj : Function.Injective ahead := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    simpa [ahead] using e
  rw [card_union_of_disjoint g,card_image_of_injective _ inj,strip_card]
  omega

theorem simple_twice (n : ℕ) : 2*(simple n).card=(n+1)*(n+2) := by
  match n with
  | 0 => rw [simple,strip_card]
  | n+1 =>
    rw [simple,append_card]
    have g : (n+1+1)*(n+1+2)=(n+1)*(n+2)+2*(n+2) := by ring
    rw [g,← simple_twice n]
    omega

theorem combined (n : ℕ) :
    2*((paired n).card+(raised n).card)=(n+1)*(n+4) := by
  have valid (k : ℕ) : (raised k).card+1=(paired (k+1)).card :=
    card_erase_add_one (by rw [paired_mem];omega)
  suffices 2*((paired n).card+(paired (n+1)).card)=(n+1)*(n+4)+2 by
    rw [← valid n] at this
    omega
  induction n with
  | zero => rw [paired,paired,strip_card,strip_card]
  | succ n ih =>
    change 2*((paired (n+1)).card+(paired (n+2)).card)=(n+1+1)*(n+1+4)+2
    have split : paired (n+2)=strip (n+2) ∪ (paired n).image ahead := by rw [paired]
    rw [split,append_card]
    have g : (n+1+1)*(n+1+4)=(n+1)*(n+4)+2*(n+3) := by ring
    rw [g]
    omega

theorem paired_card (n : ℕ) : (paired n).card=(n+2)^2/4 := by
  match n with
  | 0 | 1 => rw [paired,strip_card]; decide
  | n+2 =>
    rw [paired,append_card,paired_card n,show (n+2+2)^2=(n+2)^2+4*(n+3) by ring]
    omega

end Shores.Single
end Hex.Honey
