import TwinTypes

/-! Local swaps form an entire first-moment class. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

open scoped Classical

noncomputable def cousins (W : List ℕ) := (words W.length W.sum).filter (twins W)

theorem mem_cousins : L ∈ cousins W ↔ L.length=W.length ∧ L.sum=W.sum ∧ twins W L := by
  rw [cousins,mem_filter,words_iff,and_assoc]

theorem cousin_self (W : List ℕ) : W ∈ cousins W :=
  mem_cousins.mpr ⟨rfl,rfl,twins_self _⟩

theorem cousin_reverse (x : L ∈ cousins W) : L.reverse ∈ cousins W := by
  obtain ⟨a,b,c⟩ := mem_cousins.mp x
  exact mem_cousins.mpr ⟨by simpa using a,by simpa using b,twins_back c a.symm⟩

theorem cousin_insert (h : L ∈ cousins W) (a b : ℕ) :
    box a b L ∈ cousins (box a b W) ∧ box b a L ∈ cousins (box a b W) := by
  obtain ⟨e,s,t⟩ := mem_cousins.mp h
  exact ⟨mem_cousins.mpr ⟨by simp [e],by simp [s],(box_twins e.symm).mpr
    ⟨Or.inl ⟨rfl,rfl⟩,t⟩⟩,
    mem_cousins.mpr ⟨by simp [e],by simp [s,add_comm b a],(box_twins e.symm).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,t⟩⟩⟩

theorem cousin_split (a b : ℕ) (W : List ℕ) :
    cousins (box a b W)=(cousins W).image (box a b) ∪ (cousins W).image (box b a) := by
  ext L
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro h
    obtain ⟨e,s,t⟩ := mem_cousins.mp h
    rw [box_length] at e
    obtain ⟨c,d,V,rfl,f⟩ := has_box e
    obtain ⟨y,z⟩ := (box_twins f.symm).mp t
    rw [box_sum,box_sum] at s
    have g : V ∈ cousins W := mem_cousins.mpr ⟨f,by omega,z⟩
    rcases y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨V,g,rfl⟩
    exact Or.inr ⟨V,g,rfl⟩
  rintro (⟨V,x,rfl⟩|⟨V,x,rfl⟩)
  · exact (cousin_insert x a b).1
  exact (cousin_insert x a b).2

theorem short_cousins (u : W.length≤1) : cousins W={W} := by
  ext L
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := mem_cousins.mp h
    exact (sorted_unique a.symm (fun i j x y => by omega) (fun i j x y => by omega) c).symm
  rintro rfl
  exact cousin_self _

theorem cousins_size (W : List ℕ) : (cousins W).card=2^asym W := by
  suffices ∀ m (L : List ℕ), L.length=m → (cousins L).card=2^asym L from this _ W rfl
  intro m
  induction m using Nat.twoStepInduction with
  | zero | one =>
    intro L h
    have := asym_le L
    rw [short_cousins (by omega),card_singleton,show asym L=0 by omega,pow_zero]
  | more m ih _ =>
    intro L h
    obtain ⟨a,b,V,rfl,t⟩ := has_box h
    have p (a b : ℕ) : ((cousins V).image (box a b)).card=2^asym V :=
      (card_image_of_injective _ fun _ _ e => (box_inj e).2.2).trans (ih V t)
    rw [cousin_split,box_asym]
    by_cases y : a=b
    · subst b;rw [union_idempotent,p,if_pos rfl,Nat.add_zero]
    rw [card_union_of_disjoint,p,p,if_neg y,pow_succ,mul_two]
    refine disjoint_left.mpr ?_
    intro Q u v
    obtain ⟨P,_,rfl⟩ := mem_image.mp u
    obtain ⟨T,_,e⟩ := mem_image.mp v
    exact y (box_inj e).1.symm

theorem cousin_fixed (p : L ∈ cousins W) (s : L.reverse=L) : W=L := by
  obtain ⟨e,_,b⟩ := mem_cousins.mp p
  have v := (palindrome L).mpr s
  have h (i j) (w : i+j+1=W.length) : feeAt L i=feeAt L j := by
    rcases lt_trichotomy i j with u|u|u
    · exact v _ _ u (by omega)
    · rw [u]
    exact (v _ _ u (by omega)).symm
  apply sorted_unique e.symm _ _ b
  · intro i j u y
    have := h i j y
    have := b i j y
    omega
  exact fun i j _ y => (h i j (by omega)).le

end Hex.Honey.Radial