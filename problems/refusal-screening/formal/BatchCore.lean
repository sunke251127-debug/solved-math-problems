import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt

/-! Certificate systems of finite rank, with two globally fixed failures.
A final union H is charged only for new labels H \ P in batch two.
All labels have natural number names. -/

namespace Screening.BatchTwo
open Finset
abbrev F := Finset ℕ
abbrev Fam := F → Prop

def Safe (G : Fam) : Prop :=
  ∀ R : F, R.card ≤ 2 → ∃ C, G C ∧ Disjoint C R

def Rank (G : Fam) (n : ℕ) : Prop := ∀ C, G C → C.card ≤ n

def Two (G : Fam) (b : ℕ) : Prop :=
  ∃ P : F, ∀ R : F, R ⊆ P → R.card ≤ 2 →
    ∃ H : F, P ⊆ H ∧ H.card ≤ b ∧
      ∀ D : F, D.card ≤ 2 → D ∩ P = R →
        ∃ C, G C ∧ C ⊆ H ∧ Disjoint C D

def L (n d : ℕ) := n / (d+1) + 1

structure Select (G : Fam) (P X : F) : Prop where
  sub : X ⊆ P
  existsC : ∃ C, G C ∧ C ⊆ P
  miss : ∀ x, x ∉ X → ∃ C, G C ∧ C ⊆ P ∧ x ∉ C

structure Core (G : Fam) (P X : F) (n d : ℕ) : Prop extends Select G P X where
  size : X.card ≤ n
  cost : P.card ≤ L n d * n
  near : ∀ C, G C → (X \ C).card ≤ d

variable {G : Fam} {n d t : ℕ} {P X : F}

theorem refineChoice (r : Rank G n) (a : Select G P X)
    (h : X.card < (d+1)*(t+1)) :
    ∃ Q Y, Select G Q Y ∧ Y ⊆ X ∧ Q.card ≤ P.card+t*n ∧
          ∀ C, G C → (Y \ C).card ≤ d := by
  induction t generalizing P X with
  | zero =>
    refine ⟨P,X,a,by rfl,by simp,fun C _ => ?_⟩
    have l := card_le_card (sdiff_subset (s:=X) (t:=C))
    simp only [Nat.zero_add, Nat.mul_one] at h
    omega
  | succ t ih =>
    by_cases p : ∀ C, G C → (X \ C).card ≤ d
    · exact ⟨P,X,a,by rfl,Nat.le_add_right _ _,p⟩
    push Not at p
    obtain ⟨C,hc,large⟩ := p
    have small : (X ∩ C).card < (d+1)*(t+1) := by
      have eq := card_sdiff_add_card_inter X C
      rw [Nat.mul_add _ (t+1) 1, Nat.mul_one] at h
      omega
    have a' : Select G (P ∪ C) (X ∩ C) := by
      refine ⟨fun _ y => mem_union_left _ (a.sub (mem_inter.mp y).1),
              ⟨C,hc,subset_union_right⟩,fun x hx => ?_⟩
      by_cases u : x ∈ C
      · obtain ⟨D,gd,ds,dn⟩ := a.miss x fun xm => hx (mem_inter.mpr ⟨xm,u⟩)
        exact ⟨D,gd,Subset.trans ds subset_union_left,dn⟩
      · exact ⟨C,hc,subset_union_right,u⟩
    obtain ⟨Q,Y,g,b,c,j⟩ := ih a' small
    refine ⟨Q,Y,g,Subset.trans b inter_subset_left,?_,j⟩
    have m := card_union_le P C
    have u := r C hc
    rw [Nat.succ_mul]
    omega

theorem compress (r : Rank G n) (ex : ∃ C, G C) (d : ℕ) :
    ∃ P X, Core G P X n d := by
  obtain ⟨C,g⟩ := ex
  have h : Select G C C := ⟨by rfl,⟨C,g,by rfl⟩,fun _ x => ⟨C,g,by rfl,x⟩⟩
  have u := r C g
  obtain ⟨P,X,a,sub,b,c⟩ :=
    refineChoice r h (lt_of_le_of_lt u (Nat.lt_mul_div_succ (b:=d+1) n (by omega)))
  refine ⟨P,X,a,(card_le_card sub).trans u,?_,c⟩
  unfold L
  rw [Nat.succ_mul]
  omega

def rest (G : Fam) (P : F) (x : ℕ) : Fam :=
  fun T => ∃ C, G C ∧ x ∉ C ∧ T = C \ P

theorem residual (r : Rank G n) (a : Core G P X n d) (x : ℕ) :
    Rank (rest G P x) (n-X.card+d) := by
  rintro _ ⟨C,g,_,rfl⟩
  have m := a.near C g
  have i : X ∩ C ⊆ C ∩ P := by
    intro y h
    exact mem_inter.mpr ⟨(mem_inter.mp h).2,a.sub (mem_inter.mp h).1⟩
  have z := card_le_card i
  have s := card_sdiff_add_card_inter X C
  have t' := card_sdiff_add_card_inter C P
  have k := r C g
  omega

theorem avoid (g : Safe G) (P : F) (x y : ℕ) :
    ∃ T, rest G P x T ∧ rest G P y T ∧ y ∉ T := by
  obtain ⟨C,h,u⟩ := g {x,y} (by
    have j := card_insert_le x {y}
    simpa using j)
  have m : x ∉ C := fun q => disjoint_left.mp u q (by simp)
  have l : y ∉ C := fun q => disjoint_left.mp u q (by simp)
  exact ⟨C \ P,⟨C,h,m,rfl⟩,⟨C,h,l,rfl⟩,fun w => l (mem_sdiff.mp w).1⟩
end Screening.BatchTwo
