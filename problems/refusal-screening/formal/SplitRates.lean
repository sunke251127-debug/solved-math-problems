import SplitSubsidy
import SplitCommon

/-! Scalar assumptions for the direct proof, independent of the graph. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

structure Rates where
  a : ℕ → ℚ
  k : ℕ → ℚ
  l : ℕ → ℚ

def admissible (r : Rates) (t s X : ℕ) : Prop :=
  0 < r.a X ∧ r.a X ≤ 2 ∧ 0 ≤ r.l X ∧
  1/(t:ℚ) ≤ r.k X ∧
  (2/(t:ℚ)-r.k X)*((t:ℚ)-1) ≤ (2-r.a X)*((X:ℚ)-1) ∧
  r.l X*((t:ℚ)-1) + (2-r.a X)*((X:ℚ)-1)*X ≤
    2*(curve t (s+2) (best t s)-curve t (s+2) X)

def plain (r : Rates) (s X : ℕ) (u v h : ℚ) :=
  (X:ℚ) - (s+2) + r.k X*u + r.a X*gain u v h - r.l X

def slope (r : Rates) (t X : ℕ) (v h : ℚ) :=
  1-((1-1/(t:ℚ))*v+r.l X)/h

def line (r : Rates) (t s X : ℕ) (u v h R : ℚ) :=
  plain r s X u v h + R*max 0 (slope r t X v h)

def budget (r : Rates) (t s X Y : ℕ) (u v h : ℚ) :=
  plain r s X u v h + plain r s Y v u h + ((t:ℚ)-1-h)*slope r t X v h

def Exceptional (t s X Y : ℕ) (u v h : ℚ) :=
  t=4 ∧ s=2 ∧ X=2 ∧ Y=2 ∧ u=2 ∧ v=2 ∧ h=3

structure Prices (r : Rates) (t s : ℕ) : Prop where
  fits : ∀ X : ℕ, 1 ≤ X → admissible r t s X
  bound : ∀ X Y u v h : ℕ, 1 ≤ X → 1 ≤ Y → u ≤ X → v ≤ Y → u+Y=v+X →
    1 ≤ h → h < t →
    budget r t s X Y u v h ≤ 0 ∧
    (budget r t s X Y u v h = 0 → Exceptional t s X Y u v h)

theorem subprice {r : Rates} {X : ℕ} {u L R : ℚ}
    (h : admissible r t s X) (x : 1 ≤ X)
    (l : 0 ≤ L) (al : L ≤ u) (rt : 0 ≤ R) (sz : R ≤ (t:ℚ)-1) :
    R*(1/(t:ℚ)*(u+L)-r.k X*u) ≤ (2-r.a X)*((X:ℚ)-1)*L := by
  obtain ⟨_,a,_,k,lo,_⟩ := h
  have H : (1/(t:ℚ)*(u+L)-r.k X*u) ≤ (2/(t:ℚ)-r.k X)*L := by
    linear_combination mul_le_mul_of_nonneg_left al (sub_nonneg.mpr k)
  have p : 0 ≤ (2-r.a X)*((X:ℚ)-1) :=
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (by exact_mod_cast x))
  refine le_trans (mul_le_mul_of_nonneg_left H rt) ?_
  rw [← mul_assoc R]
  refine mul_le_mul_of_nonneg_right ?_ l
  rcases le_total 0 (2/(t:ℚ)-r.k X) with ok|neg
  · exact (mul_le_mul_of_nonneg_right sz ok).trans (by linarith)
  · exact (mul_nonpos_of_nonneg_of_nonpos rt neg).trans p

end Screening.Split.Direct
