import Patterns.SpaceDegree
import Patterns.RatioSupport

/-!
# Only two residues can give positive descent

The sum of the two neighboring degrees can exceed twice the
middle degree only at two remainders. This uses both the number
of available tile slots and the cost in word length.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint

variable {c : Center} {l m u r L S : ℕ}

theorem room_left (hm : Top c c.k m) (hp : 2 ≤ c.p) (hn : c.n < Ratio.needed c) :
    2*m+2 ≤ c.k+rowShift c := by
  have hb := boundary_le c
  obtain ⟨hr,h⟩ := (coeff_iff c hp _ _).mp hm.pos
  have he := cost hp hr 0 (c.k+degreeShift c)
  have ho : offset c = boundary c := rfl
  unfold Ratio.needed at hn
  by_contra! hh
  rw [ho,show (c.k+rowShift c)/2 = m by omega] at hn
  split_ifs at h hn <;> omega

theorem arithmetic (hL : 1 ≤ L) (hr : 2*m+2 ≤ r) (hS : S ≤ L)
    (hq : 2*m+3 ≤ r → S < L) (h₁ : 2*l+1 ≤ r)
    (h₂ : L*l ≤ L*m+S+2) (h₃ : L*u+2 ≤ L*m+S) (h₄ : 2*m < l+u) :
    l = m+1 ∧ u = m ∧ 3 ≤ L ∧ 2*m+3 ≤ r ∧ 2 ≤ S ∧ L ≤ S+2 ∧ S < L := by
  have hu : u ≤ m := by
    by_contra! h
    have he := Nat.mul_le_mul_left L (show m+1 ≤ u by omega)
    rw [Nat.mul_succ] at he
    omega
  have hl : m+1 ≤ l := by omega
  have ht : 2*m+3 ≤ r := by omega
  have hs := hq ht
  have hb : 2 ≤ L := by
    by_contra! h
    rw [show L = 1 by omega,one_mul,one_mul] at h₂ h₃
    omega
  have hd : l ≤ m+1 := by
    by_contra! h
    have he := Nat.mul_le_mul_left L (show m+2 ≤ l by omega)
    rw [Nat.mul_add,Nat.mul_two] at he
    omega
  have h : l = m+1 := by omega
  have h' : u = m := by omega
  rw [h,Nat.mul_succ] at h₂
  rw [h'] at h₃
  exact ⟨h,h',by omega,ht,by omega,by omega,hs⟩

structure Strip (c : Center) (m v : ℕ) : Prop where
  wide : 5 ≤ c.p
  slots : 2*m+3 ≤ c.k+rowShift c
  side : v ≤ 1
  room : 2 ≤ c.p-4+v
  length : c.n = c.k+degreeShift c+(c.k+rowShift c)+(c.p-2)*m+(c.p-4+v)

theorem restrict (hp : 3 ≤ c.p) (hn : c.n < Ratio.needed c)
    (hl : Top c (c.k-1) l) (hm : Top c c.k m) (hu : Top c (c.k+1) u)
    (h : 2*m < l+u) : l = m+1 ∧ u = m ∧ ∃ v, Strip c m v := by
  have hp' : 2 ≤ c.p := by omega
  have hk := c.hk
  have hb := boundary_le c
  have hr := room_left hm hp' hn
  have ht := hm.full hp' hr
  have h₁ := (hm.room hp').2
  obtain ⟨h₂,h₃⟩ := hl.room hp'
  have h₄ := (hu.room hp').2
  obtain ⟨S,he⟩ := Nat.exists_eq_add_of_le h₁
  have hs : S ≤ c.p-2 := by split at ht <;> omega
  have hq : 2*m+3 ≤ c.k+rowShift c → S < c.p-2 := by
    intro hi
    rw [if_neg (by omega)] at ht
    omega
  obtain ⟨ha,hb',hc,hd,hi,hj,hk'⟩ := arithmetic (by omega) hr hs hq
    (by omega : 2*l+1 ≤ c.k+rowShift c) (by omega) (by omega) h
  exact ⟨ha,hb',S+2-(c.p-2),by omega,hd,by omega,by omega,by omega⟩

end Patterns.Weighted.Space
