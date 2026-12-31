import DeltaFirst
import DeltaRay14
import DeltaRay18

/-! Exact spectrum of the positive complementary differences, including the earliest start and minimal period. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {D : World} {k m : ℕ}
def Rule (k m : ℕ) :=
  m=0 ∨ (m=3 ∧ 9≤k ∧ (k%4=1 ∨ k%4=2)) ∨
    (m=4 ∧ 18≤k ∧ k%4=2) ∨ (m=6 ∧ 14≤k ∧ k%4=2)

def Attains (k m : ℕ) := ∃ A, Optimal A k ∧ variation A=m

theorem upper (hk : 3≤k) (a : Optimal D.A k) : Rule k (variation D.A) := by
  have w := D.fork_readout hk a
  have y := (maximum_triples (by omega : 1≤k)).1 D a
  unfold Rule
  by_cases z : variation D.A=4
  · exact .inr (.inr (.inl ⟨z,D.four_threshold hk a z⟩))
  unfold trineCapacity at y
  split_ifs at y <;> omega

theorem lower (hk : 3≤k) (g : Rule k m) : Attains k m := by
  have d : 1≤k := by omega
  rcases g with rfl | ⟨rfl,l,r⟩ | ⟨rfl,l,r⟩ | ⟨rfl,l,r⟩
  · obtain ⟨D,a,f,_⟩ := (junction_statistics (v:=0) (n:=0) d).mpr ⟨Nat.zero_le _,.inl rfl⟩
    exact ⟨_,a,by have := D.fork_readout hk a;omega⟩
  · have h : 1≤trineCapacity k := by unfold trineCapacity;split_ifs <;> omega
    obtain ⟨D,a,f,_⟩ := (junction_statistics (v:=1) (n:=0) d).mpr ⟨h,.inl rfl⟩
    exact ⟨_,a,by have := D.fork_readout hk a;omega⟩
  · obtain ⟨D,_,_,a,f,_⟩ := four_ray ((k-18)/4)
    rw [show 18+4*((k-18)/4)=k by omega] at a
    exact ⟨_,a,f⟩
  obtain ⟨D,_,_,a,f,_⟩ := six_ray ((k-14)/4)
  rw [show 14+4*((k-14)/4)=k by omega] at a
  exact ⟨_,a,f⟩

theorem spectrum (hk : 3≤k) : Attains k m ↔ Rule k m := by
  refine ⟨?_,lower hk⟩
  rintro ⟨A,a,rfl⟩
  obtain ⟨M,f⟩ := a.2.1
  exact upper (D:=⟨A,M,flat_iff_holeFree.mpr a.1,f⟩) hk a

theorem period_iff {s p : ℕ} (hs : 3≤s) (hp : 0<p) :
    (∀ k : ℕ, s≤k → ∀ m, Attains (k+p) m ↔ Attains k m) ↔ 15≤s ∧ p%4=0 := by
  constructor
  · intro z
    have h := z (4*s+18) (by omega) 4
    rw [spectrum (by omega),spectrum (by omega)] at h
    unfold Rule at h
    have v : p%4=0 := by omega
    refine ⟨?_,v⟩
    by_contra! b
    have u := z 14 (by omega) 4
    rw [spectrum (by omega),spectrum (by omega)] at u
    unfold Rule at u
    omega
  rintro ⟨x,y⟩ j l a
  rw [spectrum (by omega),spectrum (by omega)]
  unfold Rule
  omega

end Shores.Delta
end Hex.Honey
