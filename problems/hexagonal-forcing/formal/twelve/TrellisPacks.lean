import TrellisMetric

/-! Count the distinguishable repetitions in a four-position test. Even with repeated queries, no other positions occur in any shortest list. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

variable {d n a b c e : ℕ} {S T : Multiset ℕ}

theorem unpack (v : ∀ x ∈ S, x ∈ core) : ∃ a b c e, S=round a b c e := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [round]⟩
  | @cons x s ih =>
    have g := v x (Multiset.mem_cons_self _ _)
    obtain ⟨a,b,c,e,rfl⟩ := ih (fun y h => v _ (Multiset.mem_cons_of_mem h))
    simp only [core,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl|rfl
    · exact ⟨a+1,b,c,e,by simp [round,Multiset.replicate_succ]⟩
    · exact ⟨a,b,c+1,e,by simp [round,Multiset.replicate_succ]⟩
    · exact ⟨a,b+1,c,e,by simp [round,Multiset.replicate_succ]⟩
    exact ⟨a,b,c,e+1,by simp [round,Multiset.replicate_succ]⟩

theorem size_round : (round a b c e).card=a+b+c+e := by simp [round]

theorem more : dist (S+T) i j=dist S i j+dist T i j := by simp [dist]

theorem times : dist (Multiset.replicate n x) i j=n*hit i j x := by
  induction n with
  | zero => simp [dist]
  | succ n ih => rw [Multiset.replicate_succ,dist_cons,ih,Nat.succ_mul,add_comm]

theorem rate : dist (round a b c e) i j =
    a*hit i j 49+b*hit i j 70+c*hit i j 62+e*hit i j 79 := by
  simp only [round,more,times]

theorem radius : ∀ i j : Fin 5, i≠j →
    (hit i j 49=1 ∧ hit i j 70=1) ∨ (hit i j 62=1 ∧ hit i j 79=1) ∨
    (hit i j 49=1 ∧ hit i j 62=1) ∨ (hit i j 49=1 ∧ hit i j 79=1) := by decide +kernel

theorem minimum_distance :
    ApartBy d (round a b c e) ↔ d≤a+b ∧ d≤c+e ∧ d≤a+c ∧ d≤a+e := by
  constructor
  · intro h
    have A := h 0 3 (by decide)
    have B := h 0 2 (by decide)
    have C := h 0 4 (by decide)
    have E := h 0 1 (by decide)
    rw [rate,show hit 0 3 49=1 by decide,show hit 0 3 70=1 by decide,
      show hit 0 3 62=0 by decide,show hit 0 3 79=0 by decide] at A
    rw [rate,show hit 0 2 49=0 by decide,show hit 0 2 70=0 by decide,
      show hit 0 2 62=1 by decide,show hit 0 2 79=1 by decide] at B
    rw [rate,show hit 0 4 49=1 by decide,show hit 0 4 70=0 by decide,
      show hit 0 4 62=1 by decide,show hit 0 4 79=0 by decide] at C
    rw [rate,show hit 0 1 49=1 by decide,show hit 0 1 70=0 by decide,
      show hit 0 1 62=0 by decide,show hit 0 1 79=1 by decide] at E
    simp only [mul_zero,mul_one,add_zero,zero_add] at A B C E
    exact ⟨A,B,C,E⟩
  rintro ⟨p,q,r,s⟩ i j n
  rw [rate]
  rcases radius _ _ n with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> omega

theorem optimal_lists :
    ApartBy d S ∧ S.card≤2*d ↔
    ∃ a b c e, S=round a b c e ∧ a+b=d ∧ c+e=d ∧ b≤c ∧ b≤e := by
  constructor
  · rintro ⟨v,k⟩
    obtain ⟨a,b,c,e,rfl⟩ := unpack (exclusive v k)
    rw [size_round] at k
    rw [minimum_distance] at v
    exact ⟨a,b,c,e,rfl,by omega,by omega,by omega,by omega⟩
  rintro ⟨a,b,c,e,rfl,r,t,p,q⟩
  rw [minimum_distance,size_round]
  omega

theorem sharp_size (d : ℕ) : (∃ S, ApartBy d S ∧ S.card=2*d) ∧
    ∀ T, ApartBy d T → 2*d≤T.card := by
  refine ⟨⟨round d 0 d 0,minimum_distance.mpr (by omega),?_⟩,fun _ => size_bound⟩
  rw [size_round]
  omega

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
