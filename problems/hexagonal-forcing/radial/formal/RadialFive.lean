import RookFiveChart

/-! Translate the complete five-ray record to positive lengths. The proof keeps all singleton and binary entries as well as the two triples. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

def fiveMass (h i j u v w : ℕ) :=
  Multiset.replicate (6*(i+j+u+v+w)+6) 0 +
    (face h i j + face h u v + binary h (35*w)) +
    branch h i + branch h j + branch h u + branch h v + branch h w

def twoFaces (h i j u v : ℕ) : Multiset (Multiset ℕ) :=
  face h i j ::ₘ face h u v ::ₘ 0

namespace RookFive

theorem translated (a b c d e h : ℕ) (s : h=area a b c d e) :
    table a b c d e=fiveMass h (a+1) (b+1) (c+1) (d+1) (e+1) ∧
    triples a b c d e=twoFaces h (a+1) (b+1) (c+1) (d+1) := by
  have useArea := s
  unfold area at s
  have t0 : ({22+35*a,167+35*b+35*c+35*d+35*e} : Multiset ℕ)=binary h ((22+35*a)) := by
    unfold binary
    rw [show 167+35*b+35*c+35*d+35*e=h-(22+35*a) by omega]
  have t1 : ({22+35*b,167+35*a+35*c+35*d+35*e} : Multiset ℕ)=binary h ((22+35*b)) := by
    unfold binary
    rw [show 167+35*a+35*c+35*d+35*e=h-(22+35*b) by omega]
  have t2 : ({22+35*c,167+35*a+35*b+35*d+35*e} : Multiset ℕ)=binary h ((22+35*c)) := by
    unfold binary
    rw [show 167+35*a+35*b+35*d+35*e=h-(22+35*c) by omega]
  have t3 : ({22+35*d,167+35*a+35*b+35*c+35*e} : Multiset ℕ)=binary h ((22+35*d)) := by
    unfold binary
    rw [show 167+35*a+35*b+35*c+35*e=h-(22+35*d) by omega]
  have t4 : ({22+35*e,167+35*a+35*b+35*c+35*d} : Multiset ℕ)=binary h ((22+35*e)) := by
    unfold binary
    rw [show 167+35*a+35*b+35*c+35*d=h-(22+35*e) by omega]
  have t5 : ({35+35*e,154+35*a+35*b+35*c+35*d} : Multiset ℕ)=binary h (35*(e+1)) := by
    unfold binary
    rw [show 154+35*a+35*b+35*c+35*d=h-35*(e+1) by omega]
    rw [show 35+35*e=35*(e+1) by omega]
  have t6 : ({70+35*a+35*b,154+35*a+35*c+35*d+35*e,154+35*b+35*c+35*d+35*e} : Multiset ℕ)=
      face h (a+1) (b+1) := by
    unfold face
    rw [show 70+35*a+35*b=35*((a+1)+(b+1)) by omega,
        show 154+35*a+35*c+35*d+35*e=h-35*(b+1) by omega,
        show 154+35*b+35*c+35*d+35*e=h-35*(a+1) by omega]
    exact congrArg (Multiset.cons (35*((a+1)+(b+1)))) (Multiset.cons_swap (h-35*(b+1)) (h-35*(a+1)) (0 : Multiset ℕ))
  have t7 : ({70+35*c+35*d,154+35*a+35*b+35*c+35*e,154+35*a+35*b+35*d+35*e} : Multiset ℕ)=
      face h (c+1) (d+1) := by
    unfold face
    rw [show 70+35*c+35*d=35*((c+1)+(d+1)) by omega,
        show 154+35*a+35*b+35*c+35*e=h-35*(d+1) by omega,
        show 154+35*a+35*b+35*d+35*e=h-35*(c+1) by omega]
    exact congrArg (Multiset.cons (35*((c+1)+(d+1)))) (Multiset.cons_swap (h-35*(d+1)) (h-35*(c+1)) (0 : Multiset ℕ))
  constructor
  · rw [table,← useArea,t0,t1,t2,t3,t4,t5,t6,t7]
    unfold fiveMass
    have n := show 6*(a+1+(b+1)+(c+1)+(d+1)+(e+1))+6 =
        31+(1+6*a)+(1+6*b)+(1+6*c)+(1+6*d)+(1+6*e) by omega
    rw [n,Multiset.replicate_add,Multiset.replicate_add,Multiset.replicate_add,
      Multiset.replicate_add,Multiset.replicate_add]
    calc
      _ = Multiset.replicate 31 0 +
          (trail h a+binary h (22+35*a)) + (trail h b+binary h (22+35*b)) +
          (trail h c+binary h (22+35*c)) + (trail h d+binary h (22+35*d)) +
          (trail h e+binary h (22+35*e)) +
          (face h (a+1) (b+1)+face h (c+1) (d+1)+binary h (35*(e+1))) := by ac_rfl
      _ = _ := by
        rw [trail_finish,trail_finish,trail_finish,trail_finish,trail_finish]
        ac_rfl
  rw [triples,t6,t7,twoFaces]

end RookFive

theorem five_rays (a : 1≤i) (b : 1≤j) (c : 1≤u) (d : 1≤v) (e : 1≤w)
    (s : k=degree (i+j+u+v+w)) (l : h=cells (i+j+u+v+w)) :
    ∃ A, Report A k (fiveMass h i j u v w) (twoFaces h i j u v) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v≠0 by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
  unfold degree at s
  unfold cells at l
  have z := RookFive.certified i j u v w
  obtain ⟨p,q⟩ := RookFive.translated i j u v w h (by unfold RookFive.area;omega)
  rw [p,q,show 22+4*(i+(j+(u+(v+w))))=k by omega] at z
  exact ⟨_,z⟩

end Radial
end Hex.Honey
