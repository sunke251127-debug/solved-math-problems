import RookFanChart
import FanMass

/-! Compare the nine independent rays with the ordered lengths of the five rooted arms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
open Radial.RookFan

theorem translate (a b c d e f g u v x y z h : ℕ)
    (j : a+1=x) (l : b+f+1=y) (o : c+g+1=x+y) (p : d+u+1=z) (q : e+v+1=x+z)
    (s : h=area a b c d e f g u v) :
    table a b c d e f g u v=record h x y z b c d e f g u v ∧
    triples a b c d e f g u v=signature h x y z := by
  have m := s
  unfold RookFan.area at m
  have t0 : ({22+35*a,167+35*b+35*c+35*d+35*e+35*f+35*g+35*u+35*v} : Multiset ℕ)=limb h x := by
    unfold limb binary
    rw [show 22+35*a=22+35*(x-1) by omega,show 167+35*b+35*c+35*d+35*e+35*f+35*g+35*u+35*v=h-(22+35*(x-1)) by omega]
  have t1 : ({22+35*b+35*f,167+35*a+35*c+35*d+35*e+35*g+35*u+35*v} : Multiset ℕ)=limb h y := by
    unfold limb binary
    rw [show 22+35*b+35*f=22+35*(y-1) by omega,show 167+35*a+35*c+35*d+35*e+35*g+35*u+35*v=h-(22+35*(y-1)) by omega]
  have t2 : ({22+35*c+35*g,167+35*a+35*b+35*d+35*e+35*f+35*u+35*v} : Multiset ℕ)=limb h (x+y) := by
    unfold limb binary
    rw [show 22+35*c+35*g=22+35*((x+y)-1) by omega,show 167+35*a+35*b+35*d+35*e+35*f+35*u+35*v=h-(22+35*((x+y)-1)) by omega]
  have t3 : ({22+35*d+35*u,167+35*a+35*b+35*c+35*e+35*f+35*g+35*v} : Multiset ℕ)=limb h z := by
    unfold limb binary
    rw [show 22+35*d+35*u=22+35*(z-1) by omega,show 167+35*a+35*b+35*c+35*e+35*f+35*g+35*v=h-(22+35*(z-1)) by omega]
  have t4 : ({22+35*e+35*v,167+35*a+35*b+35*c+35*d+35*f+35*g+35*u} : Multiset ℕ)=limb h (x+z) := by
    unfold limb binary
    rw [show 22+35*e+35*v=22+35*((x+z)-1) by omega,show 167+35*a+35*b+35*c+35*d+35*f+35*g+35*u=h-(22+35*((x+z)-1)) by omega]
  have t5 : ({35+35*e+35*v,154+35*a+35*b+35*c+35*d+35*f+35*g+35*u} : Multiset ℕ)=binary h (35*(x+z)) := by
    unfold binary
    rw [show 35+35*e+35*v=35*(x+z) by omega,show 154+35*a+35*b+35*c+35*d+35*f+35*g+35*u=h-(35*(x+z)) by omega]
  have t6 : ({70+35*a+35*b+35*f,154+35*a+35*c+35*d+35*e+35*g+35*u+35*v,154+35*b+35*c+35*d+35*e+35*f+35*g+35*u+35*v} : Multiset ℕ)=
      face h x y := by
    unfold face
    rw [show 70+35*a+35*b+35*f=35*(x+y) by omega,
        show 154+35*a+35*c+35*d+35*e+35*g+35*u+35*v=h-35*y by omega,show 154+35*b+35*c+35*d+35*e+35*f+35*g+35*u+35*v=h-35*x by omega]
    exact congrArg (Multiset.cons (35*(x+y))) (Multiset.cons_swap (h-35*y) (h-35*x) (0 : Multiset ℕ))
  have t7 : ({70+35*c+35*d+35*g+35*u,154+35*a+35*b+35*c+35*e+35*f+35*g+35*v,154+35*a+35*b+35*d+35*e+35*f+35*u+35*v} : Multiset ℕ)=
      face h (x+y) z := by
    unfold face
    rw [show 70+35*c+35*d+35*g+35*u=35*((x+y)+z) by omega,
        show 154+35*a+35*b+35*c+35*e+35*f+35*g+35*v=h-35*z by omega,show 154+35*a+35*b+35*d+35*e+35*f+35*u+35*v=h-35*(x+y) by omega]
    exact congrArg (Multiset.cons (35*((x+y)+z))) (Multiset.cons_swap (h-35*z) (h-35*(x+y)) (0 : Multiset ℕ))
  constructor
  · rw [table,← s,t0,t1,t2,t3,t4,t5,t6,t7]
    unfold record fringe frame
    rw [show x-1=a by omega]
    simp only [traceList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ac_rfl
  rw [triples,t6,t7]
  rfl

theorem draw (b c d e f g u v : ℕ) (a : 0<x)
    (l : b+f+1=y) (o : c+g+1=x+y) (p : d+u+1=z) (q : e+v+1=x+z)
    (s : k=degree (total x y z)) (r : h=cells (total x y z)) :
    ∃ A, Radial.Report A k (record h x y z b c d e f g u v) (signature h x y z) := by
  unfold degree total at s
  unfold cells total at r
  have w := RookFan.certified (x-1) b c d e f g u v
  obtain ⟨m,n⟩ := translate (x-1) b c d e f g u v x y z h (by omega) l o p q
    (by unfold RookFan.area;omega)
  rw [m,n,show 22+4*(x-1+(b+(c+(d+(e+(f+(g+(u+v))))))))=k by omega] at w
  exact ⟨_,w⟩

end Forests
end Hex.Honey
