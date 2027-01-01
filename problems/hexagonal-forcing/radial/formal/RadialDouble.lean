import RadialFive
import RookFourChart
import RookTwoChart
import HearthKeys

/-! Both central port counts. Four rays suffice for equality in the mass constraint. A fifth ray absorbs any positive slack. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Five.Hearth
variable {U V : Multiset ℕ} {q : ℕ}

def pairShort (h i j u v : ℕ) : Multiset (Multiset ℕ) :=
  short h i j ::ₘ short h u v ::ₘ 0

theorem reverse_last (a b c : ℕ) :
    ({a,b,c} : Multiset ℕ)={a,c,b} :=
  congrArg (Multiset.cons a) (Multiset.cons_swap b c (0 : Multiset ℕ))

theorem few_rays (p : Few n x y u v) :
    ∃ A T, Report A (degree n) T (pairShort (cells n) x y u v) := by
  obtain ⟨a,b,l⟩ := p
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y≠0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v≠0 by omega)
  have f := RookTwo.certified x y u v
  have w : RookTwo.triples x y u v=pairShort (cells n) x (y+1) u (v+1) := by
    unfold RookTwo.triples pairShort short cells
    rw [show 57+35*x+35*y=22+35*(x+(y+1)) by omega,
        show 84+35*x+35*u+35*v=14+35*n-35*(y+1) by omega,
        show 97+35*y+35*u+35*v=14+35*n-(22+35*x) by omega,
        show 57+35*u+35*v=22+35*(u+(v+1)) by omega,
        show 84+35*x+35*y+35*u=14+35*n-35*(v+1) by omega,
        show 97+35*x+35*y+35*v=14+35*n-(22+35*u) by omega,
        reverse_last (22+35*(x+(y+1))),reverse_last (22+35*(u+(v+1)))]
  rw [w,show 14+4*(x+(y+(u+v)))=degree n by unfold degree;omega] at f
  exact ⟨_,_,f⟩

theorem four_rays (a : 0<x) (b : 0<y) (c : 0<u) (d : 0<v) (e : x+y+u+v=n) :
    ∃ A T, Report A (degree n) T (twoFaces (cells n) x y u v) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y≠0 by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v≠0 by omega)
  have f := RookFour.certified x y u v
  have w : RookFour.triples x y u v=twoFaces (cells n) (x+1) (y+1) (u+1) (v+1) := by
    unfold RookFour.triples twoFaces face cells
    rw [show 70+35*x+35*y=35*((x+1)+(y+1)) by omega,
        show 119+35*x+35*u+35*v=14+35*n-35*(y+1) by omega,
        show 119+35*y+35*u+35*v=14+35*n-35*(x+1) by omega,
        show 70+35*u+35*v=35*((u+1)+(v+1)) by omega,
        show 119+35*x+35*y+35*u=14+35*n-35*(v+1) by omega,
        show 119+35*x+35*y+35*v=14+35*n-35*(u+1) by omega,
        reverse_last (35*((x+1)+(y+1))),reverse_last (35*((u+1)+(v+1)))]
  rw [w,show 18+4*(x+(y+(u+v)))=degree n by unfold degree;omega] at f
  exact ⟨_,_,f⟩

theorem many_rays (p : Many n x y u v) :
    ∃ A T, Report A (degree n) T (twoFaces (cells n) x y u v) := by
  obtain ⟨a,b,c,d,e⟩ := p
  rcases e.eq_or_lt with e|e
  · exact four_rays a b c d e
  obtain ⟨A,t⟩ := five_rays a b c d (w:=n-(x+y+u+v)) (by omega)
    (k:=degree n) (h:=cells n) (by congr 1;omega) (by congr 1;omega)
  exact ⟨A,_,t⟩

theorem realize_pair (p : Profile (cells n) n q U V) :
    ∃ A T, Report A (degree n) T (U ::ₘ V ::ₘ 0) := by
  obtain ⟨i,j,a,b,⟨_,p,rfl,rfl⟩|⟨_,p,rfl,rfl⟩⟩ := p
  · exact few_rays p
  exact many_rays p

end Radial
end Hex.Honey
