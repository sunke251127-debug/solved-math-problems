import DeltaTriad

/-! Arithmetic normal form of each trivalent signature when there are two gates. Both positive deficits are measured in cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
def Strip (h c a : ℕ) (X : Multiset ℕ) :=
  ∃ u v : ℕ, 0<u ∧ 0<v ∧ u+v=a ∧ u%35=c ∧ v%35=0 ∧ X={a,h-u,h-v}

theorem strip_of_residues {x y z : ℕ} (p : Triple h {a,x,y})
    (d : h%35=14) (b : (8*a)%35=z) (m : z=1 ∨ z=0)
    (f : (8*x)%35=6 ∨ (8*x)%35=7) (g : (8*y)%35=6 ∨ (8*y)%35=7) :
    Strip h (22*z) a {a,x,y} := by
  have aux (t : ℕ) : t%35=(22*((8*t)%35))%35 := by
    rw [Nat.mul_mod_mod,← mul_assoc,show 22*8=175+1 by rfl,add_mul,one_mul]
    omega
  have ca := aux a
  rw [b] at ca
  have px : x%35=27 ∨ x%35=14 := by rw [aux x];rcases f with f|f <;> rw [f] <;> decide
  have py : y%35=27 ∨ y%35=14 := by rw [aux y];rcases g with g|g <;> rw [g] <;> decide
  have s := p.total
  simp at s
  have r := (p.bound x (by simp)).2.1
  have l := (p.bound y (by simp)).2.1
  by_cases w : y%35=14
  · refine ⟨h-x,h-y,by omega,by omega,by omega,?_,by omega,?_⟩
    · rcases m with u|u <;> rw [u] at ca ⊢ <;> omega
    rw [Nat.sub_sub_self r.le,Nat.sub_sub_self l.le]
  refine ⟨h-y,h-x,by omega,by omega,by omega,?_,?_,?_⟩
  · rcases m with u|u <;> rw [u] at ca ⊢ <;> omega
  · rcases m with u|u <;> rw [u] at ca <;> omega
  rw [Nat.sub_sub_self r.le,Nat.sub_sub_self l.le]
  exact congrArg (Multiset.cons a) (Multiset.pair_comm x y)

theorem Strip.min_two (g : Strip h 22 a X) : 57≤a ∧ a%35=22 := by
  obtain ⟨u,v,_,_,_,_,_,_⟩ := g
  omega

theorem Strip.min_four (g : Strip h 0 a X) : 70≤a ∧ a%35=0 := by
  obtain ⟨u,v,_,_,_,_,_,_⟩ := g
  omega

theorem Strip.first_two (g : Strip h 22 57 X) : X={57,h-22,h-35} := by
  obtain ⟨u,v,_,_,_,_,_,e⟩ := g
  rwa [show u=22 by omega,show v=35 by omega] at e

theorem Strip.first_four (g : Strip h 0 70 X) : X={70,h-35,h-35} := by
  obtain ⟨u,v,_,_,_,_,_,e⟩ := g
  rwa [show u=35 by omega,show v=35 by omega] at e

end Shores.Delta
end Hex.Honey
