import SolePlates

/-! Root and outer masses can always be recovered, including repeated outer masses. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

theorem outer {i j l : ℕ} (w : y+z+35*n≤h) (a : x+35*i≤h) (b : j+l≤n)
    (v : x%35≠(h-(y+z))%35)
    (r : h-(x+35*i) ∈ plate h y z (j,l)) :
    x+35*i=y+35*j ∨ x+35*i=z+35*l := by
  have g : (h-((y+35*j)+(z+35*l)))%35=(h-(y+z))%35 := by omega
  have f : (x+35*i)%35=x%35 := by omega
  have ne : x+35*i≠h-((y+35*j)+(z+35*l)) := by
    intro c
    exact v (f.symm.trans ((congrArg (fun m => m%35) c).trans g))
  simp [plate,triple] at r
  clear g f v
  omega

theorem inverse_plate (h y z n i j l t : ℕ)
    (w : y+z+35*n≤h) (a : i+j≤n) (b : l+t≤n)
    (v : y%35≠(h-(y+z))%35) (u : z%35≠(h-(y+z))%35)
    (o : y%35=z%35 → y=z ∧ i≤j ∧ l≤t)
    (e : plate h y z (i,j)=plate h y z (l,t)) : i=l ∧ j=t := by
  have r : h-(y+35*i) ∈ plate h y z (l,t) := by
    rw [← e]
    simp [plate,triple]
  have s : h-(z+35*j) ∈ plate h y z (l,t) := by
    rw [← e]
    simp [plate,triple]
  have p : h-(y+35*l) ∈ plate h y z (i,j) := by
    rw [e]
    simp [plate,triple]
  have q : h-(z+35*t) ∈ plate h y z (i,j) := by
    rw [e]
    simp [plate,triple]
  have R := outer w (by omega : y+35*i≤h) b v r
  have S := outer w (by omega : z+35*j≤h) b u s
  have P := outer w (by omega : y+35*l≤h) a v p
  have Q := outer w (by omega : z+35*t≤h) a u q
  clear r s p q e v u a b w
  by_cases d : y%35=z%35
  · obtain ⟨rfl,_,_⟩ := o d
    constructor <;> omega
  clear P Q o
  have same {i j : ℕ} (g : y+35*i=z+35*j) : False := by
    exact d (by omega)
  exact ⟨by have := R.resolve_right same;omega, by have := S.resolve_left (fun g => same g.symm);omega⟩

theorem simple_count (h y z n : ℕ) (w : y+z+35*n≤h)
    (v : y%35≠(h-(y+z))%35) (u : z%35≠(h-(y+z))%35)
    (c : y%35≠z%35) :
    (table h y z (simple n)).card=(simple n).card := by
  apply card_image_of_injOn
  rintro ⟨i,j⟩ a ⟨l,t⟩ b e
  simp only [Prod.mk.injEq]
  exact (inverse_plate h y z n i j l t w
    ((simple_mem _ _ _).mp a) ((simple_mem _ _ _).mp b) v u
    (fun d => (c d).elim) e)

theorem ties_count (h y n : ℕ) (S : Finset Point)
    (bounds : ∀ i j, (i,j) ∈ S → 2*i+j≤n)
    (w : y+y+35*n≤h) (v : y%35≠(h-(y+y))%35) :
    (ties h y S).card=S.card := by
  have inj : Function.Injective rise := by
    rintro ⟨i,j⟩ ⟨l,t⟩ e
    simp only [rise,Prod.mk.injEq] at e
    simp only [Prod.mk.injEq]
    omega
  unfold ties table
  rw [card_image_of_injOn,card_image_of_injective _ inj]
  intro p a q b e
  obtain ⟨⟨i,j⟩,u,rfl⟩ := mem_image.mp a
  obtain ⟨⟨l,t⟩,s,rfl⟩ := mem_image.mp b
  have := bounds i j u
  have := bounds l t s
  have x := inverse_plate h y y n i (i+j) l (l+t) w
    (by omega) (by omega) v v (fun _ => ⟨rfl,by omega,by omega⟩) e
  exact Prod.ext x.1 x.2

theorem stamps_from (e : From h x y z X) :
    X.map (fun i => (h-i)%35)={x%35,y%35,z%35} := by
  obtain ⟨i,j,l,t,rfl⟩ := e
  change ({(h-(h-(x+35*i)))%35,(h-(h-(y+35*j)))%35,(h-(h-(z+35*l)))%35} : Multiset ℕ)=_
  rw [show (h-(h-(x+35*i)))%35=x%35 by omega,show (h-(h-(y+35*j)))%35=y%35 by omega,
    show (h-(h-(z+35*l)))%35=z%35 by omega]

end Shores.Single
end Hex.Honey
