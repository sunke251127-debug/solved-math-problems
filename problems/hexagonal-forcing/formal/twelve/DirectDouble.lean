import DirectCount
import NonaCount

/-! For a mirror-free invariant family the directed count doubles.
The statement uses the actual action, including translations. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false

def Asymmetric (A : Finset Pt) :=
  ∀ g : Pose, A=A.image g.map → ∀ p, g.map p=p

theorem Asymmetric.no_flip {A : Finset Pt} (a : Asymmetric A) : ¬ ParityMotion true A A := by
  rintro ⟨g,t,v⟩
  have u := a g v
  have z : g.center=0 := by rw [← g.home_point,g.action,u]
  have x := u (1,0)
  have y := u (0,1)
  rw [Pose.map,z,t,zero_add] at x y
  exact (by decide +kernel :
    ∀ i : I, Chart.rot i (0,1)=(1,0) → Chart.rot i (1,0)=(0,1) → False) _ x y

namespace Grow
variable {P : Finset Pt → Prop} {n : ℕ}

def choiceHand (A : Finset Pt) (b : Bool) := if b then reversed A else A

theorem choose_by (A : Finset Pt) (b : Bool) : ParityMotion b A (choiceHand A b) := by
  cases b
  · exact ParityMotion.refl A
  exact reversed_by A

theorem CountsClasses.doubled (a : CountsClasses P n)
    (s : ∀ {A B}, Congruent A B → P A → P B)
    (h : ∀ A, P A → ¬ParityMotion true A A) :
    DirectCount P (2*n) := by
  obtain ⟨f,r,e⟩ := a
  refine DirectCount.from_type (fun i : Bool × Fin n => choiceHand (f i.2) i.1) s
    (fun i => s (choose_by _ _).congruent (r i.2)) ?_ ?_ (by simp)
  · rintro ⟨b,i⟩ ⟨c,j⟩ u
    have w := ((choose_by (f i) b).trans u).trans (choose_by (f j) c).symm
    have v : i=j := ((e _).mp (r j)).unique w.congruent (Congruent.refl _)
    subst i
    have o : xor c (xor false b)≠true := fun t => h _ (r j) (t ▸ w)
    have l : b=c := (by decide +kernel : ∀ b c : Bool, xor c (xor false b)≠true → b=c) _ _ o
    rw [l]
  intro A m
  obtain ⟨i,y,_⟩ := (e A).mp m
  obtain ⟨g,q⟩ := Congruent.pose_iff.mp y
  have z : ParityMotion g.mirror (f i) A := ⟨g,rfl,q⟩
  refine ⟨⟨g.mirror,i⟩,?_⟩
  have t := (choose_by (f i) g.mirror).symm.trans z
  rwa [show xor g.mirror g.mirror=false by cases g.mirror <;> rfl] at t

end Grow
end Hex.Honey
