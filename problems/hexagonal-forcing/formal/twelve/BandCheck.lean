import BandMaps

/-! The upper arms have uniformly small x + 2*y. A half-turn would move a low point higher than this bound. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z a b c d e f l : ℤ}

def Tests (l z a b c d e f : ℤ) : Prop :=
  5≤a ∧ a≤b ∧ l≤0 ∧ 2≤e ∧ d≤f-2 ∧ z-l≤f-2 ∧
  Distinct (2*b-4) (2*max (z-l) (max d (z-c))-z) (2*f-4-z) ∧
  2*b-4≠f-2-min l c ∧
  max (4+2*(z-l)) (b+2*d) + 2*(l+2) < 4+2*(min l c+f-2)

structure Narrow (A : Finset Pt) (l z : ℤ) : Prop where
  sym : symmetric z A
  bound : Bounds A 0 4 l (z-l) (l+2) (z-l+2)
  low : ∃ p ∈ A, p.1+2*p.2≤2*(l+2)

theorem Narrow.height (m : Narrow A l z) (w : Bounds X a b c d e f)
    (p : Pt) (i : p ∈ along A X) :
    p.1+2*p.2≤max (4+2*(z-l)) (b+2*d) := by
  rcases mem_union.mp i with t|t
  · have := m.bound.limits p t
    omega
  rcases mem_union.mp t with y|y
  · have := w.limits p y
    omega
  obtain ⟨q,j,rfl⟩ := mem_image.mp y
  rw [left_xy]
  have := w.limits q j
  omega

theorem Narrow.single (m : Narrow A l z) (w : Bounds X a b c d e f)
    (h : Tests l z a b c d e f) : OnlyMirror (along A X) := by
  obtain ⟨i,j,t,s,u,v,_,r,big⟩ := h
  have B := mirror_range m.bound w i j t s u v
  refine B.single (.inl (by omega)) ?_ (m.sym.along_mirror X)
  rintro ⟨g,y,E⟩
  obtain ⟨p,h,lw⟩ := m.low
  have y₀ := m.height w (g.map p) (by rw [E];exact mem_image_of_mem _ (mem_union_left _ h))
  have y₁ := B.center y E
  rw [y.point] at y₀
  simp only [Prod.fst_sub,Prod.snd_sub] at y₀
  omega

theorem Narrow.turn (m : Narrow A l z) (w : Bounds X a b c d e f)
    (h : Tests l z a b c d e f) : OnlyHalf (across z A X) := by
  obtain ⟨i,j,t,s,_,v,⟨r,p,q⟩,_,_⟩ := h
  have B := half_range m.bound w i j t s v
  exact ⟨m.sym.across_turn X,B.off_axis ⟨by omega,by omega,by omega⟩⟩

end Hex.Honey.FourArms
