import HearthScope

/-! The cancellation alternatives follow from one complementary incidence. They apply to optimal systems with no restriction on area. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five.Hearth
open World Delta
variable {D E : World} {k h x y z n m u v w a b q : ℕ} {X Y : Multiset ℕ}

def Crossing (h : ℕ) (X Y : Multiset ℕ) := ∃ a ∈ X, ∃ b ∈ Y, a+b=h

theorem few_cross (p : Few n x y u v) :
    Crossing (cells n) (short (cells n) x y) (short (cells n) u v) ↔
      x+y=u ∨ u+v=x := by
  unfold Few at p
  constructor
  · rintro ⟨a,s,b,t,e⟩
    simp [short,cells] at s t
    unfold cells at e
    omega
  rintro (f|f)
  · exact ⟨22+35*(x+y),by simp [short],cells n-(22+35*u),by simp [short],by unfold cells;omega⟩
  exact ⟨cells n-(22+35*x),by simp [short],22+35*(u+v),by simp [short],by unfold cells;omega⟩

theorem many_cross (p : Many n x y u v) :
    Crossing (cells n) (face (cells n) x y) (face (cells n) u v) ↔
      x+y=u ∨ x+y=v ∨ u+v=x ∨ u+v=y := by
  unfold Many at p
  constructor
  · rintro ⟨a,s,b,t,e⟩
    simp [face,cells] at s t
    unfold cells at e
    omega
  rintro (f|f|f|f)
  · exact ⟨35*(x+y),by simp [face],cells n-35*u,by simp [face],by unfold cells;omega⟩
  · exact ⟨35*(x+y),by simp [face],cells n-35*v,by simp [face],by unfold cells;omega⟩
  · exact ⟨cells n-35*x,by simp [face],35*(u+v),by simp [face],by unfold cells;omega⟩
  exact ⟨cells n-35*y,by simp [face],35*(u+v),by simp [face],by unfold cells;omega⟩

theorem reaches_four (d : 3≤k) (o : Optimal D.A k) {t s : D.Gate}
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (e : t≠s) :
    variation D.A=4 ↔ Crossing D.A.card (D.widths t) (D.widths s) := by
  constructor
  · intro m
    by_contra b
    have v := seen_six d o f g e (fun i r j h u => b ⟨i,r,j,h,u⟩)
    omega
  rintro ⟨_,u,_,v,z⟩
  exact seen_four d o f g e u v z

theorem reaches_six (d : 3≤k) (o : Optimal D.A k) {t s : D.Gate}
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (e : t≠s) :
    variation D.A=6 ↔ ¬ Crossing D.A.card (D.widths t) (D.widths s) := by
  exact ⟨fun h b => by have := (reaches_four d o f g e).mpr b;omega,
    fun b => seen_six d o f g e (fun i r j h u => b ⟨i,r,j,h,u⟩)⟩

end Shores.Five.Hearth
end Hex.Honey
