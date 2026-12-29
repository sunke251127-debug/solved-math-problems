import AxisMotion

/-! Exact integer endpoints in the three lattice directions. The witnesses allow gaps in each projection. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace RangeProof
variable {a b c d e f r s t u v w : ℤ} {p q : Pt → ℤ}
def Ends (A : Finset Pt) (p : Pt → ℤ) (a b : ℤ) : Prop :=
  (∀ x ∈ A, a≤p x ∧ p x≤b) ∧ (∃ x ∈ A, p x=a) ∧ (∃ x ∈ A, p x=b)

def SumXY (x : Pt) : ℤ := x.1+x.2

def Bounds (A : Finset Pt) (a b c d e f : ℤ) : Prop :=
  Ends A Prod.fst a b ∧ Ends A Prod.snd c d ∧ Ends A SumXY e f

theorem Ends.unique (m : Ends A p a b) (n : Ends A p c d) : a=c ∧ b=d := by
  obtain ⟨h,⟨x,i,rfl⟩,⟨y,j,rfl⟩⟩ := m
  obtain ⟨k,⟨z,l,rfl⟩,⟨t,w,rfl⟩⟩ := n
  exact ⟨le_antisymm (h _ l).1 (k _ i).1,le_antisymm (k _ j).2 (h _ w).2⟩

theorem Ends.join (m : Ends A p a b) (n : Ends B p c d) :
    Ends (A ∪ B) p (min a c) (max b d) := by
  obtain ⟨h,⟨x,i,ex⟩,⟨y,j,ey⟩⟩ := m
  obtain ⟨k,⟨z,l,ez⟩,⟨t,w,et⟩⟩ := n
  refine ⟨?_,?_,?_⟩
  · intro v u
    rcases mem_union.mp u with g|g
    · have := h _ g; omega
    have := k _ g; omega
  · rcases le_total a c with v|v
    · exact ⟨x,mem_union_left _ i,ex.trans (min_eq_left v).symm⟩
    exact ⟨z,mem_union_right _ l,ez.trans (min_eq_right v).symm⟩
  rcases le_total d b with v|v
  · exact ⟨y,mem_union_left _ j,ey.trans (max_eq_left v).symm⟩
  exact ⟨t,mem_union_right _ w,et.trans (max_eq_right v).symm⟩

theorem Ends.add {G : Pt → Pt} (m : Ends A p a b) (h : ∀ x, q (G x)=t+p x) :
    Ends (A.image G) q (t+a) (t+b) := by
  obtain ⟨l,⟨x,i,ex⟩,⟨y,j,ey⟩⟩ := m
  refine ⟨?_,⟨G x,mem_image_of_mem _ i,by rw [h,ex]⟩,
    ⟨G y,mem_image_of_mem _ j,by rw [h,ey]⟩⟩
  intro z v
  obtain ⟨u,r,rfl⟩ := mem_image.mp v
  rw [h]
  have := l u r
  omega

theorem Ends.sub {G : Pt → Pt} (m : Ends A p a b) (h : ∀ x, q (G x)=t-p x) :
    Ends (A.image G) q (t-b) (t-a) := by
  obtain ⟨l,⟨x,i,ex⟩,⟨y,j,ey⟩⟩ := m
  refine ⟨?_,⟨G y,mem_image_of_mem _ j,by rw [h,ey]⟩,
    ⟨G x,mem_image_of_mem _ i,by rw [h,ex]⟩⟩
  intro z v
  obtain ⟨u,r,rfl⟩ := mem_image.mp v
  rw [h]
  have := l u r
  omega

theorem Bounds.join (m : Bounds A a b c d e f) (n : Bounds B r s t u v w) :
    Bounds (A ∪ B) (min a r) (max b s) (min c t) (max d u) (min e v) (max f w) :=
  ⟨m.1.join n.1,m.2.1.join n.2.1,m.2.2.join n.2.2⟩

theorem Bounds.limits (m : Bounds A a b c d e f) (x) (i : x ∈ A) :
    a≤x.1 ∧ x.1≤b ∧ c≤x.2 ∧ x.2≤d ∧ e≤x.1+x.2 ∧ x.1+x.2≤f :=
  ⟨(m.1.1 x i).1,(m.1.1 x i).2,(m.2.1.1 x i).1,(m.2.1.1 x i).2,m.2.2.1 x i⟩

end RangeProof

end Hex.Honey
