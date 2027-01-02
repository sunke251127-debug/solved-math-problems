import FiveScale

/-! The entire parameter domain for two trivalent gates, with and without a residue-22 reading. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five.Hearth
open World Delta
variable {D E : World} {k h x y z n m u v w a b q : ℕ} {X Y : Multiset ℕ}

def short (h x y : ℕ) : Multiset ℕ :=
  {22+35*(x+y), h-(22+35*x), h-35*y}

def Few (n x y u v : ℕ) := 0<y ∧ 0<v ∧ x+y+u+v+1=n

def Many (n x y u v : ℕ) := 0<x ∧ 0<y ∧ 0<u ∧ 0<v ∧ x+y+u+v≤n

def Profile (h n q : ℕ) (X Y : Multiset ℕ) :=
  ∃ x y u v,
    (q=2 ∧ Few n x y u v ∧ X=short h x y ∧ Y=short h u v) ∨
    (q=4 ∧ Many n x y u v ∧ X=face h x y ∧ Y=face h u v)

theorem small_params (g : Strip h 22 a X) :
    ∃ x y, 0<y ∧ a=22+35*(x+y) ∧ X=short h x y := by
  obtain ⟨i,j,_,r,s,p,q,rfl⟩ := g
  refine ⟨i/35,j/35,by omega,by omega,?_⟩
  rw [short,show 22+35*(i/35+j/35)=a by omega,
    show 22+35*(i/35)=i by omega,show 35*(j/35)=j by omega]

theorem large_params (g : Strip h 0 a X) :
    ∃ x y, 0<x ∧ 0<y ∧ a=35*(x+y) ∧ X=face h x y := by
  obtain ⟨i,j,l,r,s,p,q,rfl⟩ := g
  refine ⟨i/35,j/35,by omega,by omega,by omega,?_⟩
  rw [face,show 35*(i/35+j/35)=a by omega,
    show 35*(i/35)=i by omega,show 35*(j/35)=j by omega]

theorem profile_iff (c : h=cells n) : Duo h q X Y ↔ Profile h n q X Y := by
  unfold cells at c
  constructor
  · rintro ⟨a,b,⟨j,g,p,r⟩|⟨j,g,p,r⟩⟩
    · obtain ⟨x,y,s,e,l⟩ := small_params p
      obtain ⟨u,v,t,f,m⟩ := small_params r
      exact ⟨x,y,u,v,.inl ⟨j,⟨s,t,by omega⟩,l,m⟩⟩
    obtain ⟨x,y,s,i,e,l⟩ := large_params p
    obtain ⟨u,v,t,k,f,m⟩ := large_params r
    exact ⟨x,y,u,v,.inr ⟨j,⟨s,i,t,k,by omega⟩,l,m⟩⟩
  rintro ⟨x,y,u,v,⟨j,g,rfl,rfl⟩|⟨j,g,rfl,rfl⟩⟩
  · unfold Few at g
    refine ⟨22+35*(x+y),22+35*(u+v),.inl ⟨j,by omega,?_,?_⟩⟩
    · exact ⟨22+35*x,35*y,by omega,by omega,by omega,by omega,by omega,rfl⟩
    exact ⟨22+35*u,35*v,by omega,by omega,by omega,by omega,by omega,rfl⟩
  unfold Many at g
  refine ⟨35*(x+y),35*(u+v),.inr ⟨j,by omega,?_,?_⟩⟩
  · exact ⟨35*x,35*y,by omega,by omega,by omega,by omega,by omega,rfl⟩
  exact ⟨35*u,35*v,by omega,by omega,by omega,by omega,by omega,rfl⟩

theorem actual (d : 3≤k) (o : Optimal D.A k) {s t : D.Gate}
    (f : t∈D.forks 3) (g : s∈D.forks 3) (e : t≠s) :
    ∃ n r, k=degree n ∧ D.A.card=cells n ∧ 0<(D.figures r).D ∧
      Profile (cells n) n (D.figures r).q (D.widths t) (D.widths s) := by
  obtain ⟨r,p,_⟩ := D.ternary_root d o f
  obtain ⟨m,b⟩ := D.duo_rule d o p f g e
  have := o.2.2.2.trans (main_result.2.2 _ d).1
  have l : D.A.card=cells (k/4) := by unfold cells;omega
  rw [l] at b
  exact ⟨k/4,r,by unfold degree;omega,l,p,(profile_iff rfl).mp b⟩

end Shores.Five.Hearth
end Hex.Honey
