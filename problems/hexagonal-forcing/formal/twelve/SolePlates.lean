import SoleRows

/-! Encode the two outer masses. Order them when their residues agree and remember the position otherwise. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

def plate (h y z : ℕ) (p : Point) :=
  triple h (h-((y+35*p.1)+(z+35*p.2))) (y+35*p.1) (z+35*p.2)

def rise (p : Point) : Point := (p.1,p.1+p.2)

def table (h y z : ℕ) (S : Finset Point) := S.image (plate h y z)
def ties (h y : ℕ) (S : Finset Point) := table h y y (S.image rise)

theorem index_simple (v : h=x+y+z+35*n) :
    X ∈ table h y z (simple n) ↔ From h x y z X := by
  constructor
  · intro p
    obtain ⟨⟨a,b⟩,t,rfl⟩ := mem_image.mp p
    rw [simple_mem] at t
    refine ⟨n-(a+b),a,b,by omega,?_⟩
    change triple h (h-((y+35*a)+(z+35*b))) _ _=_
    rw [show h-((y+35*a)+(z+35*b))=x+35*(n-(a+b)) by omega]
  rintro ⟨i,j,l,g,rfl⟩
  refine mem_image.mpr ⟨(j,l),(simple_mem _ _ _).mpr (by omega),?_⟩
  change triple h (h-((y+35*j)+(z+35*l))) _ _=_
  rw [show h-((y+35*j)+(z+35*l))=x+35*i by omega]

theorem index_ties {t : ℕ} {S : Finset Point} (v : h=x+y+y+35*n)
    (s : ∀ i j, (i,j) ∈ S ↔ t≤i+j ∧ 2*i+j≤n) :
    X ∈ ties h y S ↔ From h x y (y+35*t) X := by
  constructor
  · intro p
    obtain ⟨d,w,rfl⟩ := mem_image.mp p
    obtain ⟨⟨i,j⟩,q,rfl⟩ := mem_image.mp w
    rw [s] at q
    refine ⟨n-(2*i+j),i,i+j-t,by omega,?_⟩
    change triple h (h-((y+35*i)+(y+35*(i+j)))) (y+35*i) (y+35*(i+j))=_
    rw [show h-((y+35*i)+(y+35*(i+j)))=x+35*(n-(2*i+j)) by omega,
      show y+35*t+35*(i+j-t)=y+35*(i+j) by omega]
  rintro ⟨i,j,l,g,rfl⟩
  rcases le_total j (t+l) with e|e
  · refine mem_image.mpr ⟨_,mem_image.mpr ⟨(j,t+l-j),(s _ _).mpr (by omega),rfl⟩,?_⟩
    simp only [plate,rise]
    rw [show j+(t+l-j)=t+l by omega,
      show h-((y+35*j)+(y+35*(t+l)))=x+35*i by omega,
      show y+35*(t+l)=y+35*t+35*l by omega]
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨(t+l,j-(t+l)),(s _ _).mpr (by omega),rfl⟩,?_⟩
  simp only [plate,rise]
  rw [show t+l+(j-(t+l))=j by omega,
    show h-((y+35*(t+l))+(y+35*j))=x+35*i by omega,
    show y+35*(t+l)=y+35*t+35*l by omega,swap]

theorem index_paired (v : h=x+y+y+35*n) :
    X ∈ ties h y (paired n) ↔ From h x y y X := by
  have t : ∀ i j, (i,j) ∈ paired n ↔ 0≤i+j ∧ 2*i+j≤n := by
    intro i j
    rw [paired_mem]
    omega
  exact index_ties v t

theorem index_raised (v : h=x+y+y+35*(n+1)) :
    X ∈ ties h y (raised n) ↔ From h x y (y+35) X := by
  have t : ∀ i j, (i,j) ∈ raised n ↔ 1≤i+j ∧ 2*i+j≤n+1 := by
    intro i j
    rw [raised_mem]
    omega
  exact index_ties v t

end Shores.Single
end Hex.Honey
