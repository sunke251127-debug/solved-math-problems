import GroveArms

/-! Catalogue triples and histogram values. The four coordinates need no geometric certificate for the upper bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

abbrev Index := ℕ × ℕ × ℕ × ℕ
def sector (n x y z : ℕ) : List Index :=
  if y<z ∧ total x y z=n then
    (views n x y z).map fun j => (x,y,z,j)
  else []

def catalogue (n : ℕ) : List Index :=
  (List.range (n/3)).flatMap fun a =>
    (List.range (n/4)).flatMap fun b =>
      sector n (a+1) (b+1) ((n-3*(a+1)-2*(b+1))/2)

theorem index_mem :
    (x,y,z,j) ∈ catalogue n ↔ Shores.Five.Valid x y z ∧ n=total x y z ∧
      ∃ U, Nursery (roots x y z) U ∧ number (n+1) U=j := by
  rw [catalogue,List.mem_flatMap]
  constructor
  · rintro ⟨a,_,r⟩
    obtain ⟨b,_,g⟩ := List.mem_flatMap.mp r
    rw [sector] at g
    split at g
    next h =>
      obtain ⟨v,s,e⟩ := List.mem_map.mp g
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      have t : Shores.Five.Valid (a+1) (b+1) ((n-3*(a+1)-2*(b+1))/2) :=
        ⟨by omega,by omega,h.1⟩
      exact ⟨t,h.2.symm,(view_iff t).mp s⟩
    next => simp at g
  rintro ⟨v,e,r⟩
  have s := (view_iff v).mpr r
  unfold Shores.Five.Valid at v
  have t := e
  unfold total at t
  refine ⟨x-1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨y-1,List.mem_range.mpr (by omega),?_⟩⟩
  rw [show x-1+1=x by omega,show y-1+1=y by omega,
    show (n-3*x-2*y)/2=z by omega,sector,if_pos ⟨v.2.2,e.symm⟩]
  exact List.mem_map.mpr ⟨_,s,rfl⟩

def Reaches (n : ℕ) (t : Index) (T : Multiset ℕ) : Prop :=
  ∃ U K, Reading n t.1 t.2.1 t.2.2.1 T U K ∧ number (n+1) U=t.2.2.2

theorem Reaches.single {t : Index} (p : Reaches n t T) (q : Reaches n t M) : T=M := by
  obtain ⟨U,K,h,e⟩ := p
  obtain ⟨V,L,f,g⟩ := q
  exact (h.same_table f).mpr (number_inj (by rw [h.vertices];omega)
    (by rw [f.vertices];omega) (e.trans g.symm))

noncomputable def recover (n : ℕ) (t : Index) : Multiset ℕ :=
  if h : ∃ T, Reaches n t T then h.choose else 0

theorem Reaches.back {t : Index} (p : Reaches n t T) : recover n t=T := by
  have h : ∃ W, Reaches n t W := ⟨T,p⟩
  rw [recover,dif_pos h]
  exact h.choose_spec.single p

end Forests
end Hex.Honey
