import CinderOrder

/-! A finite, duplicate-free decoder for every four-entry trace with no exceptional residue. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

variable {F : Multiset (Multiset ℕ)}

def selectList (n x y z : ℕ) :=
  ({x,y,z} : Finset ℕ).filter fun s => 2*(x+y+z)≤n+s

theorem select_mem : u ∈ selectList n x y z ↔ Picks n x y z u := by
  simp [selectList,Picks]

def place (n x y z u : ℕ) :=
  if u=x then signature (cells n) y z u else
  if u=y then signature (cells n) x z u else signature (cells n) x y u

theorem placed (p : Fits n x y z) (r : u ∈ selectList n x y z) :
    ∃ i j, Fits n i j u ∧ trace (cells n) x y z=trace (cells n) i j u ∧
      place n x y z u=signature (cells n) i j u := by
  obtain ⟨g,h⟩ := select_mem.mp r
  unfold Fits at p
  unfold place
  split_ifs with a b
  · subst u
    refine ⟨y,z,by unfold Fits;omega,?_,rfl⟩
    unfold trace
    rw [show x+y+z=y+z+x by omega,Multiset.cons_swap (cells n-35*y) (cells n-35*x),
      Multiset.cons_swap (cells n-35*z) (cells n-35*x)]
  · subst u
    exact ⟨x,z,by unfold Fits;omega,(trace_same _ _ _ _).symm,rfl⟩
  have e : u=z := by omega
  subst u
  exact ⟨x,y,p,rfl,rfl⟩

noncomputable def decoded (n x y z : ℕ) : Finset (Multiset (Multiset ℕ)) :=
  (selectList n x y z).image (place n x y z)

theorem decode_iff (p : Fits n x y z) :
    F ∈ decoded n x y z ↔ Listing n (trace (cells n) x y z) F := by
  constructor
  · intro v
    obtain ⟨u,k,rfl⟩ := mem_image.mp v
    obtain ⟨i,j,q,m,f⟩ := placed p k
    exact ⟨i,j,u,q,m,f⟩
  intro s
  obtain ⟨u,r,i,j,q,m,f⟩ := pick_set p s
  obtain ⟨l,t,b,h,k⟩ := placed p (select_mem.mpr r)
  refine mem_image.mpr ⟨u,select_mem.mpr r,?_⟩
  exact k.trans (((same_pick b q rfl (h.symm.trans m)).mpr rfl).trans f.symm)

theorem decoder_size (p : Fits n x y z) :
    (decoded n x y z).card=(selectList n x y z).card := by
  unfold decoded
  apply card_image_of_injOn
  intro u i v j e
  obtain ⟨x₀,y₀,q,m,f⟩ := placed p i
  obtain ⟨x₁,y₁,g,t,r⟩ := placed p j
  exact (same_pick q g rfl (m.symm.trans t)).mp (f.symm.trans (e.trans r))

theorem realizations_bounded (d : 3≤k) (a : Optimal D.A k) (w : D.Dull) :
    ∃ n x y z, k=degree n ∧ D.A.card=cells n ∧ Fits n x y z ∧
      Seen D.A (trace (cells n) x y z) ∧
      ∀ E : World, Optimal E.A k → SameDelta D E → E.forkSizes ∈ decoded n x y z := by
  obtain ⟨n,t,l,Z,r⟩ := observed_form d a w
  obtain ⟨i,j,b,p,h,_⟩ := compatible d w l r ⟨rfl,fun _ => rfl⟩ a
  subst Z
  exact ⟨n,i,j,b,t,l,p,r,fun _ f g => (decode_iff p).mpr (compatible d w l r g f)⟩

end Shores.Five
end Hex.Honey
