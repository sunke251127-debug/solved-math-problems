import DeltaStrip
import DeltaDecode

/-! If cancellation occurs it removes the smaller of the two central widths and an entry on the opposite gate. The larger central width survives and is identifiable by its residue. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {Z : Multiset ℕ} {x y u v : ℕ}

def Central (m : ℕ) := m%35=22 ∨ m%35=0

theorem Strip.members (p : Strip h c a X) (m : a<h) (z : x ∈ X) :
    x=a ∨ h<a+x := by
  obtain ⟨r,t,i,j,s,_,_,e⟩ := p
  simp [e] at z
  omega

theorem Strip.marked (p : Strip h c a X) (m : a<h) (r : h%35=14)
    (l : c=22 ∨ c=0) (z : x ∈ X) (f : Central x) : x=a := by
  obtain ⟨u,v,_,_,_,_,_,e⟩ := p
  unfold Central at f
  simp [e] at z
  omega

theorem Strip.other (p : Strip h c b ((h-a) ::ₘ V)) (s : a+b<h) :
    a<b ∧ V={b,h-(b-a)} := by
  obtain ⟨u,v,hu,hv,e,_,_,w⟩ := p
  have g : h-a ∈ ({b,h-u,h-v} : Multiset ℕ) := by rw [← w];simp
  simp at g
  refine ⟨by omega,?_⟩
  apply (Multiset.cons_inj_right (h-a)).mp
  rw [w]
  change b ::ₘ (h-u) ::ₘ {(h-v)} = (h-a) ::ₘ b ::ₘ {(h-(b-a))}
  rw [Multiset.cons_swap (h-a) b]
  rcases (show a=u ∨ a=v by omega) with k|k
  · rw [k,show b-u=v by omega]
  rw [k,show b-v=u by omega]
  exact congrArg (Multiset.cons b) (Multiset.pair_comm (h-u) (h-v))

structure Remnant (h c : ℕ) (M Z : Multiset ℕ) (a b : ℕ) : Prop where
  lt : a<b
  mark : b%35=c
  live : b ∈ Z
  single : ∀ z ∈ Z, Central z → z=b
  restore : M=a ::ₘ (h-a) ::ₘ Z
  last : h-(b-a) ∈ Z

theorem remnant_of_head (r : h%35=14) (l : c=22 ∨ c=0) (s : a+b<h)
    (p : Strip h c a (a ::ₘ U)) (q : Strip h c b ((h-a) ::ₘ V)) :
    Remnant h c ((a ::ₘ U) + ((h-a) ::ₘ V)) (U+V) a b := by
  obtain ⟨i,j⟩ := q.other s
  have w : b%35=c := by obtain ⟨u,v,_,_,_,_,_,_⟩ := q;omega
  refine ⟨i,w,by rw [j];simp,?_,?_,by rw [j];simp⟩
  · intro z m f
    rcases Multiset.mem_add.mp m with y|y
    · obtain ⟨u,v,_,_,_,_,_,g⟩ := p
      have d := (Multiset.cons_inj_right a).mp (show a ::ₘ U=a ::ₘ {h-u,h-v} from g)
      simp [d] at y
      unfold Central at f
      omega
    exact q.marked (by omega) r l (Multiset.mem_cons_of_mem y) f
  rw [Multiset.cons_add,Multiset.add_cons]

theorem remnant (r : h%35=14) (l : c=22 ∨ c=0) (s : a+b<h)
    (p : Strip h c a X) (q : Strip h c b Y) (w : Torn h X Y Z) :
    Remnant h c (X+Y) Z a b ∨ Remnant h c (X+Y) Z b a := by
  obtain ⟨x,y,U,V,f,rfl,rfl,_,_,rfl⟩ := w
  have v := p.members (by omega) (Multiset.mem_cons_self _ _)
  have t := q.members (by omega) (Multiset.mem_cons_self _ _)
  rcases (show x=a ∨ y=b by omega) with e|e
  · subst x
    rw [show y=h-a by omega] at q ⊢
    exact .inl (remnant_of_head r l s p q)
  subst y
  rw [show x=h-b by omega] at p ⊢
  right
  rw [add_comm (_ ::ₘ U) _,add_comm U V]
  exact remnant_of_head r l (by omega) q p

end Shores.Delta
end Hex.Honey
