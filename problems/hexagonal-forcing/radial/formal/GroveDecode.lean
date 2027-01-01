import GroveTags
import FanMass

/-! A complete histogram and its positive differences give a signed identity on every opposite pair of shifted bins. -/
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
def Signed (h : ℕ) (T Z : Multiset ℕ) :=
  ∀ j, 0<j → j<h → T.count j+Z.count (h-j)=T.count (h-j)+Z.count j

theorem query_shift (m : ℕ) : Radial.query (m+2) T=T.count m := by
  unfold Radial.query
  apply mark_hit
  intro i _
  omega

theorem shift_book (d : 3≤k) (a : Optimal D.A k)
    (e : ∀ m, (Shores.read D.A m).card=Radial.query m T) :
    book D=T := by
  ext m
  rw [book_count d a,e,query_shift]

theorem shift_signed (t : Seen D.A Z)
    (e : ∀ m, (Shores.read D.A m).card=Radial.query m T) :
    Signed D.A.card T Z := by
  intro j d m
  have x := t j
  have y := t (D.A.card-j)
  rw [Shores.Delta.excess,if_pos ⟨d,m⟩,e,e,query_shift,query_shift] at x
  rw [Shores.Delta.excess,if_pos (by omega),e,e,query_shift,query_shift,
    show D.A.card-(D.A.card-j)=j by omega] at y
  omega

structure Reading (n x y z : ℕ) (T U : Multiset ℕ) (K : Rows) : Prop where
  valid : Shores.Five.Valid x y z
  order : n=total x y z
  range_ok : RangeOK (cells n) U K
  signed : Signed (cells n) T (Shores.Five.trace (cells n) x y z)
  marked : T=columns (cells n) (slots x y z U K) U (K.map node)

theorem describe (l : 1≤k) (p : AmbiguousRecord k Z T) :
    ∃ n x y z U K, k=degree n ∧ Z=Shores.Five.trace (cells n) x y z ∧
      Reading n x y z T U K := by
  obtain ⟨D,E,a,b,g,s,w,v⟩ := p
  have u := least_possible l (show Ambiguous k from ⟨D,E,a,b,g,s⟩)
  have d : 3≤k := by omega
  obtain ⟨r,f⟩ := has_core d a (g.dull a b d d s)
  obtain ⟨x,y,z,i,j,q,o⟩ := f.profile g b s w
  obtain ⟨U,K,rg,h⟩ := f.ledger
  have c := shift_signed w v
  rw [shift_book d a v,o,j,all_columns] at h
  rw [j] at rg
  rw [q,j] at c
  refine ⟨total x y z,x,y,z,U,K,?_,by rw [q,j],i,rfl,rg,c,h⟩
  have eq := a.2.2.2.trans (main_result.2.2 _ d).1
  unfold degree
  unfold cells at j
  omega

end Forests
end Hex.Honey
