import GroveCenter

/-! One pair of tables may appear in either order. The same positive parameters recover the central row from either diagram. -/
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
def stem (x y z : ℕ) := middle (times (x+y)) (times (x+y+z)) (times (x+z))

theorem middle_swap (a b c : ℕ) : middle a b c=middle c b a := by
  have join (v : ℕ) (V : Multiset ℕ) : v ::ₘ V={v}+V := rfl
  simp only [middle,join]
  ac_rfl

theorem scale_profile {h : ℕ} (ai : 70≤a) (ac : a<c) (cb : c<b) (p : b<a+c)
    (am : a%35=0) (cm : c%35=0) (bm : b%35=0) (sz : a+b+c+14=h)
    (tb : Z={b,h-(b-a),h-(b-c),2*b+14}) :
    ∃ x y z, Shores.Five.Valid x y z ∧ h=cells (total x y z) ∧
      Z=Shores.Five.trace h x y z ∧ middle a b c=stem x y z := by
  let x := (a+c-b)/35
  let y := (b-c)/35
  let z := (b-a)/35
  have ix : 35*x=a+c-b := by unfold x;omega
  have iy : 35*y=b-c := by unfold y;omega
  have iz : 35*z=b-a := by unfold z;omega
  have e : 35*(x+y+z)=b := by omega
  refine ⟨x,y,z,⟨by omega,by omega,by omega⟩,?_,?_,?_⟩
  · unfold cells total
    omega
  · rw [tb,Shores.Five.trace,e,iy,iz,show h-35*x=2*b+14 by omega]
    rfl
  rw [stem,times,times,times,show 35*(x+y)=a by omega,e,show 35*(x+z)=c by omega]

theorem Core.profile (p : Core D r k) (g : SameSizes D E)
    (b : Optimal E.A k) (s : D.forkSizes≠E.forkSizes) (u : Seen D.A Z) :
    ∃ x y z, Shores.Five.Valid x y z ∧ D.A.card=cells (total x y z) ∧
      Z=Shores.Five.trace D.A.card x y z ∧ line D r=stem x y z := by
  have d := p.lo
  have a := p.opt
  have v := g.dull a b d d s
  obtain ⟨m,R,y,i,j,f⟩ := v.pass a d
  obtain rfl := u.unique y
  obtain ⟨l,t,h⟩ := g.move_passage v b d u
  have n := mt (g.by_peaks a b d d) s
  obtain ⟨rfl,z⟩ := f.switch h m n
  rw [p.center_rail f z]
  rcases lt_trichotomy i l with e|e|e
  · obtain ⟨c,w⟩ := f.remaining h m e
    exact scale_profile f.min e h.lt c f.grid h.grid f.mark z w
  · exact False.elim (n (by rw [f.restore,h.restore,e]))
  obtain ⟨c,w⟩ := h.remaining f m e
  rw [middle_swap]
  exact scale_profile h.min e f.lt c h.grid f.grid f.mark (by omega) w

end Forests
end Hex.Honey
