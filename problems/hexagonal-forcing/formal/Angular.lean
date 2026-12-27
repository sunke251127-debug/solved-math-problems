import HigherMoment

/-! The squared norm of the sum of the centred sixth powers in
Z[exp(pi*i/3)]. This keeps relative directions that are lost when
the norm is taken before summation. Integer coordinates only. -/
namespace Hex.Honey
open Finset
variable {A D : Finset Pt}

namespace Angular

def cube (p : Pt) : Pt :=
  let x := p.1
  let y := p.2
  (x*x*x-3*x*y*y-y*y*y,3*x*y*(x+y))

def ripple (p : Pt) : Pt :=
  let w := cube p
  let a := w.1
  let b := w.2
  (2*(a*a-b*b)+(2*a*b+b*b),2*a*b+b*b)

def flipAxis (b : Bool) : Pt →+ Pt where
  toFun p := (p.1,if b then -p.2 else p.2)
  map_zero' := by simp
  map_add' x y := by cases b <;> apply Prod.ext <;> simp [add_comm]

theorem rotate (p : Pt) : ripple (-p.2,p.1+p.2)=ripple p := by
  have e : cube (-p.2,p.1+p.2)= -cube p := by
    apply Prod.ext <;> simp [cube] <;> ring
  unfold ripple
  rw [e]
  apply Prod.ext <;> simp

theorem swap (p : Pt) : ripple (p.2,p.1)=flipAxis true (ripple p) := by
  have e : cube (p.2,p.1)=(-((cube p).1+(cube p).2),(cube p).2) := by
    apply Prod.ext <;> simp [cube] <;> ring
  unfold ripple
  rw [e]
  apply Prod.ext <;> simp [flipAxis] <;> ring

theorem through (i : I) (p : Pt) : ripple (Chart.rot i p)=ripple p := by
  let f (x : Pt) : Pt := (-x.2,x.1+x.2)
  have t (x : Pt) : ripple (f x)=ripple x := rotate x
  have e (x y : Pt) (h : x=f y) (u : ripple y=ripple p) : ripple x=ripple p := by rw [h,t,u]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 from
    (by decide +kernel : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact t p
  · apply e _ (f p) _ (t p)
    ext <;> simp only [Chart.rot,f] <;> omega
  · apply e _ (f (f p)) _ ((t _).trans (t p))
    ext <;> simp only [Chart.rot,f] <;> omega
  · apply e _ (f (f (f p))) _ ((t _).trans ((t _).trans (t p)))
    ext <;> simp only [Chart.rot,f] <;> omega
  apply e _ (f (f (f (f p)))) _ ((t _).trans ((t _).trans ((t _).trans (t p))))
  ext <;> simp only [Chart.rot,f] <;> omega

theorem shift (g : Pose) (p : Pt) :
    ripple (g.linearPart p)=flipAxis g.mirror (ripple p) := by
  have m : g.linearPart p=Chart.rot g.turn (if g.mirror then (p.2,p.1) else p) := by
    change g.map p-g.map 0=_
    simp only [Pose.map,add_sub_add_left_eq_sub]
    have a : (if g.mirror then ((0:Pt).2,(0:Pt).1) else (0:Pt))=0 := by cases g.mirror <;> rfl
    rw [a,show Chart.rot g.turn 0=0 from (by decide +kernel : ∀ i : I, Chart.rot i 0=0) _,sub_zero]
  rw [m,through]
  cases g.mirror
  · rfl
  exact swap p

def norm (p : Pt) := p.1*p.1+3*p.2*p.2

theorem unchanged (p : Pt) (b : Bool) : norm (flipAxis b p)=norm p := by
  cases b <;> simp [flipAxis,norm]

def key (A : Finset Pt) := norm (∑ p ∈ A, ripple (baryVector A p))

end Angular

theorem Congruent.angular (a : Congruent A D) : Angular.key A=Angular.key D := by
  obtain ⟨g,rfl⟩ := pose_iff.mp a
  unfold Angular.key
  rw [sum_image g.injective.injOn]
  simp only [Pose.bary,Angular.shift,← map_sum,Angular.unchanged]

end Hex.Honey
