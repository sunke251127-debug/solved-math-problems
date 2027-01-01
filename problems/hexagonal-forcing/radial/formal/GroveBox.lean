import GroveCounts
import FanTrace

/-! A rectangular choice of six independent parameters. The four shorter rays lie in disjoint intervals and the other four rays all have length at least 4t. -/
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
variable {t u v w i' j' a' b' c' d' d : ℕ}

abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def box (t : ℕ) : Finset Six :=
  range t ×ˢ range t ×ˢ range t ×ˢ range t ×ˢ range t ×ˢ range t

theorem box_mem :
    (i',j',a,b,c,d) ∈ box t ↔ i'<t ∧ j'<t ∧ a<t ∧ b<t ∧ c<t ∧ d<t := by
  simp only [box,mem_product,mem_range]

theorem box_size (t : ℕ) : (box t).card=t^6 := by
  simp only [box,card_product,card_range,pow_succ,pow_zero,one_mul]
  ac_rfl

def lastSize (n x y : ℕ) := (n-3*x-2*y)/2

def GoodPick (n x y z a b c d : ℕ) :=
  Shores.Five.Valid x y z ∧ n=total x y z ∧ a<y ∧ b<x+y ∧ c<z ∧ d<x+z

def picked (n x y z a b c d : ℕ) :=
  record (cells n) x y z (y-1-a) (x+y-1-b) (z-1-c) (x+z-1-d) a b c d

def feed (n : ℕ) : Six → Multiset ℕ
  | (x,y,a,b,c,d) => picked n x y (lastSize n x y) a b c d

def nice (n : ℕ) : Six → Prop
  | (x,y,a,b,c,d) => GoodPick n x y (lastSize n x y) a b c d

noncomputable def nine (n : ℕ) := ((box n).filter (nice n)).image (feed n)

def wide (x y z t : ℕ) := 5*t≤y ∧ 6*t≤x+y ∧ 7*t≤z ∧ 8*t≤x+z
def firstSize (n t i : ℕ) := t+(n+t)%2+2*i
def nextSize (t j : ℕ) := 5*t+j

theorem wide_parameters (m : 35*t≤n) (e : i'<t) (s : j'<t)
    (hx : x=firstSize n t i') (hy : y=nextSize t j') (hz : z=lastSize n x y) :
    Shores.Five.Valid x y z ∧ n=total x y z ∧ wide x y z t := by
  unfold firstSize at hx
  unfold nextSize at hy
  unfold lastSize at hz
  unfold Shores.Five.Valid total wide
  omega

def drawBox (n t : ℕ) : Six → Six
  | (i,j,a,b,c,d) => (firstSize n t i,nextSize t j,a,t+b,2*t+c,3*t+d)

theorem drawBox_in (m : 35*t≤n) {p : Six} (h : p ∈ box t) :
    drawBox n t p ∈ (box n).filter (nice n) := by
  obtain ⟨i,j,a,b,c,d⟩ := p
  obtain ⟨e,s,ha,hb,hc,hd⟩ := box_mem.mp h
  obtain ⟨v,f,q⟩ := wide_parameters m e s rfl rfl rfl
  unfold wide at q
  rw [mem_filter,drawBox,box_mem,nice,GoodPick]
  refine ⟨?_,v,f,?_⟩
  · unfold firstSize nextSize
    omega
  omega

end Forests
end Hex.Honey
