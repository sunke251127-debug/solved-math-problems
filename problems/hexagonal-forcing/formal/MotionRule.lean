import WidePeriod
import LawCounts

/-! A marked 44-cell step after l ordinary steps, followed by r
more. No assumption on the positions of the shared bits is used
beyond the verified seam interfaces. -/
namespace Hex.Honey.Charge
open Polynomial Cases

def WideLaw (P : Patch) (o : Pt) :=
  ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → BlockRow), Transfer P 0 o S f v ∧
    ∀ {R : Type} [CommSemiring R] (z : R) (u v' : Mode),
      channel S v u v' z=wideBlock z u v'

def height (l r : ℕ) := 4*(l+1+r)+4
def lengthOf (l r : ℕ) := 35*(l+1+r)+31

def Motion (P : Patch) (l r : ℕ) :=
  ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → EndRow), Record P 0 S f v ∧
    ∀ {R : Type} [CommSemiring R] (z : R) (o : Mode),
      subtotal S v o z=openAt (height l r-1) (travel z (wideStride (after 0 z l) z) r) z o

variable {P U : Patch} {o : Pt} {l r h : ℕ} {A : Finset Pt}

theorem Motion.insert (q : OpenLaw P 0 l) (w : WideLaw U o)
    (p : Perfect P) (u : Perfect U) (s : Seam P U 0) (e : U.M o o) :
    Motion (relocate (-o) (paste P U)) l 0 := by
  obtain ⟨α,S,f,v,a,b⟩ := q
  obtain ⟨β,T,g,t,c,d⟩ := w
  refine ⟨_,_,_,_,(a.join c p u s e).at_origin,?_⟩
  intro R _ z j
  rw [feed,b,b,b,d,d,d,wide_modes,travel,show 2+0+4*l+5=height l 0-1 by unfold height;omega]

theorem Motion.next (q : Motion P l r) (w : CycleLaw U o)
    (p : Perfect P) (u : Perfect U) (s : Seam P U 0) (e : U.M o o) :
    Motion (relocate (-o) (paste P U)) l (r+1) := by
  obtain ⟨α,S,f,v,a,b⟩ := q
  obtain ⟨β,T,g,t,c,d⟩ := w
  refine ⟨_,_,_,_,(a.join c p u s e).at_origin,?_⟩
  intro R _ z j
  rw [feed,b,b,b,d,d,d,reduce_modes,travel,
    show height l r-1+4=height l (r+1)-1 by unfold height;omega]

structure Pending (P : Patch) (h : ℕ) : Prop where
  disk : Disk P.C h
  pm : Perfect P
  paired : P.M 0 0
  endAt : lineEnd P.C 0

theorem Pending.add {n : ℕ} (a : Pending P h) (g : Disk U.C n) (b : Perfect U)
    (o0 : 0<o.1) (f : lineStart U.C 0) (l' : lineEnd U.C o)
    (m : U.M 0 0) (v : U.M o o) :
    Pending (relocate (-o) (paste P U)) (h+n) := by
  have s : Seam P U 0 := ⟨a.endAt,f,a.paired,m⟩
  have e : lineEnd (paste P U).C o := by
    refine ⟨Or.inr l'.1,?_⟩
    rintro x (h|h)
    · have p := (a.endAt.2 _ h).1
      change x.1 ≤ (0:ℤ) at p
      omega
    exact l'.2 _ h
  refine ⟨(Disk.join a.disk g 0 a.endAt f).translate _,
    shift_perfect _ (s.perfect a.pm b),?_,?_,?_⟩
  · have y : (paste P U).M o o := Or.inr v
    simpa [relocate] using y
  · simpa [relocate,shift] using e.1
  intro x m
  obtain ⟨h₁,h₂⟩ := e.2 _ m
  simp only [Prod.fst_sub,Prod.fst_neg,Prod.snd_sub,Prod.snd_neg,
    Prod.fst_zero,Prod.snd_zero] at h₁ h₂ ⊢
  omega

theorem Motion.read (w : Motion P l r) (a : Pending P h) (c : P.C=areaOf A) :
    (maxima A).card=2*total (l+1+r) ∧
    ∀ j, frequency A j=(X^height l r * moved l r (X : ℕ[X])).coeff j := by
  obtain ⟨α,S,f,v,d,b⟩ := w
  have g {R : Type} [CommSemiring R] (z : R) : grand S v z=z^height l r * moved l r z := by
    rw [close_out,b,b,b,reduce_end,show height l r-1+1=height l r by unfold height;omega]
    rfl
  refine ⟨?_,fun j => ?_⟩
  · rw [d.read_mass a.disk a.pm c,g,one_pow,one_mul,moved_one]
    rfl
  rw [d.read_bins a.disk a.pm c,g]

end Hex.Honey.Charge
