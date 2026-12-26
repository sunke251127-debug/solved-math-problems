import Basics
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! An arbitrary collection of large units and intervening four-terminal
units, described directly by their inequalities. Each short unit has
the source and the sink at its two junctions supplied by large units. -/
namespace Hex.Modules
open Finset

variable {I V : Type}
theorem pieces [Fintype I] {P : Family V} (part : V → Option I)
    (vary : ∀ f, P f → ∀ i, ∃ g, P g ∧ g ≠ f ∧ ∀ v, f v ≠ g v → part v = some i) :
    Lower P (Fintype.card I) := by
  classical
  intro f hf S hs
  have hsub : (univ : Finset I).image (@some I) ⊆ S.image part := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨g,hg,ne,out⟩ := vary _ hf i
    obtain ⟨v,hv,hne⟩ := must_hit hs hg ne
    exact mem_image.mpr ⟨v,hv,out v hne⟩
  have h := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ he => Option.some.inj he),card_univ] at h
  exact h

inductive Arm | G | X | Y | Z | A deriving DecidableEq
inductive Small | H | X | Y0 | Y1 | Z | B deriving DecidableEq

structure Link (U J W : Type) where
  atUnit : J → U
  before : W → U
  after : W → U

abbrev Slot (U J W : Type) := (U × Bool) ⊕ J ⊕ W
abbrev Var (U J W : Type) := U ⊕ (U × Bool) × Arm ⊕ J × Bool ⊕ W × Small
variable {U J W : Type}

def core (i : U) : Var U J W := .inl i
def arm (i : U × Bool) (b : Arm) : Var U J W := .inr (.inl (i,b))
def twig (i : J) (b : Bool) : Var U J W := .inr (.inr (.inl (i,b)))
def small (i : W) (b : Small) : Var U J W := .inr (.inr (.inr (i,b)))

def area : Var U J W → Option (Slot U J W)
  | .inl _ => none
  | .inr (.inl (i,_)) => some (.inl i)
  | .inr (.inr (.inl (i,_))) => some (.inr (.inl i))
  | .inr (.inr (.inr (i,_))) => some (.inr (.inr i))

def le (a b : Bool) := a=true → b=true
def largeOK (c : Bool) (a : Arm → Bool) : Prop :=
  le (a .G) (a .X) ∧ le (a .X) (a .Y) ∧ le (a .Y) (a .Z) ∧
  le (a .Z) (a .A) ∧ le (a .X) c ∧ le c (a .Z)

def middleOK (c : Bool) (p : Bool → Bool) : Prop :=
  le (p false) c ∧ le c (p true)

def smallOK (g a : Bool) (b : Small → Bool) : Prop :=
  le g (b .X) ∧ le (b .H) (b .X) ∧ le (b .X) (b .Y0) ∧
  le (b .X) (b .Y1) ∧ le (b .Y0) (b .Z) ∧ le (b .Y1) (b .Z) ∧
  le (b .Z) a ∧ le (b .Z) (b .B)

def valid (L : Link U J W) : Family (Var U J W) := fun f =>
  (∀ i, largeOK (f (core i.1)) (fun b => f (arm i b))) ∧
  (∀ j, middleOK (f (core (L.atUnit j))) (fun b => f (twig j b))) ∧
  (∀ w, smallOK (f (arm (L.before w,true) .G)) (f (arm (L.after w,false) .A))
     (fun b => f (small w b)))

def pins : Slot U J W → Var U J W
  | .inl i => arm i .G
  | .inr (.inl j) => twig j false
  | .inr (.inr w) => small w .H

theorem upper [Fintype U] [Fintype J] [Fintype W] (L : Link U J W) :
    Upper (valid L) (Fintype.card (Slot U J W)) := by
  classical
  refine ⟨fun _ => true,by simp [valid,largeOK,middleOK,smallOK,le],
    univ.image pins,?_,card_image_le.trans_eq card_univ⟩
  intro f hf h
  have allpins (i : Slot U J W) : f (pins i) = true :=
    (h _ (mem_image_of_mem _ (mem_univ i))).symm
  have allArm (i : U × Bool) : (∀ b, f (arm i b)=true) ∧ f (core i.1)=true := by
    obtain ⟨gx,xy,yz,za,xc,_⟩ := hf.1 i
    have g : f (arm i .G) = true := allpins (.inl i)
    have x := gx g
    have y := xy x
    have z := yz y
    exact ⟨by intro b;cases b;exact g;exact x;exact y;exact z;exact za z,xc x⟩
  funext v
  rcases v with u|⟨i,z⟩|⟨j,z⟩|⟨w,z⟩
  · exact (allArm (u,false)).2
  · exact (allArm i).1 z
  · have t : f (twig j false) = true := allpins (.inr (.inl j))
    cases z
    · exact t
    · exact (hf.2.1 j).2 ((hf.2.1 j).1 t)
  · obtain ⟨_,hx,xy,xt,yz,_,_,zb⟩ := hf.2.2 w
    have a : f (small w .H) = true := allpins (.inr (.inr w))
    have x := hx a
    have y := xy x
    have z' := yz y
    cases z
    · exact a
    · exact x
    · exact y
    · exact xt x
    · exact z'
    · exact zb z'

/-- These changes can only relax outside inequalities at the two ends. -/
def freshArm (b : Bool) : Arm → Bool
  | .G | .X => false
  | .Y => b
  | .Z | .A => true

def freshTwig (c b d : Bool) := if d then c || b else c && b

def freshSmall (g b : Bool) : Small → Bool
  | .H => g && b
  | .B => g || b
  | _ => g

theorem small_fresh {g a : Bool} {f : Small → Bool} (h : smallOK g a f) (b : Bool) :
    smallOK g a (freshSmall g b) := by
  have lt : le g a := fun t => h.2.2.2.2.2.2.1 (h.2.2.2.2.1 (h.2.2.1 (h.1 t)))
  cases g <;> cases b <;> simp_all [le,smallOK,freshSmall]
end Hex.Modules
