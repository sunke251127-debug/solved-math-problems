import TwinKit

/-! Sequences of marked pieces. In particular, the head is allowed
to depend on the residue but all subsequent pieces have weight zero. -/
namespace Hex.Honey.Charge
open Series Finset

inductive Signal (r : ℕ) where
  | beginAt (i : Fin (seeds r))
  | add (i : Fin 6) (p : Signal r)
  deriving DecidableEq

namespace Signal
variable {r : ℕ}

def len : Signal r → ℕ
  | .beginAt _ => 0
  | .add _ p => p.len+1

def pure (b : Bool) : Signal r → Prop
  | .beginAt _ => True
  | .add i p => pureTag i b ∧ pure b p

def pool (r : ℕ) : ℕ → Finset (Signal r)
  | 0 => univ.image beginAt
  | n+1 => ((univ : Finset (Fin 6)) ×ˢ pool r n).image fun v => add v.1 v.2

theorem pool_card (n : ℕ) : (pool r n).card=seeds r * 6^n := by
  induction n with
  | zero => rw [pool,card_image_of_injective _ (show Function.Injective (@beginAt r) from fun _ _ e => beginAt.inj e),card_univ,Fintype.card_fin];simp
  | succ n ih =>
    have inj : Function.Injective fun v : Fin 6 × Signal r => add v.1 v.2 := by
      rintro ⟨i,x⟩ ⟨j,y⟩ e
      simpa using e
    rw [pool,card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin,ih,pow_succ]
    ring

theorem in_pool {V : Signal r} {n : ℕ} : V ∈ pool r n ↔ V.len=n := by
  induction V generalizing n with
  | beginAt i => cases n <;> simp [pool,len]
  | add i p ih =>
    cases n with
    | zero => simp [pool,len]
    | succ n => simp [pool,len,ih]

end Signal

structure Atlas (r : ℕ) where
  first : Heads r
  step : Steps

namespace Atlas
variable {r : ℕ} (D : Atlas r) {W V : Signal r}

def draw : Signal r → Finset Pt
  | .beginAt a => (D.first.tile a).body
  | .add b w => (D.step.tile b).put (draw w)

def span : Signal r → ℤ
  | .beginAt a => (D.first.tile a).w
  | .add b w => span w + (D.step.tile b).w

def drop : Signal r → ℤ
  | .beginAt a => (D.first.tile a).d
  | .add b w => drop w + (D.step.tile b).d

theorem geometry (W : Signal r) :
    Framed (D.draw W) (D.span W) (D.drop W) (-1) ∧
    2+2*(W.len:ℤ) ≤ D.drop W ∧
    3+4*(W.len:ℤ) ≤ D.span W-D.drop W ∧
    7+12*(W.len:ℤ) ≤ D.span W := by
  induction W with
  | beginAt a =>
    obtain ⟨x,y,z,s,_,_⟩ := (D.first.spec a).check
    have h := x.2.2.1
    change 3 ≤ (D.first.tile a).w-(D.first.tile a).d at h
    have m := x.base
    rw [y] at m
    exact ⟨m,by simp [drop,Signal.len,z],by simp [drop,span,Signal.len,h],
      by simp [span,Signal.len,s]⟩
  | add b W ih =>
    obtain ⟨x,y,z,s,_,_,_,_⟩ := (D.step.spec b).check
    have h := x.2.2.1
    change 4 ≤ (D.step.tile b).w-(D.step.tile b).d at h
    obtain ⟨t,u,v,w⟩ := ih
    have m := x.more t (by omega) (by omega)
    rw [y] at m
    refine ⟨m,?_,?_,?_⟩ <;> simp only [drop,span,Signal.len,Nat.cast_add,Nat.cast_one] <;> omega

theorem broad (h : 0<W.len) : Long (D.draw W) (D.span W) (D.drop W) (-1) := by
  obtain ⟨t,x,y,_⟩ := D.geometry W
  exact ⟨t,by omega,by omega⟩

theorem built (W : Signal r) : Built (D.draw W) r W.len := by
  induction W with
  | beginAt a => exact (D.first.spec a).built
  | add b W ih => exact (D.step.spec b).extend ih

theorem read (h : W.len=V.len) (g : D.draw W=D.draw V) : W=V := by
  induction W generalizing V with
  | beginAt a =>
    cases V with
    | beginAt b => exact congrArg _ (D.first.different a b g)
    | add i p => simp [Signal.len] at h
  | add i p ih =>
    cases V with
    | beginAt b => simp [Signal.len] at h
    | add j q =>
      have s := (D.step.spec i).check.1
      have t := (D.step.spec j).check.1
      have u := (D.geometry p).1
      have v := (D.geometry q).1
      have c : i=j := by_contra fun n => s.separate t u v (D.step.different i j n) g
      subst j
      apply congrArg (Signal.add i)
      apply ih (Nat.succ.inj h)
      ext x
      by_cases z : x.1 ≤ 0
      · rw [← s.tail (A:=D.draw p) z,← s.tail (A:=D.draw q) z]
        exact Iff.of_eq (congrArg (fun A : Finset Pt => x-(D.step.tile i).exit ∈ A) g)
      exact iff_of_false (fun m => z (u.bound _ m).2.1) (fun m => z (v.bound _ m).2.1)

theorem decode (h : 0<W.len) (e : W.len=V.len)
    (s : Parallel (D.draw W) (D.draw V)) : W=V := by
  rcases s.forms (D.geometry W).1 (D.geometry V).1 with g|g
  · exact D.read e g.symm
  exfalso
  cases W with
  | beginAt a => simp [Signal.len] at h
  | add i W =>
    cases V with
    | beginAt a => simp [Signal.len] at e
    | add j V =>
      rw [← (D.step.spec i).check.2.1] at g
      exact (D.step.spec i).check.1.oblique (D.step.spec j).check.1
        (D.geometry W).1 (D.geometry V).1 (D.step.skew i j) g

end Atlas
end Hex.Honey.Charge
