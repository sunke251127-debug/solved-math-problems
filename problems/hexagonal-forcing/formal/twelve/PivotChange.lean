import NonaBlock

/-! Legal Boolean states are intrinsic to the finite board. A change of perfect matching preserves a marked pivot, including the option to reset it. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {P Q : Patch} {f : State} {U : Finset V} {b : Bool}

theorem Legal.rematch (h : Flat A) (l : P.C=areaOf A) (r : Q.C=areaOf A)
    (x : Perfect P) (y : Perfect Q) (u : Legal P f) : Legal Q f := by
  obtain ⟨C,M⟩ := P
  obtain ⟨E,N⟩ := Q
  change C=areaOf A at l
  change E=areaOf A at r
  subst C E
  let D : World := ⟨A,M,h,x⟩
  let G : World := ⟨A,N,h,y⟩
  have a := selected_max D.pm D.named u
  have v := truth_legal G.pm G.named (X:=selected D.pairs f) a
  refine v.eqOn G.pm ?_
  intro i m
  have z : f i=i.1 ↔ truth (selected D.pairs f) i=i.1 := by
    rw [truth_mem,selected_iff D.pm D.named u,and_iff_right (show Live D.patch.C i from m)]
  exact (by decide : ∀ a b c : Bool, (a=c ↔ b=c) → a=b) _ _ _ z

theorem PivotAt.rematch (v : PivotAt P U b k) (h : Flat A)
    (l : P.C=areaOf A) (r : Q.C=areaOf A) (y : Perfect Q) :
    PivotAt Q U b 0 := by
  have e : P.C=Q.C := l.trans r.symm
  have back {f : State} (z : Legal Q f) := z.rematch h r l y v.perfect
  refine ⟨y,fun i a => e ▸ v.live i a,fun f g => v.same f (back g),?_,?_⟩
  · intro f m g w d
    exact (v.reset f (back m) g (fun i z => w i (e ▸ z)) d).rematch h l r v.perfect y
  exact fun _ _ _ n => False.elim (Nat.not_lt_zero _ n)

end Hex.Honey
