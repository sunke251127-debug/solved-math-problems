import BranchReach
import BranchVerify

/-! The four intrinsic numbers recover the entire directed tree. No choice of growth order or matching affects this description. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
theorem formation_sixteen (a : Optimal D.A 16) (g : D.gap r=1) :
    ∃ t, Formation16 r t := by
  obtain ⟨s,w,_⟩ := D.one_root (n:=3) (by decide) a g
  have n : 1<Fintype.card D.Area := by omega
  have h : 2*(D.hubSet r).card+(D.zeroPorts r).card=6 :=
    (D.root_profile (n:=3) (by decide) a g).1
  have f : 2*(D.sinkSet r).card=6+(D.zeroPorts r).card :=
    (D.root_profile (n:=3) (by decide) a g).2.1
  have z := D.downstream_card r
  have t := D.root_degrees (n:=3) (by decide) a g
  dsimp only at t
  rcases t with ⟨u,_,_,v,o⟩|⟨u,_,_,v,_⟩|⟨u,_,_,v,_⟩
  · exact s.reach_four n (by omega) (by omega) u v o
  · exact s.reach_six n (by omega) (by omega) u v
  exact s.reach_eight n (by omega) (by omega) u v

theorem formation_iff (a : Optimal D.A 16) (g : D.gap r=1) (t : Branch16) :
    Formation16 r t ↔ D.rootData r=t.code := by
  refine ⟨Formation16.signature,fun e => ?_⟩
  obtain ⟨z,b⟩ := formation_sixteen a g
  exact (Branch16.injects (b.signature.symm.trans e)) ▸ b

theorem tree16_unique (a : Optimal D.A 16) :
    ∃! p : D.Area × Branch16, D.gap p.1=1 ∧ Formation16 p.1 p.2 := by
  obtain ⟨r,g,u⟩ := D.unique_gap (n:=3) a
  obtain ⟨b,e⟩ := formation_sixteen a g
  refine ⟨(r,b),⟨g,e⟩,?_⟩
  rintro ⟨x,y⟩ ⟨m,z⟩
  change D.gap x=1 at m
  change Formation16 x y at z
  have w := u x m
  subst x
  exact Prod.ext rfl (Branch16.injects (z.signature.symm.trans e.signature))

theorem formation_intrinsic {E : World} {l : E.Area} {s t : Branch16}
    (a : Optimal D.A 16) (b : Optimal E.A 16) (c : Congruent D.A E.A)
    (g : D.gap r=1) (v : E.gap l=1)
    (x : Formation16 r s) (y : Formation16 l t) : s=t := by
  have h := signature_intrinsic (n:=3) (by decide) a b c g v
  exact Branch16.injects (x.signature.symm.trans (h.symm.trans y.signature))

theorem symmetric_form {t : Branch16} (a : Optimal D.A 16) (g : D.gap r=1)
    (x : Formation16 r t) (v : ¬Asymmetric D.A) : t=.evenSix ∨ t=.starSix := by
  rcases D.sym_rows16 a g v with h|h
  · exact .inl (Branch16.injects (x.signature.symm.trans h))
  · exact .inr (Branch16.injects (x.signature.symm.trans h))

end Hex.Honey.World
