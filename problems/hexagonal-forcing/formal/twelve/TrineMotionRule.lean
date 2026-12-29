import TernaryGroup

/-! The nonidentity action is specified by two bits. The first denotes a reflection, the second a colour exchange. Necessity holds at every positive order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

def Motion (A : Finset Pt) (m s : Bool) :=
  if m then AxisSign s A else s=true ∧ Twofold A

def Cases (k v n q : ℕ) (m s : Bool) :=
  n=0 ∧ (m=true ∨ s=true) ∧
    ((v=1 ∧ q=2 ∧ 9≤k ∧ k%8=1 ∧ m=true ∧ s=false) ∨
     (v=2 ∧ q=2 ∧ 14≤k ∧ k%8=6 ∧ s=true) ∨
     (v=2 ∧ q=4 ∧ 18≤k ∧ k%8=2))

variable {m : Bool}

theorem exists_wheel (w : Motion D.A m s) :
    ∃ p : D.Wheel, p.turns ∧ p.g.mirror=m ∧ (!tint p.g.turn)=s := by
  cases m
  · obtain ⟨e,g,r,l⟩ := w
    let p : D.Wheel := ⟨g,r.twice,by rw [funext g.action];exact l⟩
    exact ⟨p,.inr r.switch,r.1,r.switch.trans e.symm⟩
  obtain ⟨g,b,c,l⟩ := w
  let p : D.Wheel :=
    ⟨g,g.mirror_square b (card_pos.mpr D.flat.non) l,by rw [funext g.action];exact l⟩
  exact ⟨p,.inl b,b,c⟩

theorem necessary (hk : 1≤k) (a : Optimal A k) (x : 0<v)
    (g : ShowsMode A v n q) (w : Motion A m s) : Cases k v n q m s := by
  have l := lower hk a (shape_triple g x)
  have y : 3≤k := by omega
  obtain ⟨D,rfl,f⟩ := g
  obtain ⟨p,d,rfl,rfl⟩ := exists_wheel (D:=D) w
  obtain ⟨rfl,rfl,e⟩ := f
  rcases e with ⟨e,_⟩|⟨_,r,t,rfl⟩
  · omega
  have b := (D.fork_bound trine_tables y a t).1
  by_cases u : (D.forks 3).card=1
  · obtain ⟨m,s,z,i,j,n⟩ := p.single_order y a t d u
    exact ⟨by rw [n,card_empty],d,.inl ⟨u,z,i,j,m,s⟩⟩
  have two : (D.forks 3).card=2 := by omega
  have l := (D.double_profile trine_tables y a t two.ge).2.2.2.1
  refine ⟨by rw [l,card_empty],d,.inr ?_⟩
  exact (p.double_order y a t d two).imp (fun f => ⟨two,f⟩) (fun f => ⟨two,f⟩)

theorem has_motion (hk : 1≤k) (a : Optimal A k) (t : HasTriple A)
    (u : ¬Asymmetric A) : ∃ m s, Motion A m s := by
  rcases (three_groups hk a t).resolve_left u with b|⟨s,b⟩
  · exact ⟨false,true,rfl,b.1⟩
  exact ⟨true,s,b.2⟩

theorem reading (hk : 1≤k) (a : Optimal A k) (t : HasTriple A)
    (w : Motion A m s) : ∃ u z, ShowsMode A u 0 z ∧ Cases k u 0 z m s := by
  obtain ⟨D,rfl,b⟩ := t
  obtain ⟨q,y⟩ := D.has_mode hk a
  have u := (shape_mode D rfl).mpr y
  have z := necessary hk a (card_pos.mpr b) u w
  rw [z.1] at u z
  exact ⟨_,_,u,z⟩

end Ternary

end Hex.Honey
