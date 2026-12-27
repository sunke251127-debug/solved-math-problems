import Markers

/-! Only two linear maps reverse the longest coordinate.
Their local effects on either side of a marker are different. -/
namespace Hex.Honey.Charge
open Finset Series

def spin (b : Bool) (p : Pt) : Pt :=
  if b then (-p.1,-p.2) else (-p.1,p.1+p.2)

def turn (b : Bool) (v p : Pt) := v+spin b p

def Mirrors (A C : Finset Pt) (b : Bool) := ∃ v, C=A.image (turn b v)

theorem twirl (b : Bool) (v : Pt) : Function.Injective (turn b v) := by
  intro x y e
  cases b <;> simp [turn,spin,Prod.ext_iff] at e ⊢ <;> omega

theorem hop (b : Bool) (x p q : Pt) : turn b x (p+q)=turn b x p + spin b q := by
  cases b <;> ext <;> simp [turn,spin] <;> omega

variable {A C : Finset Pt} {w : ℤ} {b : Bool}

theorem Mirrors.congruent (g : Mirrors A C b) : Congruent A C := by
  obtain ⟨v,rfl⟩ := g
  apply Congruent.pose_iff.mpr
  cases b
  · exact ⟨⟨v,1,true⟩,by apply congrArg (fun f => A.image f);funext p;ext <;> simp [Pose.map,Chart.rot,turn,spin,add_comm]⟩
  exact ⟨⟨v,3,false⟩,by apply congrArg (fun f => A.image f);funext p;ext <;> simp [Pose.map,Chart.rot,turn,spin]⟩

theorem mirror_of_back (g : Backward A C w) : ∃ b, Mirrors A C b := by
  obtain ⟨c,F,rfl,h⟩ := g
  suffices ∃ b, F.f=turn b (F.f 0) by
    obtain ⟨b,t⟩ := this
    exact ⟨b,_,congrArg (fun f => A.image f) t⟩
  obtain ⟨⟨z,i,b⟩,e⟩ := F.poses
  rw [e] at h ⊢
  have h0 := h (0,0)
  have h1 := h (1,0)
  have h2 := h (0,1)
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [Pose.map,Chart.rot] at h0 h1 h2 <;> try omega
  · exact ⟨false,by funext p;ext <;> simp [Pose.map,Chart.rot,turn,spin,add_comm]⟩
  exact ⟨true,by funext p;ext <;> simp [Pose.map,Chart.rot,turn,spin]⟩

theorem Mirrors.allows (g : Mirrors A C b) (m : Marked C) : Allows A b := by
  obtain ⟨v,rfl⟩ := g
  intro p h
  have u : single (A.image (turn b v)) (turn b v p) := by
    refine ⟨mem_image_of_mem _ h.1,?_⟩
    intro q z e
    obtain ⟨y,s,rfl⟩ := mem_image.mp z
    apply congrArg
    apply h.2 _ s
    cases b <;> simp [turn,spin] at e <;> omega
  have q := (m _ u).2
  have t (x : Pt) (j : turn b v p + spin b x ∈ A.image (turn b v)) : p+x ∈ A := by
    rw [← hop] at j
    obtain ⟨q,a,e⟩ := mem_image.mp j
    exact (twirl b v e) ▸ a
  cases b
  · exact ⟨t (3,-3) q.1,t (3,-4) q.2⟩
  exact ⟨t (3,0) q.1,t (3,1) q.2⟩

theorem Atlas.reversal (D : Atlas 0) {W V : Signal 0} (h : 0<W.len)
    (e : W.len=V.len) (g : Congruent (D.draw W) (D.draw V)) :
    W=V ∨ ∃ b, W.pure b ∧ Mirrors (D.draw W) (D.draw V) b := by
  rcases ((D.broad h).sign (D.broad (e ▸ h)) g).2 with a|a
  · exact .inl (D.decode h e a)
  obtain ⟨b,z⟩ := mirror_of_back a
  exact .inr ⟨b,D.pure_of_allowed (z.allows (D.marked V)),z⟩

end Hex.Honey.Charge
