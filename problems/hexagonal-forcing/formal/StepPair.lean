import DistanceWords

/-! A pair of attainable minimum coefficients is always written in increasing order. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}
open Low
open scoped Classical
variable {x y u v d : ℕ}

def arrange (x y : ℕ) := (min x y,max x y)

def bottomPairs (k d : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ bottoms k ∧ p.2 ∈ bottoms k ∧ p.1<p.2 ∧ p.2-p.1=d}

def bottomSteps (k : ℕ) := {d | (bottomPairs k d).Nonempty}

noncomputable def viewed (k : ℕ) (W L : List ℕ) := arrange (readout k W k) (readout k L k)

def shortest (k n r : ℕ) : Set (ℕ × ℕ) :=
  {s | ∃ W L, Pick n r W L ∧ s=viewed k W L}

theorem arrange_ok (w : x ∈ bottoms k) (v : y ∈ bottoms k) (p : 0<d) (e : apart x y=d) :
    arrange x y ∈ bottomPairs k d := by
  unfold apart at e
  rcases lt_trichotomy x y with h|h|h
  · rw [arrange,min_eq_left h.le,max_eq_right h.le]
    exact ⟨w,v,h,by dsimp;omega⟩
  · omega
  rw [arrange,min_eq_right h.le,max_eq_left h.le]
  exact ⟨v,w,h,by dsimp;omega⟩

theorem family_steps (h : Family k n r) (p : 3≤n) (g : 1≤r)
    (w : x ∈ bottoms k) (v : y ∈ bottoms k) (f : x<y) :
    stepValue n r≤y-x ∧ (y-x=stepValue n r → (x,y) ∈ shortest k n r) := by
  obtain ⟨A,a,rfl⟩ := w
  obtain ⟨B,b,rfl⟩ := v
  obtain ⟨W,w,e⟩ := h.member a
  obtain ⟨L,t,q⟩ := h.member b
  rw [e,q] at f ⊢
  obtain ⟨i,j⟩ := words_iff.mp w
  obtain ⟨m,l⟩ := words_iff.mp t
  have u : readout k W≠readout k L := by intro u;rw [u] at f;omega
  obtain ⟨o,y⟩ := distance_words p g h.small i m j l u
  rw [show apart (readout k W k) (readout k L k)=readout k L k-readout k W k by
    unfold apart;omega] at o y
  refine ⟨o,fun d => ?_⟩
  obtain ⟨X,Y,hx,z⟩ := y.mp d
  refine ⟨X,Y,hx,?_⟩
  rcases z with ⟨s,t⟩|⟨s,t⟩
  · rw [s,t] at f ⊢
    rw [viewed,arrange,min_eq_left f.le,max_eq_right f.le]
  rw [s,t] at f ⊢
  rw [viewed,arrange,min_eq_right f.le,max_eq_left f.le]

theorem Family.shortest_eq (h : Family k n r) (p : 3≤n) (g : 1≤r) :
    bottomPairs k (stepValue n r)=shortest k n r := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨a,b,v,z⟩
    exact (family_steps h p g a b v).2 z
  rintro ⟨W,L,w,u⟩
  rw [u]
  obtain ⟨l,z,b,c⟩ := w.legal p
  exact arrange_ok (h.bottom_member (words_iff.mpr ⟨l,b⟩))
    (h.bottom_member (words_iff.mpr ⟨z,c⟩)) (step_pos _ g h.small) (w.attains p k)

theorem Family.least_bottom (h : Family k n r) (p : 3≤n) (g : 1≤r) :
    IsLeast (bottomSteps k) (stepValue n r) := by
  constructor
  · obtain ⟨W,L,w⟩ := pick_exists n g h.small
    change (bottomPairs k (stepValue n r)).Nonempty
    rw [h.shortest_eq p g]
    exact ⟨_,W,L,w,rfl⟩
  rintro _ ⟨⟨x,y⟩,a,b,v,rfl⟩
  exact (family_steps h p g a b v).1

end Hex.Honey.Radial
