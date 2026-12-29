import OneSocket
import PanelFit

/-! A single attachment. The left body fixes the local frame up
to reflection. Occupied cells of the right arm use that frame. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}


def Heads (S : Stock) (L : List Panel) :=
  ∀ B ∈ S, ∃ x ∈ L, B=x.cells ∨ same B (x.cells.map Prod.swap)=true

def AtLeft (k n : ℕ) (x : Panel) :=
  x.ok ∧ (basePair++x.cells).Nodup ∧ (basePair++x.cells).length=n ∧
    BaseCost (basePair++x.cells).toFinset basePair.toFinset true k

def AtRight (k m : ℕ) (L : List Panel) (y : Panel) :=
  (∀ x ∈ L, clearPair x y=false) ∨ (y.ok ∧ y.cells.Nodup ∧ y.cells.length=m ∧
    Limb basePair.toFinset y.cells.toFinset true k)

def EachPanel (P : Panel → Prop) (L : List Panel) := ∀ x ∈ L, P x

theorem EachPanel.cons {P : Panel → Prop} (q : P x) (l : EachPanel P L) :
    EachPanel P (x::L) := by
  intro v e
  rcases List.mem_cons.mp e with rfl|e
  · exact q
  exact l _ e

theorem EachPanel.nil (P : Panel → Prop) : EachPanel P [] := by simp [EachPanel]

theorem EachPanel.append {P : Panel → Prop} (a : EachPanel P L) (b : EachPanel P R) :
    EachPanel P (L++R) := fun _ m => (List.mem_append.mp m).elim (a _) (b _)

theorem AtLeft.ready {j u v : ℕ}
    (g : BaseCost (basePair++X).toFinset basePair.toFinset true a)
    (w : (Panel.mk X j u v).ok) (d : (basePair++X).Nodup) (e : (basePair++X).length=n) :
    AtLeft a n ⟨X,j,u,v⟩ := ⟨w,d,e,g⟩

theorem AtRight.ready {j u v : ℕ}
    (g : Limb basePair.toFinset Y.toFinset true b)
    (w : (Panel.mk Y j u v).ok) (d : Y.Nodup) (e : Y.length=m) :
    AtRight b m L ⟨Y,j,u,v⟩ := Or.inr ⟨w,d,e,g⟩

theorem pair_sound (l : EachPanel (AtLeft a n) L) (r : EachPanel (AtRight b m L) R)
    (p : 1≤a+b) (d : n+m=Hex.Honey.H (a+b)) :
    SoundStock (a+b) (layouts false basePair L R) := by
  intro B z
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp z
  obtain ⟨wx,dx,ex,g⟩ := l _ i
  obtain ⟨wy,dy,ey,f⟩ := (r _ j).resolve_left (by intro h;rw [h _ i] at v;contradiction)
  have ab := apart_of_clear wx wy v
  have h : Apart ((basePair++x.cells).toFinset \ basePair.toFinset) y.cells.toFinset := by
    rw [List.toFinset_append]
    exact fun _ u => ab _ ((mem_union.mp (mem_sdiff.mp u).1).resolve_left (mem_sdiff.mp u).2)
  refine ⟨?_,join_fresh dx dy (disjoint_patch f.clear h)⟩
  rw [List.toFinset_append]
  exact g.join f h p (by rw [List.toFinset_card_of_nodup dx,List.toFinset_card_of_nodup dy,ex,ey,d])

end Hex.Honey.Grow

namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


variable {S T W : Stock} {L R : List Grow.Panel}

theorem choose_head (h : (D.sector j).Compact) (m : t ∈ D.split.neighbors j)
    (l : D.BranchList j t S) (q : Heads S L) :
    ∃ (F : Chart (D.hue t.val)), D.Dock j t F ∧
      ∃ x ∈ L, D.branchBody j t=x.cells.toFinset.image F.f := by
  obtain ⟨F,z⟩ := D.dock_exists h m
  obtain ⟨B,b,e⟩ := l F z
  obtain ⟨x,i,u|u⟩ := q _ b
  · exact ⟨F,z,x,i,u ▸ e⟩
  refine ⟨F.swap,z.swap,x,i,?_⟩
  rw [e,same_iff.mp u,map_list,image_image]
  rfl

theorem pair_whole (hk : 3≤k) (a : Optimal D.A k) (n : i≠j)
    (u : D.joint i={t}) (v : D.joint j={t}) (d : D.numRegion t=2)
    (g : (D.clip j).card+(D.clip i).card=H k)
    (l : D.BranchList j t S) (r : D.BranchList i t T) (y : TailList T W)
    (q : Heads S L) (f : R.map Panel.cells=W)
    {E : List (List (ℕ × ℕ))} (e : certified L R E=true) :
    Within (layouts false basePair L R) D.A := by
  have a₁ := (D.at_joint.mp (show t ∈ D.joint i by simp [u])).1
  have a₂ := (D.at_joint.mp (show t ∈ D.joint j by simp [v])).1
  have h := D.trim_optimal hk a t
  obtain ⟨F,m,x,b,z⟩ := D.choose_head (h.small j) a₂ l q
  obtain ⟨Y,o,w⟩ := D.wing_placed h d n a₁ m r y
  rw [← f] at o
  obtain ⟨v',j',rfl⟩ := List.mem_map.mp o
  have far := D.wing_far n a₁ a₂
  rw [z,w] at far
  refine within_layout e (by intro u;contradiction)
    ⟨x,b,v',j',Apart.back F far,_,F,?_⟩
  rw [image_union,image_union,← z,← w,← D.front_pair (h.small j) m,union_comm _ (D.branchBody j t),
    D.body_cap a₂]
  obtain ⟨sub,y⟩ := D.wing_size h d a₁ a₂
  symm
  apply eq_of_subset_of_card_le (union_subset (D.clip_card (h.small j)).1 sub)
  rw [card_union_of_disjoint (D.wing_disjoint n a₁ a₂),y,g,a.2.2.2]

end Hex.Honey.World
