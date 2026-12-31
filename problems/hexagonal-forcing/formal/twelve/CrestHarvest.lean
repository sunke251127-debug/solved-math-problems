import CrestPrice

/-! Preservation through an extension. A connected patch of at least 16 nonterminal cells excludes every positive-defect region, even if its outside boundary has changed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

open Frontier
variable {d h n s : ℕ} {T : QuotientData h n s d} {R : Matrix s}
  {U S : List Pt} {o : Pt} {q j b : ℕ} {L : PortList s}

def Broad (A : List Pt) (R : Matrix s) (f : V → Fin s) (S : List Pt) :=
  linkedList S=true ∧ 16≤S.toFinset.card ∧
    ∀ z ∈ S, z ∈ A ∧ ((∃ i j : I, f (corner z i) ≠ f (corner z j)) ∨
      (let m := f (corner z 0)
       (∃ x, x≠m ∧ (R.up x).testBit m.val=true) ∧
       (∃ y : Fin s, y≠m ∧ (R.up m).testBit y.val=true)))

theorem no_crest_large (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) (m : 16≤ i.val.card) :
    ∀ j, (D.figures j).D=0 := by
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  have f := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at f
  have t : (D.figures i).D=0 ∧ 10≤(D.figures i).q := by omega
  intro j
  by_contra! y
  have w : i≠j := fun r => y (r ▸ t.1)
  have := D.flat_away hk a (Nat.pos_of_ne_zero y) w
  omega

theorem crest_broad (hk : 3≤k) (a : Optimal D.A k)
    (c : TrineCopy T U R o D) (x : Broad U R T.block S) : RealCensus k 0 0 0 := by
  obtain ⟨l,n,b⟩ := x
  have m : S.toFinset ⊆ D.rest := by
    intro z u
    obtain ⟨y,t⟩ := b z (List.mem_toFinset.mp u)
    rcases t with t|⟨⟨x,n,v⟩,⟨u,l,p⟩⟩
    · exact c.inner_cell y t
    refine mem_sdiff.mpr ⟨c.inside _ (c.original y),?_⟩
    intro g
    obtain ⟨w,f⟩ := D.terminals.at_all.mp g
    have e : oldBlock T D (T.block (corner z 0))=w.val :=
      (c.corner_label y 0).symm.trans
        (D.labelled.mp ((D.inRoom.mp (show z ∈ D.room w.val from f)).2 (has_corner z 0))).2
    have h := D.gate w
    rw [← e] at h
    rcases h with h|h
    · exact n (c.faithful (h _ (c.order_iff.mpr (Or.inr v))))
    exact l (c.faithful (h _ (c.order_iff.mpr (Or.inr p))))
  obtain ⟨z,r⟩ := card_pos.mp (by omega : 0<S.toFinset.card)
  let i : D.Area := ⟨component D.rest z,mem_image_of_mem _ (m r)⟩
  have w : S.toFinset ⊆ i.val := by
    intro p g
    refine in_component.mpr ⟨m g,?_⟩
    exact fun P e j => linked_meets l P (fun _ y _ u => e _ (m y) _ (m u)) z r j p g
  exact ⟨D,a,empty_root hk a (no_crest_large hk a i (le_trans n (card_le_card w)))⟩

theorem crest_panel (hk : 3≤k) (a : Optimal D.A k)
    (c : TrineCopy T U R o D) (e : ListedRegion U R T.block o S)
    (v : PanelSize S q b) (z : ListedPorts U R T.block o S L q j 0) (u : 0<b) :
    RealCensus k 0 0 q := by
  obtain ⟨i,d,r⟩ := c.panel hk a e v z
  have p : 0<(D.figures i).D := d.symm ▸ u
  have f := D.plain_panel hk a p r
  exact ⟨D,a,f.1,f.2.1,.inr ⟨i,p,r.1⟩⟩

end Grow.Rooms

end Hex.Honey
