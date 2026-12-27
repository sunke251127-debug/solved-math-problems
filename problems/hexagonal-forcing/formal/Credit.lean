import Twin

/-! Injective accounting for zero-defect contacts. The two kinds of
charges are vertices in the original honeycomb. -/
namespace Hex.Honey
open Finset
variable {c : Bool} {F G : Chart c} {T R : Finset Pt} {v : V} {x : Pt}

def LeafPay (T R : Finset Pt) (F : Chart c) (v : V) :=
  v ∈ missed T R c ∧ v ∈ corners (F.f (1,0)) ∧ nbr (F.f (1,0)) ∩ T={F.f (0,1)}
def DeepPay (T : Finset Pt) (F : Chart c) (v : V) :=
  v ∈ colour (buried T) c ∧ star T v={F.f (1,0),F.f (0,1),F.f (1,1)}

theorem miss_ne_deep (h : v ∈ missed T R c) (u : v ∈ colour (buried T) c) : False := by
  have a := in_apex.mp (in_colour.mp (mem_sdiff.mp h).1).1
  have b := in_buried.mp (in_colour.mp u).1
  omega

namespace EndPair
variable (A : EndPair T R F)
include A

theorem earn (N : Narrow T R c) (r : nbr (F.f (1,0)) ∩ T={F.f (0,1)}) :
    ∃ v, LeafPay T R F v := by
  have b := N.mono.each N.apart A.first
  rw [degree_nbr,r,card_singleton] at b
  obtain ⟨v,g⟩ := card_pos.mp (show 0 < (corners (F.f (1,0)) ∩ missed T R c).card by omega)
  exact ⟨_,(mem_inter.mp g).2,(mem_inter.mp g).1,r⟩

theorem charge (b : F.f (1,1) ∈ T) :
    ∃ v, DeepPay T F v := by
  let v := corner (F.f (1,0)) (F.a 1)
  have m : v ∈ colour (buried T) c := F.buried_mark A.first 1 rfl b A.second
  have e : (star T v).card=3 := in_buried.mp (in_colour.mp m).1
  have z := F.angle 1
  have a : F.f (1,0)+dir (F.d 1)=F.f (1,1) := F.move _ _
  have d : F.f (1,0)+dir (F.d (1+1))=F.f (0,1) := F.move _ _
  have g : v ∈ corners (F.f (1,1)) ∧ v ∈ corners (F.f (0,1)) := by
    rw [← a,← d]
    exact (z.both (fun j => v ∈ corners (F.f (1,0)+dir j))).mp
      ⟨(corner_cell ..).mpr (.inr (.inl rfl)),(corner_cell ..).mpr (.inr (.inr rfl))⟩
  refine ⟨v,m,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset (mem_filter.mpr ⟨A.first,has_corner ..⟩)
      (insert_subset (mem_filter.mpr ⟨A.second,g.2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨b,g.1⟩)))
  · rw [e]
    have x : F.f (1,0) ≠ F.f (0,1) := F.ne (by decide +kernel)
    have y : F.f (1,0) ≠ F.f (1,1) := F.ne (by decide +kernel)
    have w : F.f (0,1) ≠ F.f (1,1) := F.ne (by decide +kernel)
    simp [x,y,w]

theorem leaf_unique (N : Narrow T R c) (B : EndPair T R G)
    (a : LeafPay T R F v) (b : LeafPay T R G v) : G.f (0,0)=F.f (0,0) := by
  have c1 : (star T v).card=1 := in_apex.mp (in_colour.mp (mem_sdiff.mp a.1).1).1
  have eq : G.f (1,0)=F.f (1,0) := card_le_one.mp c1.le _
    (mem_filter.mpr ⟨B.first,b.2.1⟩) _ (mem_filter.mpr ⟨A.first,a.2.1⟩)
  have t := b.2.2
  rw [eq,a.2.2] at t
  have te : G.f (0,1)=F.f (0,1) := (singleton_inj.mp t).symm
  have u : Adj (F.f (1,0)) (G.f (0,0)) := by rw [← eq]; exact G.adj (by decide +kernel)
  have w : Adj (F.f (0,1)) (G.f (0,0)) := by rw [← te]; exact G.adj (by decide +kernel)
  have off (p : Pt) (s : Adj (1,0) p) (r : p ≠ (0,1)) : F.f p ∉ T := by
    intro m
    have t : F.f p ∈ nbr (F.f (1,0)) ∩ T := mem_inter.mpr ⟨mem_nbr.mpr (F.adj s),m⟩
    rw [a.2.2,mem_singleton] at t
    exact F.ne r t
  have o : F.f (1,1) ∉ R := by
    intro l
    have h := F.angle 0
    have p := h.both (fun i => F.f (1,0)+dir i ∉ T)
    have r := p.mpr ⟨by rw [F.move];exact off (2,0) (by decide +kernel) (by decide +kernel),
      by rw [F.move];exact off (1,1) (by decide +kernel) (by decide +kernel)⟩
    have g : corner (F.f (1,0)) (F.a 0) ∈ apex T := by
      rw [in_apex,star_size A.first,if_neg r.1,if_neg r.2]
    have m : corner (F.f (1,0)) (F.a 0) ∈ verts R := by
      apply (corner_verts ..).mpr
      right
      have q : F.f (1,0)+dir (F.d (0+1)) ∈ R := by rw [F.move];exact l
      rcases h with ⟨_,h⟩|⟨_,h⟩
      · exact .inr (h ▸ q)
      · exact .inl (h ▸ q)
    have y := N.mono _ g m
    rw [corner_tint,F.shade,if_pos (by rfl)] at y
    exact (Bool.not_eq_self _).mp y
  obtain ⟨i,q⟩ := F.back u
  rw [q] at w ⊢
  have m : F.f ((1,0)+dir i) ∈ R := q ▸ B.at0
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact (F.no_adj (by decide +kernel) w).elim
  · exact (o m).elim
  · exact (w.ne rfl).elim
  · rfl
  · exact (F.no_adj (by decide +kernel) w).elim
  · exact (F.no_adj (by decide +kernel) w).elim
end EndPair
end Hex.Honey
