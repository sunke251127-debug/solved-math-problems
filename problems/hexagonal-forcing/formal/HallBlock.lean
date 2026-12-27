import SmallBlock

/-! A list X of black vertices whose entire neighbourhood fits inside
a shorter list Y. No computation of a maximum matching is trusted. -/
namespace Hex.Honey.Grow
open Finset

def hallTest (L X Y : List Pt) : Bool :=
  decide (X.Nodup ∧ Y.length < X.length) &&
    (X.all fun p => L.any fun a => decide (p ∈ Seat.paint true a)) &&
    L.all fun a => (List.finRange 6).all fun i =>
      decide (a+(offsets i).1 ∈ X → a+(offsets i).2 ∈ Y)

theorem hall_bad {L X Y : List Pt} (v : hallTest L X Y=true) : ¬HasPerfect L.toFinset := by
  simp only [hallTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at v
  obtain ⟨⟨⟨n,s⟩,a⟩,b⟩ := v
  rintro ⟨M,m⟩
  have cover (p : X.toFinset) : ∃ q, M p.val q := by
    obtain ⟨u,r,w⟩ := a _ (List.mem_toFinset.mp p.property)
    have g := mem_image_of_mem (fun t => (true,t)) (List.mem_toFinset.mpr w)
    rw [Seat.paint_eq] at g
    have l : B p.val ∈ verts L.toFinset :=
      mem_verts.mpr ⟨_,List.mem_toFinset.mpr r,(in_colour.mp g).1⟩
    obtain ⟨x,y,e,d⟩ := (live_repr ..).mp l
    rcases d with k|k
    · have z : p.val=x := congrArg Prod.snd k
      rw [z]
      exact (m.cover _ _ e).1
    · exact Bool.noConfusion (congrArg Prod.fst k)
  choose f h using cover
  have sub (p : X.toFinset) : f p ∈ Y.toFinset := by
    obtain ⟨u,r,i,w,g⟩ := m.adjacent _ _ (h p)
    have l := b u (List.mem_toFinset.mp r) i (List.mem_finRange _)
    rw [g]
    exact List.mem_toFinset.mpr (l (w ▸ List.mem_toFinset.mp p.property))
  let g := fun p : X.toFinset => (⟨f p,sub p⟩ : Y.toFinset)
  have inj : Function.Injective g := by
    intro p q e
    have t : f p=f q := congrArg Subtype.val e
    exact Subtype.ext (m.right _ _ _ (t ▸ h p) (h q))
  have w := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe,List.toFinset_card_of_nodup n] at w
  exact (not_le.mpr s) (w.trans (List.toFinset_card_le (l:=Y)))

theorem hall {B : List Pt} {U : List Seat} {T : Stock} {k} (X Y : List Pt)
    (v : hallTest (Seat.model B U) X Y=true) : Accept T k B U :=
  fun a => (hall_bad v a.2.1).elim

end Hex.Honey.Grow
