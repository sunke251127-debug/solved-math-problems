import PayCell
/-! No two charged pins use the same touching cell. Two consecutive
sides give a common predecessor. With four sides there is one corner. -/
namespace Hex.Honey
set_option maxHeartbeats 12000000 in
theorem four_flags (m : Mask) (c : Bool) (r : runs m c) (a : six m=4) :
    ∀ j k, flag m j=false → flag m k=false → j=k := by
  revert c r a
  refine cases6 (P:=fun s => ∀ c, runs s c → six s=4 →
    ∀ j k, flag s j=false → flag s k=false → j=k) ?_ m
  decide +kernel
end Hex.Honey
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

variable {u : Pt} {p : D.Area → Bool} {r : D.Area → ℕ}

theorem one_middle (a : D.Separated) (no : (D.figures i).y=0) (m : u ∈ i.val)
    {t : D.Gate} (h : t ∈ (D.sector i).tags u) (b1 : t.val ∈ D.starts (p i))
    (hx : x ∈ D.billSet p r i) (hy : y ∈ D.billSet p r i)
    (x1 : x ∈ D.middles i) (y1 : y ∈ D.middles i)
    {j k} (x2 : D.lab (corner u j)=x) (x3 : tint j=(!(p i)))
    (y2 : D.lab (corner u k)=y) (y3 : tint k=(!(p i))) : x=y := by
  let Q := D.sector i
  let z := ringBits (D.room t.val) u
  have reg : runs z (p i) := by
    have e : Q.hue t=p i := (D.side_eq a (D.gate t)).mp b1
    exact e ▸ (Q.regular t).pattern u m
  have off (w) (v : D.lab (corner u w) ∈ D.middles i) : flag z w=false := by
    refine Bool.eq_false_iff.mpr (fun e => (D.atMiddle.mp v).2 ?_)
    exact ((D.at_flag m t w).mpr e).symm ▸ t.property
  have j0 := off j (x2.symm ▸ x1)
  have k0 := off k (y2.symm ▸ y1)
  have v : 0 < six z := by
    have val := Q.tag.mp h
    rw [degree_six] at val
    exact val
  obtain l|⟨d|d,_⟩ := checked_runs z (p i) reg
  · omega
  · obtain ⟨s,g,l,w⟩ := across_contact z (p i) reg d
    have b0 : D.lab (corner u s) ∈ D.middles i := by
      refine D.atMiddle.mpr ⟨D.atVertex (has_vertex m s),?_⟩
      intro q
      have := card_le_one.mp (Q.none_double no m) _
        (D.tag_of_corner m s ⟨_,q⟩ rfl) _ h
      exact Bool.false_ne_true (g.symm.trans ((D.at_flag m t s).mp (congrArg Subtype.val this)))
    have unit (b) (hb : b ∈ D.billSet p r i) (a1 : b ∈ D.middles i)
        (n) (e : D.lab (corner u n)=b) (ve : n=s-1 ∨ n=s+1) :
        D.lab (corner u s)=b := by
      apply (D.pin_as (D.layer_mid p a1)).mp (D.bill_member hb).2 _ (D.layer_mid p b0)
      rw [← e]
      rcases ve with rfl|rfl
      · exact D.prev_arc (D.area_sub i m) l
      · exact D.next_arc (D.area_sub i m) l
    exact (unit _ hx x1 _ x2 (w j j0 x3)).symm.trans (unit _ hy y1 _ y2 (w k k0 y3))
  · have := four_flags z (p i) reg d j k j0 k0
    rw [← x2,← y2,this]

theorem pay_unique (a : D.Separated) (no : (D.figures i).y=0)
    (m : u ∈ i.val) (hx : x ∈ D.billSet p r i) (hy : y ∈ D.billSet p r i)
    (g : D.Pays p i x u) (f : D.Pays p i y u) : x=y := by
  obtain ⟨t,v,l,g⟩ := g
  obtain ⟨d,w,_,f⟩ := f
  have e := card_le_one.mp ((D.sector i).none_double no m) _ w _ v
  subst d
  rcases g with ⟨rfl,b⟩|⟨b,r1,j,r2,r3⟩
  · exact f.elim (fun z => z.1.symm) fun z => (z.1 b).elim
  rcases f with ⟨_,q⟩|⟨_,s1,k,s2,s3⟩
  · exact (b q).elim
  exact D.one_middle a no m v l hx hy r1 s1 r2 r3 s2 s3

theorem pay_single (a : D.Separated) (no : (D.figures i).y=0)
    (p : D.Area → Bool) (r : D.Area → ℕ) :
    (D.billSet p r i).card ≤ (D.openCells i (p i)).card := by
  choose f h g using fun b (m : b ∈ D.billSet p r i) => D.pay_cell m no
  let U := fun b : ↥(D.billSet p r i) => f b.val b.property
  have inj : Function.Injective U := by
    intro u v e
    apply Subtype.ext
    apply D.pay_unique a no (D.atOpen.mp (h u.val u.property)).1 u.property v.property
      (g u.val u.property)
    change D.Pays p i v.val (U u)
    rw [e]
    exact g _ _
  have sub : (D.billSet p r i).attach.image U ⊆ D.openCells i (p i) := by
    intro b t
    obtain ⟨v,_,rfl⟩ := mem_image.mp t
    exact h _ _
  simpa only [card_image_of_injective _ inj,card_attach] using card_le_card sub

end Hex.Honey.World
