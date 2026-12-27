import PortFit

/-! Transfer the geometric terminal list and the conditional forcing
test from a local chart to an arbitrary leaf of the region tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

open Grow
variable {T : Stock} {L : List Seat} {B : List Pt}

noncomputable def branchBody (i : D.Area) (t : D.Gate) :=
  D.clip i \ (D.sector i).sight t

def BranchList (i : D.Area) (t : D.Gate) (T : Stock) : Prop :=
  ∀ F, D.Dock i t F → ∃ L ∈ T, D.branchBody i t=L.toFinset.image F.f

theorem one_interface (w : D.joint i={t}) : D.interfaceV i=verts ((D.sector i).sight t) := by
  ext v
  simp [D.in_interface,w]

theorem Dock.two_cells {D : World} {i : D.Area} {t : D.Gate} {G : Chart (D.hue t.val)}
    (g : D.Dock i t G) (h : (D.sector i).Compact) :
    {G.f (1,0),G.f (0,1)}=(D.sector i).sight t := by
  have n := G.ne (show ((1,0):Pt) ≠ (0,1) by decide)
  apply eq_of_subset_of_card_le
  · rw [(D.sector i).sight_nbr h g.pos g.tag]
    apply insert_subset
    · exact mem_inter.mpr ⟨mem_nbr.mpr (G.adj (show Adj (0,0) (1,0) by decide +kernel)),g.left⟩
    exact singleton_subset_iff.mpr (mem_inter.mpr
      ⟨mem_nbr.mpr (G.adj (show Adj (0,0) (0,1) by decide +kernel)),g.right⟩)
  rw [((D.sector i).sight_pair h g.link).2]
  simp [n]

theorem owned_hue (s : D.Separated) (w : D.joint i={t}) (b : Bool) :
    (D.owned b i).card=
      (((D.sector i).near.filter fun u => u ≠ t ∧ (D.sector i).hue u=b)).card := by
  have e : D.owned b i=(((D.sector i).near.filter fun u =>
      u ≠ t ∧ (D.sector i).hue u=b)).image Subtype.val := by
    ext u
    rw [owned,mem_filter,D.atPort,mem_image]
    constructor
    · rintro ⟨⟨x,y⟩,r⟩
      let v : D.Gate := ⟨u,D.inTops.mpr (D.in_gate y)⟩
      have o : v ≠ t := by
        intro h
        have p : v ∈ D.joint i := by simp [w,h]
        exact D.joint_shared p r
      exact ⟨v,mem_filter.mpr ⟨(D.near i v).mp x,o,(D.side_eq s (D.gate v)).mp y⟩,rfl⟩
    rintro ⟨v,y,rfl⟩
    obtain ⟨x,r,g⟩ := mem_filter.mp y
    have u := (D.near i v).mpr x
    refine ⟨⟨u,(D.side_eq s (D.gate v)).mpr g⟩,?_⟩
    by_contra n
    exact r (mem_singleton.mp (w ▸ (D.near_shared u).mpr n))
  rw [e,card_image_of_injective _ Subtype.val_injective]

set_option maxHeartbeats 1400000 in
theorem read_leaf (F : Chart c) (s : D.Separated) (w : D.joint i={t})
    (r : (D.sector i).Assembly F L) :
    ∃ p ∈ L, (D.sector i).Placed F t p ∧
      ∀ b : Bool, Seat.privateCount L p b=(D.owned (if b then !c else c) i).card := by
  obtain ⟨pick,inj,u,e⟩ := r
  let a : (D.sector i).near := ⟨t,(D.at_joint.mp (by simp [w])).1⟩
  refine ⟨pick a,List.mem_toFinset.mp (e.symm ▸ mem_image_of_mem _ (mem_univ a)),u a,fun b => ?_⟩
  have y (x : Bool) : ((D.sector i).near.filter fun v => v ≠ t ∧ (D.sector i).hue v=x)=
      (univ.filter fun v : (D.sector i).near => v.val ≠ t ∧ (D.sector i).hue v.val=x).image
        Subtype.val := by
    ext v
    simp [and_comm,and_left_comm]
  rw [D.owned_hue s w,y,card_image_of_injective _ Subtype.val_injective,
    Seat.privateCount,e,filter_image,card_image_of_injective _ inj]
  refine congrArg Finset.card (filter_congr fun v _ => and_congr ?_ ?_)
  · exact not_congr (inj.eq_iff.trans (Subtype.ext_iff))
  have f := (u v).2.2.2
  rw [F.shade] at f
  cases b <;> cases c <;> cases g : tint (pick v).2 <;>
    cases y : (D.sector i).hue v.val <;> simp [g,y] at f ⊢

theorem leaf_of_model (F : Chart c) (hk : 3 ≤ k) (a : Optimal D.A k)
    (h : (D.sector i).Compact) (w : D.joint i={t})
    (e : (D.sector i).core=B.toFinset.image F.f)
    (r : (D.sector i).Assembly F L) (v : LeafTest T B L) : D.BranchList i t T := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨p,m,u,q⟩ := D.read_leaf F (D.separated (by omega) l) w r
  have shape : D.clip i=(Seat.model B L).toFinset.image F.f :=
    (D.sector i).cells_of_model F h e r
  have cap : (Seat.cap p).toFinset.image F.f=(D.sector i).sight t := by
    rw [Seat.cap_set,image_insert,image_singleton,u.2.2.1]
  have yes : HasPerfect (Seat.model B L).toFinset := by
    have mr := D.clip_perfect h
    rw [shape] at mr
    simpa only [F.unimage] using F.inverse.perfect mr
  have test : Feasible B L p := by
    intro b n z
    have t' := z.transform F
    rw [← shape,F.verts_image,cap,← D.one_interface w] at t'
    rw [q]
    exact D.private_lower hk a h t'
  have y := (v yes p m test).map F
  rw [← shape,cap] at y
  intro G d
  have x := (D.sector i).unique_touch h
    ((D.sector i).tag_eq.mpr ⟨d.pos,d.tag⟩)
    ((D.sector i).tag_eq.mpr ⟨u.1,u.2.1⟩)
  exact y _ G x (d.two_cells h)

end Hex.Honey.World
