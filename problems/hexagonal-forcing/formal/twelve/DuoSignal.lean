import DuoMark
import DuoGeo

/-! Reading the local three-spoke configuration in the global
matching order. The side ends remain distinct from the central one. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {D : World} {t : D.Gate} {i : D.Area} {p : Pt} {S X : Finset Pt}

theorem side_gate (a : Optimal D.A 10) (w : SideEnd D.patch X false) :
    ∃ u : D.Gate, X ⊆ D.room u.val ∧ 2≤D.numRegion u ∧ u.val.val=verts X := by
  let f : State := fun v => if v ∈ verts X then false else true
  have m := w.reset _ (legal_const D.patch true) f (fun _ _ q => if_neg q)
    (fun _ q => if_pos q)
  obtain ⟨y,r⟩ := D.read m
  have s : X ⊆ D.A := fun p b => w.sub p b
  obtain ⟨x,j⟩ := card_pos.mp (by rw [w.size];decide)
  let v := Honey.corner x 0
  have b : v ∈ verts X := mem_verts.mpr ⟨_,j,mem_corners.mpr ⟨_,rfl⟩⟩
  have g : (f ∘ D.rep) (D.lab v)=false := (r v (verts_mono s b)).trans (if_pos b)
  have h : D.Ends (D.lab v) := by
    left
    intro i e
    have n : D.rep i ∈ verts X := by
      by_contra q
      exact Bool.false_ne_true (g.symm.trans (y _ _ e (if_neg q)))
    exact (D.rep_lab i).symm.trans (uniform_block w.same n b)
  let u : D.Gate := ⟨_,D.inTops.mpr h⟩
  have z : u.val.val=verts X := by
    ext t
    constructor
    · intro d
      obtain ⟨l,e⟩ := D.labelled.mp d
      have k : f t=false := (r _ l).symm.trans ((congrArg (f ∘ D.rep) e).trans g)
      simpa [f] using k
    intro d
    exact D.labelled.mpr ⟨verts_mono s d,uniform_block w.same d b⟩
  have d : X ⊆ D.room u.val := by
    intro p o
    refine D.inRoom.mpr ⟨s o,?_⟩
    rw [z]
    exact fun _ q => mem_verts.mpr ⟨_,o,q⟩
  have := (D.six_cells (by decide) a.2.2.1 a.2.2.2 u).2.1
  have := card_le_card d
  have := w.size
  exact ⟨u,d,by omega,z⟩

theorem varies_rest (h : Varies D.patch p) : p ∈ D.rest := by
  obtain ⟨t,f,m,v,r,w,s,n⟩ := h
  refine mem_sdiff.mpr ⟨t,?_⟩
  intro a
  obtain ⟨u,i⟩ := D.terminals.at_all.mp a
  have x := (D.inRoom.mp (show p ∈ D.room u.val from i)).2
  obtain ⟨b,z⟩ := D.labelled.mp (x r)
  obtain ⟨d,y⟩ := D.labelled.mp (x s)
  have q := (D.read m).2
  exact n ((q v b).symm.trans ((congrArg (f ∘ D.rep) (z.trans y.symm)).trans (q w d)))

theorem spoke_joint (h : Spoke D.patch p S) (w : p ∈ i.val)
    (s : S ⊆ D.room t.val) (u : 2≤D.numRegion t) : t ∈ D.joint i := by
  obtain ⟨y,d,r,x,e,g⟩ := h
  have z := extend_zone (D:=D) w (varies_rest r) d
  exact D.at_joint.mpr ⟨(D.split.at_i _ _).mpr ((D.split.adj _ _).mpr ⟨_,z,_,s e,g⟩),u⟩

theorem different_side {u : D.Gate}
    (x : S.Nonempty) (s : S ⊆ D.room t.val) (z : u.val.val=verts X)
    (h : Disjoint (verts S) (verts X)) : t≠u := by
  rintro rfl
  obtain ⟨p,m⟩ := x
  have q : Honey.corner p 0 ∈ verts S := mem_verts.mpr ⟨p,m,mem_corners.mpr ⟨0,rfl⟩⟩
  have w := verts_mono s q
  rw [D.end_verts (D.gate _),z] at w
  exact disjoint_left.mp h q w

theorem marked_negative (a : Optimal D.A 10) (m : t ∈ D.forks 3)
    (s : S ⊆ D.room t.val) (w : BranchMark D.patch S false) : D.losses.Nonempty := by
  obtain ⟨X,Y,p,l,r,d,g,b,h,f,q,n⟩ := w
  obtain ⟨u,y,i,e⟩ := side_gate a l
  obtain ⟨v,z,j,k⟩ := side_gate a r
  obtain ⟨I,mem⟩ := zone_here (varies_rest h)
  have x : S.Nonempty := by
    obtain ⟨_,_,_,p,m,_⟩ := f
    exact ⟨p,m⟩
  have tu := different_side x s e d
  have tv := different_side x s k g
  have uv := different_side (card_pos.mp (by rw [l.size];decide)) y k b
  have it := spoke_joint f mem s (by rw [(D.at_fork 3).mp m];decide)
  have iu := spoke_joint q mem y i
  have iv := spoke_joint n mem z j
  have c : ({t,u,v} : Finset D.Gate) ⊆ D.joint I := insert_subset it (insert_subset iu (singleton_subset_iff.mpr iv))
  apply ten_branch_loss (i:=I) a ⟨t,m⟩
  apply le_trans _ (card_le_card c)
  rw [card_insert_of_notMem (by simp [tu,tv]),card_insert_of_notMem (by simp [uv]),card_singleton]

end Hex.Honey.World
