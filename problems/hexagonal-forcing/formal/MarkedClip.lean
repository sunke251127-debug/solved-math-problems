import SievePorts
import MarkFrame

/-! Locate the two visible cells of a shared terminal directly
in the verified coordinates of a clipped region. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} {A : List Pt} {R : Matrix m} {L : List Seat}
variable {P : List (Fin m × Bool)} {c : Bool}

namespace Charge

def SeatsAt (A : List Pt) (f : V → Fin m) (P : List (Fin m × Bool)) (L : List Seat) :=
  ∀ x ∈ P, ∃ s ∈ L,
    (∀ p ∈ A, (∀ j : I, f (Honey.corner p j)=x.1) → p=Seat.lo s ∨ p=Seat.hi s) ∧
    (∀ p ∈ A, Adj p (Seat.lo s) → Adj p (Seat.hi s) → p=s.1)

def Identified (A : List Pt) (R : Matrix m) (f : V → Fin m) :=
  ∃ C : Coding A.toFinset (Fin m) R.rel, C.label=f

theorem identify (T : QuotientData h n m d) (hop : Fin m → Fin m → Fin d)
    (pos : 0<h) (points : T.toLayout.lists A)
    (shell : T.Correct) (ok : T.Good) (law : R.legal) (paths : T.links.accounts R hop) :
    Identified A R T.block := by
  have disk := T.toLayout.shell pos shell
  obtain ⟨B,z,eq,_⟩ := disk.flat
  have e : B=A.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x a
      have b : T.inside x := by rw [eq];exact a
      obtain ⟨i,rfl⟩ := b
      exact List.mem_toFinset.mpr (List.mem_of_getElem? (points.2 i))
    exact (List.toFinset_card_le (l:=A)).trans (points.1.trans z.symm).le
  subst B
  exact ⟨T.code ok disk eq law paths,rfl⟩

end Charge

namespace World
open Charge Grow
variable (D : World) {i : D.Area} {t : D.Gate} {F : Chart c} {f : V → Fin m}

theorem display_from_blocks (a : (D.sector i).Compact)
    (e : A.toFinset.image F.f=D.clip i) (b : SeatsAt A f P L)
    {K : D.Key i R.rel c} (l : ∀ w ∈ verts A.toFinset, K.slot (D.lab (F.point w))=f w)
    (x : K.flag t ∈ P) (p : t ∈ D.joint i) : ∃ s ∈ L, D.Display i t F s := by
  obtain ⟨s,u,r,g⟩ := b _ x
  have y := (D.at_joint.mp p).1
  obtain ⟨G,w⟩ := D.dock_exists a y
  have m : (D.sector i).sight t ⊆ (Seat.cap s).toFinset.image F.f := by
    intro q j
    obtain ⟨v,d,rfl⟩ := mem_image.mp (e.symm ▸ D.sight_in_clip y j :
      q ∈ A.toFinset.image F.f)
    refine mem_image_of_mem _ (show v ∈ (Seat.cap s).toFinset from ?_)
    rw [Seat.cap_set,mem_insert,mem_singleton]
    apply r _ (List.mem_toFinset.mp d)
    intro b
    have z : Honey.corner v b ∈ Honey.corners v := mem_corners.mpr ⟨_,rfl⟩
    have h : F.point (Honey.corner v b) ∈ Honey.corners (F.f v) := by
      rw [← F.corners_image]
      exact mem_image_of_mem _ z
    rw [← l _ (mem_verts.mpr ⟨_,d,z⟩),D.room_label (t:=t) (mem_filter.mp j).1 h]
    rfl
  have eq : (D.sector i).sight t=(Seat.cap s).toFinset.image F.f := by
    refine eq_of_subset_of_card_le m (card_image_le.trans ((List.toFinset_card_le (l:=Seat.cap s)).trans ?_))
    rw [((D.sector i).sight_pair a y).2]
    exact le_rfl
  obtain ⟨q,v,tq⟩ := mem_image.mp (show G.f (0,0) ∈ A.toFinset.image F.f by
    rw [e];exact mem_union_left _ w.pos)
  have adj (a₀) (b₀ : a₀ ∈ (Seat.cap s).toFinset) : Adj q a₀ := by
    have k : F.f a₀ ∈ (D.sector i).sight t := eq.symm ▸ mem_image_of_mem _ b₀
    rw [(D.sector i).sight_nbr a w.pos w.tag,← tq] at k
    simpa only [F.undo] using F.inverse.adj (mem_nbr.mp (mem_inter.mp k).1)
  have d := g _ (List.mem_toFinset.mp v) (adj _ (by simp [Seat.cap])) (adj _ (by simp [Seat.cap]))
  refine ⟨s,u,?_,eq⟩
  rw [← d,tq]
  exact (D.sector i).tag_eq.mpr ⟨w.pos,w.tag⟩

theorem read_displays {T : List Tag} (f₀ : Identified A R f)
    (v : Verified A R n T P) (b : SeatsAt A f P L) (hk : 3≤k) (a : Optimal D.A k)
    (g : (n:ℤ)≤D.target i) (e : A.toFinset.image F.f=D.clip i) :
    ∀ t ∈ D.joint i, ∃ s ∈ L, D.Display i t F s := by
  obtain ⟨C,rfl⟩ := f₀
  have h := D.optimal_compact hk a i
  obtain ⟨K,l⟩ := D.placed_key h C F e
  exact fun _ w => D.display_from_blocks h e b l (v.flag K hk a g w) w

theorem marked_branch {S : Stock} (a : (D.sector i).Compact)
    (e : A.toFinset.image F.f=D.clip i)
    (x : ∀ s ∈ L, Posed S A.toFinset s.1 (Seat.cap s).toFinset)
    (y : ∃ s ∈ L, D.Display i t F s) : D.BranchList i t S := by
  obtain ⟨s,p,h,d⟩ := y
  have v := (x _ p).map F
  rw [e,← d] at v
  intro G u
  have b := (D.sector i).unique_touch a
    ((D.sector i).tag_eq.mpr ⟨u.pos,u.tag⟩) h
  exact v _ G b (u.two_cells a)

end World
end Hex.Honey
