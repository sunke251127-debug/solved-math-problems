import ZeroArea
import Chart
import RimLanes

/-! Local coordinates of a contact and its two visible terminal cells. -/
namespace Hex.Honey
open Finset
abbrev Seat := Pt × I
namespace Seat
def lo (s : Seat) := s.1+dir s.2
def hi (s : Seat) := s.1+dir (s.2+1)
def cells (s : Seat) := [s.1,lo s,hi s]
def clash (s t : Seat) : Bool :=
  decide (s ≠ t) && decide (hi s=lo t ∨ Adj (hi s) (lo t))

def wall (B : List Pt) (v : Pt) : Bool := B.any fun b => decide (v=b ∨ Adj b v)
theorem wall_in {c} {F : Chart c} {B : List Pt} {v} (m : wall B v=true) :
    F.f v ∈ swell (B.toFinset.image F.f) := by
  obtain ⟨b,n,h⟩ := List.any_eq_true.mp m
  have a : F.f b ∈ B.toFinset.image F.f := mem_image_of_mem _ (List.mem_toFinset.mpr n)
  rcases of_decide_eq_true h with rfl|g
  · exact mem_union_left _ a
  · exact neighbour_swell a (F.adj g)

def openTest (B : List Pt) (L : List Seat) (s : Seat) : Bool :=
  decide (s ∈ L) || wall B (lo s) || wall B (hi s)

def covers (B : List Pt) (L : List Seat) : Bool :=
  B.all fun b => (List.finRange 6).all fun j =>
    openTest B L (b+dir j,j) && openTest B L (b+dir j,j-1)

theorem outward (j i : I) :
    i=j ∨ i=j-1 ∨ dir j+dir i=0 ∨ Adj 0 (dir j+dir i) ∨
    dir j+dir (i+1)=0 ∨ Adj 0 (dir j+dir (i+1)) := by
  revert j i
  decide +kernel

theorem wall_step {b p : Pt} {j i : I} {B : List Pt}
    (m : b ∈ B) (e : p=b+dir j)
    (a : dir j+dir i=0 ∨ Adj 0 (dir j+dir i)) : wall B (p+dir i)=true := by
  refine List.any_eq_true.mpr ⟨_,m,decide_eq_true ?_⟩
  rw [e,add_assoc]
  rcases a with h|⟨u,h⟩
  · left;rw [h,add_zero]
  · right;exact ⟨u,by rw [zero_add] at h;rw [h]⟩

theorem cover {B : List Pt} {L : List Seat} (c : covers B L=true)
    {s : Seat} {b} (m : b ∈ B) (a : Adj b s.1) (l : wall B (lo s) ≠ true)
    (r : wall B (hi s) ≠ true) : s ∈ L := by
  obtain ⟨j,h⟩ := a
  have w := List.all_eq_true.mp (List.all_eq_true.mp c b m) j (List.mem_finRange _)
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp w
  have v : openTest B L s=true := by
    rcases outward j s.2 with u|u|u|u|u|u
    · rwa [show s=(b+dir j,j) from Prod.ext h.symm u]
    · rwa [show s=(b+dir j,j-1) from Prod.ext h.symm u]
    · exact (l (wall_step m h.symm (.inl u))).elim
    · exact (l (wall_step m h.symm (.inr u))).elim
    · exact (r (wall_step m h.symm (.inl u))).elim
    · exact (r (wall_step m h.symm (.inr u))).elim
  simpa [openTest,l,r] using v
end Seat

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {c : Bool} (F : Chart c)
open Seat

def Placed (t : Y) (s : Seat) : Prop :=
  F.f s.1 ∈ Q.A ∧ t ∈ Q.tags (F.f s.1) ∧ Q.sight t={F.f (lo s),F.f (hi s)} ∧
  tint (F.a s.2)= !Q.hue t

theorem place_start {B : List Pt} (e : Q.core=B.toFinset.image F.f)
    (u : Q.core.Nonempty) {p} (m : p ∈ Q.A) (v : p ∉ Q.core) :
    ∃ a, p=F.f a ∧ ∃ b ∈ B, Adj b a := by
  obtain ⟨q,n,g⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub u Q.slim m v)
  rw [e] at n
  obtain ⟨b,h,rfl⟩ := mem_image.mp n
  obtain ⟨j,o⟩ := F.back g.symm
  exact ⟨_,o,_,List.mem_toFinset.mp h,⟨j,rfl⟩⟩

theorem place_open (h : Q.Compact) (full : Q.core.Nonempty)
    {B : List Pt} (e : Q.core=B.toFinset.image F.f) {L : List Seat}
    (r : covers B L=true) {t : Y} (m : t ∈ Q.near) :
    ∃ s ∈ L, Q.Placed F t s := by
  obtain ⟨p,f,g⟩ := Q.chosen m
  have n : p ∉ Q.core := fun v => (card_ne_zero_of_mem g) ((Q.short_core h f).mp v)
  obtain ⟨a,rfl,b,y,w⟩ := Q.place_start F e full f n
  obtain ⟨j,v,z⟩ := Q.sight_dir h f g
  obtain ⟨i,rfl⟩ := F.corners j
  let s : Seat := (a,i)
  have u : Q.sight t={F.f (lo s),F.f (hi s)} := by
    change Q.sight t={F.f (a+dir i),F.f (a+dir (i+1))}
    rw [v,← F.move,← F.move]
    rcases F.angle i with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]
    · rw [p,q,pair_comm]
  have far (x) (a : F.f x ∈ Q.sight t) : wall B x ≠ true := by
    intro o
    refine disjoint_left.mp (Q.visible_far h) ?_ (Q.in_visible.mpr ⟨t,m,a⟩)
    rw [e]
    exact wall_in o
  exact ⟨s,cover r y w (far _ (by rw [u]; simp)) (far _ (by rw [u];simp)),f,g,u,z⟩

theorem place_one (h : Q.Compact) (d : Q.data.D=0)
    {B : List Pt} (e : Q.core=B.toFinset.image F.f) {L : List Seat}
    (r : covers B L=true) {t : Y} (m : t ∈ Q.near) :
    ∃ s ∈ L, Q.Placed F t s :=
  Q.place_open F h (Q.neutral h d).2.1 e r m
end Sector
end Hex.Honey
