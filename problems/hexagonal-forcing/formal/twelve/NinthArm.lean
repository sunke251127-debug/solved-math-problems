import NinthPositive

/-! Construct one side of a binary tree from the two joints of a hub.
The endpoint arity is recorded independently of the local fees. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure BentNine (j : D.Area) (t : D.Gate) (q : ℕ) where
  hub : D.Area
  tip : D.Area
  post : D.Gate
  link : t ∈ D.joint j
  inner : t ∈ D.joint hub
  small : hub ∈ D.hubs
  edge : D.JoinAt hub tip post
  away : tip ∉ D.hubs
  leaf : (D.figures tip).q=q
  apart : tip ≠ j
  diff : hub ≠ j
  color : D.hue t.val ≠ D.hue post.val
  ports : D.joint hub={t,post}
  pair : D.numRegion t=2

namespace NineMiddle
variable {D} (a : D.NineMiddle r j)
include a

theorem sep : D.Separated :=
  D.separated (by decide : 2≤9) (a.best.2.2.1 ▸ D.firm (witness_iff D.A))

theorem small (m : h ∈ D.hubs) : D.StandardHub h := by
  have w : h≠r := fun e => a.pos.ne' (D.atHub.mp (e ▸ m)).2
  exact (a.ordinary h w).resolve_right (fun v => by
    have := v.1
    have := (D.atHub.mp m).1
    omega)

theorem six (w : h≠r) (b : h ∉ D.hubs) : D.StandardSix h :=
  (a.ordinary h w).resolve_left (fun y => b y.1)

theorem unit (w : h≠r) (b : h ∉ D.hubs) (p : t ∈ D.joint h) : D.valence h t=1 :=
  ((a.six w b).2.2 _).2 _ (D.hue_port a.sep (D.at_area.mpr (D.at_joint.mp p).1))

theorem edge (p : t ∈ D.joint j) (q : t ∈ D.joint i) (n : i≠j) (b : i ∉ D.hubs) :
    D.JoinAt j i t :=
  ⟨n,(eq_of_subset_of_card_le (singleton_subset_iff.mpr q)
    (by rw [card_singleton,a.leaf _ n b])).symm,p,D.binary_joint a.binary p⟩

theorem visible (w : j≠r) (p : t ∈ D.joint j) (q : t ∈ D.joint h) (n : h≠j) :
    h=r ∨ h ∈ D.hubs := by
  by_cases f : h=r
  · exact .inl f
  right
  by_contra b
  have e := D.joint_sum_two (by decide) a.best a.binary q p n
  rw [a.unit f b q,a.unit w a.central p] at e
  omega

theorem bent (p : t ∈ D.joint j) (q : t ∈ D.joint h) (n : h≠j) (b : h ∈ D.hubs) :
    ∃ i, ∃ y : D.BentNine j t (D.figures i).q, y.tip=i ∧ y.hub=h := by
  obtain ⟨u,c,f⟩ := D.standard_pair a.sep (a.small b) q
  have e : u ∈ D.joint h := by simp [f]
  obtain ⟨i,w,v⟩ := D.pair_regions e
  have l : i≠j := by
    rintro rfl
    have z := D.shared_gate n (D.at_joint.mp e).1 (D.at_joint.mp v).1
      (D.at_joint.mp q).1 (D.at_joint.mp p).1
    exact c (congrArg (fun s : D.Gate => D.hue s.val) z)
  have o : i ∉ D.hubs := by
    intro m
    have u := D.joint_sum_two (by decide) a.best a.binary v e w
    rw [(D.standard_slot a.sep (a.small b) e).1,
      (D.standard_slot a.sep (a.small m) v).1] at u
    omega
  have z : D.joint i={u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr v)
    (by rw [card_singleton,a.leaf _ l o])).symm
  exact ⟨i,⟨h,i,u,p,q,b,⟨w,z,e,D.binary_joint a.binary e⟩,o,rfl,l,n,c,f,
    D.binary_joint a.binary p⟩,rfl,rfl⟩

end NineMiddle

end Hex.Honey.World
