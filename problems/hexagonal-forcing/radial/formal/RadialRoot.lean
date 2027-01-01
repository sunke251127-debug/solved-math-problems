import JoinRenewal

/-! The empty continuation has zero net cost. The two adjacent cells carry a single quotient coordinate. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

namespace Radial

def socket : Finset Pt := {(0,0),(0,1)}

namespace RootPair
open Hex.Table

def encode (p : Pt) : ℕ := (p.1+(2)).toNat*6+(p.2+(2)).toNat
def pt (a b i : ℕ) : Pt := ((digit a i : ℤ)-(2),(digit b i : ℤ)-(2))
def mesh : Mesh 2 5 where
  cell := fun i => pt 0x202 0x302 i.val
  tag := fun p => digit 0x2010000000000000000000000000000 (encode p)
  atTag := fun p => ⟨(digit 0x2010000000000000000000000000000 (encode p)-1)%2,Nat.mod_lt _ (by decide)⟩
  first := fun i => pick 5 0x400 i.val
  width := fun i => pick 5 0x100 i.val
  pt := fun i b => if b then pt 0x202010201 0x302030102 i.val
    else pt 0x102010201 0x403030202 i.val
  index := fun v => pick 4 0x403030101000000000000040202000000000000000000000000000000000000 (encode v.2*2+(if v.1 then 1 else 0))
  idAt := fun j a b => pick 4 (if b then 0x20203030404000001010303
    else 0x40202030304020000010102) (6*j.val+a.val)
  mc := fun i => pick 1 0x101010000 i.val
  md := fun i => pick 5 0x2040204 i.val

theorem one_value (g : Fin 5 → Bool) (h : mesh.Monotone g) (i j : Fin 5) : g i=g j := by
  let C (a b c d e : Bool) (s : Fin 5) :=
    if s=0 then a else if s=1 then b else if s=2 then c else if s=3 then d else e
  have ok : ∀ a b c d e, mesh.Monotone (C a b c d e) →
      ∀ i j, C a b c d e i=C a b c d e j := by
    unfold Mesh.Monotone
    decide +kernel
  have eq : C (g 0) (g 1) (g 2) (g 3) (g 4)=g := by
    funext s
    rcases (by decide : ∀ u : Fin 5, u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4) s with
      rfl|rfl|rfl|rfl|rfl <;> rfl
  have p := ok (g 0) (g 1) (g 2) (g 3) (g 4)
  rw [eq] at p
  exact p h i j

theorem empty_arm : BranchCredit socket ∅ true 0 := by
  have verified : mesh.Verified := by unfold Mesh.Verified;decide +kernel
  have ls : mesh.toLayout.lists [(0,0),(0,1)] := by unfold Layout.lists;decide +kernel
  have eq : mesh.inside=areaOf socket := by
    rw [mesh.toLayout.exact_cells ls]
    simp [socket]
  have live (v) (e : v ∈ verts socket) : Live mesh.inside v := by
    rw [eq,← live_repr]
    exact e
  refine ⟨by rw [union_empty];exact flat_pair ⟨1,rfl⟩,by simp,mesh.patch,by rw [union_empty];exact eq,
    mesh.physical verified,?_,?_⟩
  · intro f m u a v b
    obtain ⟨g,h,d⟩ := mesh.read verified _ m
    rw [d _ (live _ a),d _ (live _ b)]
    exact one_value g h _ _
  intro f _ S y
  have e : ¬∀ v ∈ verts socket, f v=true := by
    intro e
    rw [toll,if_pos e] at y
    omega
  obtain ⟨v,p,u⟩ : ∃ v ∈ verts socket, f v≠true := by by_contra! a;exact e a
  have zero : S=∅ := card_eq_zero.mp (by unfold toll at y;split at y <;> omega)
  exact ⟨_,legal_const _ true,by simp [zero],⟨_,live _ p,Ne.symm u⟩,.inr (fun _ _ => rfl)⟩

end RootPair

end Radial
end Hex.Honey
