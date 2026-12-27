import Masks
/-! Local coordinates adapted to an oriented pair of sides.  We record
the permutation of directions and the permutation of corners separately.
Swapping axes preserves the colour of the corner at the origin. -/
namespace Hex.Honey
open Finset
def Paired (i j k : I) : Prop := (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i)
instance (i j k) : Decidable (Paired i j k) := by unfold Paired;infer_instance

structure Chart (c : Bool) where
  f : Pt → Pt
  inj : Function.Injective f
  d : I → I
  a : I → I
  reach : ∀ l, ∃ i, d i=l
  corners : ∀ l, ∃ i, a i=l
  move : ∀ p i, f p + dir (d i)=f (p+dir i)
  angle : ∀ i, Paired (a i) (d i) (d (i+1))
  shade : ∀ i, tint (a i)=if tint i then !c else c

namespace Chart
variable {c : Bool}

def rot (i : I) (p : Pt) : Pt :=
  match i.val with
  | 0 => p
  | 1 => (-p.2, p.1+p.2)
  | 2 => (-p.1-p.2,p.1)
  | 3 => (-p.1,-p.2)
  | 4 => (p.2,-p.1-p.2)
  | _ => (p.1+p.2,-p.1)

theorem rot_plus (i : I) (p q : Pt) : rot i (p+q)=rot i p+rot i q := by
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;> simp [rot] <;> omega

theorem rot_inj (i : I) : Function.Injective (rot i) := by
  intro p q h
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rot] at h <;> exact Prod.ext (by first | omega | rw [h]) (by first | omega | rw [h])

def base (p : Pt) (i : I) (h : tint i = !c) : Chart c where
  f x := p+rot i x
  inj _ _ g := rot_inj i (add_left_cancel g)
  d j := i+j
  a j := i+j
  reach := (show ∀ i l : I, ∃ j : I, i+j=l by decide +kernel) _
  corners := (show ∀ i l : I, ∃ j : I, i+j=l by decide +kernel) _
  move x j := by
    rw [add_assoc,rot_plus,(show ∀ i j : I, rot i (dir j)=dir (i+j) by decide +kernel)]
  angle := (show ∀ i j : I, Paired (i+j) (i+j) (i+(j+1)) by decide +kernel) _
  shade := (show ∀ c : Bool, ∀ i : I, tint i= !c → ∀ j, tint (i+j)=if tint j then !c else c
    by decide +kernel) _ _ h

variable (F : Chart c)

def swap : Chart c where
  f p := F.f (p.2,p.1)
  inj p q h := by have g := F.inj h; exact Prod.ext (congrArg Prod.snd g) (congrArg Prod.fst g)
  d j := F.d (1-j)
  a j := F.a (0-j)
  reach l := by obtain ⟨i,rfl⟩ := F.reach l;exact ⟨1-i,by rw [(show ∀ i : I, 1-(1-i)=i by decide +kernel)]⟩
  corners l := by obtain ⟨i,rfl⟩ := F.corners l;exact ⟨0-i,by rw [(show ∀ i : I, 0-(0-i)=i by decide +kernel)]⟩
  move p i := by
    rw [F.move,(show ∀ i : I, dir (1-i)=((dir i).2,(dir i).1) by decide +kernel)]
    rfl
  angle i := by
    have t := F.angle (0-i)
    rw [(show ∀ i : I, 0-i+1=1-i by decide +kernel)] at t
    rw [(show ∀ i : I, 1-(i+1)=0-i by decide +kernel)]
    exact t.elim (fun u => .inr u.symm) fun u => .inl u.symm
  shade i := by rw [F.shade,(show ∀ i : I, tint (0-i)=tint i by decide +kernel)]

/-- Rotate by two directions and place the new origin two cells to the right. -/
def wing : Chart c where
  f p := F.f (2-p.1-p.2,p.1)
  inj p q h := by have g := F.inj h; simp at g;exact Prod.ext g.2 (by omega)
  d j := F.d (2+j)
  a j := F.a (2+j)
  reach l := by
    obtain ⟨i,rfl⟩ := F.reach l
    exact ⟨i-2,by rw [(show ∀ i : I, 2+(i-2)=i by decide +kernel)]⟩
  corners l := by
    obtain ⟨i,rfl⟩ := F.corners l
    exact ⟨i-2,by rw [(show ∀ i : I, 2+(i-2)=i by decide +kernel)]⟩
  move p i := by
    rw [F.move,(show ∀ i : I, dir (2+i)=(-(dir i).1-(dir i).2,(dir i).1) by decide +kernel)]
    apply congrArg F.f
    exact Prod.ext (by simp;omega) rfl
  angle i := by rw [(show ∀ i : I, 2+(i+1)=2+i+1 by decide +kernel)];exact F.angle _
  shade i := by rw [F.shade,(show ∀ i : I, tint (2+i)=tint i by decide +kernel)]

theorem on_dir (p : Pt) (i : I) : Adj (F.f p) (F.f (p+dir i)) :=
  ⟨F.d i,F.move ..⟩
theorem adj {p q} (h : Adj p q) : Adj (F.f p) (F.f q) := by
  obtain ⟨i,rfl⟩ := h
  exact F.on_dir _ _
theorem back {p q} (h : Adj (F.f p) q) : ∃ i : I, q=F.f (p+dir i) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := F.reach i
  exact ⟨_,F.move ..⟩
theorem ne {p q} (h : p ≠ q) : F.f p ≠ F.f q := fun y => h (F.inj y)

end Chart
end Hex.Honey
