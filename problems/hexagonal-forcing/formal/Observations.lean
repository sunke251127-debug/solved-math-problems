import Pins
import Meaning

/-! Conditional forcing on a matched patch. Values on the set K
are supplied for free. Pinned vertices may have either colour. -/
namespace Hex.Honey.Charge
open Finset

def Active (P : Patch) (S : Finset V) := ∀ v ∈ S, Live P.C v
def Same (P : Patch) (f g : State) := ∀ v, Live P.C v → f v=g v
def On (S : Finset V) (f g : State) := ∀ v ∈ S, f v=g v

def Test (P : Patch) (f : State) (K S : Finset V) : Prop :=
  Active P S ∧ ∀ g, Legal P g → On K g f → On S g f → Same P g f

def Fee (P : Patch) (f : State) (K : Finset V) (n : ℕ) : Prop :=
  (∃ S, Test P f K S ∧ S.card ≤ n) ∧ ∀ S, Test P f K S → n ≤ S.card

variable {P Q : Patch} {f g h : State} {K S T : Finset V} {i : Pt} {n m : ℕ}

theorem Same.symm (p : Same P f g) : Same P g f := fun v e => (p v e).symm
theorem Same.trans (p : Same P f g) (q : Same P g h) : Same P f h :=
  fun v e => (p v e).trans (q v e)
theorem Same.on (p : Same P f g) (s : Active P S) : On S f g := fun v e => p v (s _ e)
theorem On.trans (p : On S f g) (q : On S g h) : On S f h :=
  fun v e => (p v e).trans (q v e)

theorem Test.congr (t : Test P f K S) (a : Active P K) (p : Same P g f) : Test P g K S :=
  ⟨t.1,fun _ v k s => (t.2 _ v (k.trans (p.on a)) (s.trans (p.on t.1))).trans p.symm⟩

theorem Fee.congr (t : Fee P f K n) (a : Active P K) (p : Same P g f) : Fee P g K n := by
  obtain ⟨⟨S,v,b⟩,z⟩ := t
  exact ⟨⟨S,v.congr a p,b⟩,fun S h => z S (h.congr a p.symm)⟩

theorem Fee.unique (t : Fee P f K n) (u : Fee P f K m) : n=m := by
  obtain ⟨⟨S,v,b⟩,z⟩ := t
  obtain ⟨⟨T,w,c⟩,y⟩ := u
  exact le_antisymm ((z T w).trans c) ((y S v).trans b)

theorem on_empty : On ∅ f g := by simp [On]
theorem on_one : On {B i} f g ↔ f (B i)=g (B i) := by simp [On]
theorem on_more : On (insert (B i) K) f g ↔ f (B i)=g (B i) ∧ On K f g := by simp [On]

theorem Same.paste (p : Same P f g) (q : Same Q f g) : Same (Honey.paste P Q) f g :=
  fun v e => (live_union.mp e).elim (p v) (q v)

theorem Active.paste (p : Active P S) (q : Active Q T) : Active (Honey.paste P Q) (S ∪ T) :=
  fun v e => live_union.mpr ((mem_union.mp e).imp (p v) (q v))

theorem Test.left (a : Test P f ∅ S) (b : Test Q f (insert (B i) K) T)
    (u : Live P.C (B i)) : Test (paste P Q) f K (S ∪ T) := by
  refine ⟨a.1.paste b.1,?_⟩
  intro g z h y
  obtain ⟨p,q⟩ := legal_paste.mp z
  have s := a.2 g p on_empty (fun _ m => y _ (mem_union_left _ m))
  have t := b.2 g q (on_more.mpr ⟨s _ u,h⟩) (fun _ m => y _ (mem_union_right _ m))
  exact s.paste t

theorem Test.right (a : Test P f {B i} S) (b : Test Q f K T)
    (u : Live Q.C (B i)) : Test (paste P Q) f K (S ∪ T) := by
  refine ⟨a.1.paste b.1,?_⟩
  intro g z h y
  obtain ⟨p,q⟩ := legal_paste.mp z
  have t := b.2 g q h (fun _ m => y _ (mem_union_right _ m))
  have s := a.2 g p (on_one.mpr (t _ u)) (fun _ m => y _ (mem_union_left _ m))
  exact s.paste t

end Hex.Honey.Charge
