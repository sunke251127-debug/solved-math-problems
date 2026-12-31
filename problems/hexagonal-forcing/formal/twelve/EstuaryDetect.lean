import EstuaryTransfer
import EstuaryList
import CutObserve

/-! A finite list need only cover the possible incidence trees. It may include unrealizable entries, provided its readings separate them. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

variable {C : List Capsule} {l : List ℕ}

def Covers (k : ℕ) (S : List Frame) :=
  ∀ ⦃D : World⦄, Optimal D.A k → ∃ x ∈ S, Realizes D x

def Sufficient (k : ℕ) (l : List ℕ) :=
  ∀ ⦃D E : World⦄, Optimal D.A k → Optimal E.A k →
    (CommonTree D E ↔ ∀ m ∈ l, tally D m=tally E m)

def Reconstructs (k : ℕ) :=
  ∀ ⦃D E : World⦄, Optimal D.A k → Optimal E.A k →
    (CommonTree D E ↔ tally D=tally E)

theorem detectable (hk : 3≤k) (u : H k=h) (z : Covers k (C.map Prod.fst))
    (a : ∀ b ∈ C, Sound k h b) (d : (C.map (probe l)).Nodup) :
    Sufficient k l ∧ Reconstructs k := by
  have choose {D : World} (p : Optimal D.A k) : ∃ b ∈ C, Realizes D b.1 := by
    obtain ⟨x,t,m⟩ := z p
    obtain ⟨b,r,e⟩ := List.mem_map.mp t
    exact ⟨b,r,by rw [e];exact m⟩
  have fwd {D E : World} (p : Optimal D.A k) (q : Optimal E.A k) (g : CommonTree D E) :
      tally D=tally E := by
    obtain ⟨b,t,r⟩ := choose p
    funext m
    rw [read_table hk p (p.2.2.2.trans u) r (a b t),
      read_table hk q (q.2.2.2.trans u) (retitle g r) (a b t)]
  have back {D E : World} (p : Optimal D.A k) (q : Optimal E.A k)
      (s : ∀ m ∈ l, tally D m=tally E m) : CommonTree D E := by
    obtain ⟨b,t,r⟩ := choose p
    obtain ⟨c,v,y⟩ := choose q
    have e : probe l b=probe l c := by
      apply List.map_inj_left.mpr
      intro m i
      rw [← read_table hk p (p.2.2.2.trans u) r (a b t),
        ← read_table hk q (q.2.2.2.trans u) y (a c v)]
      exact s m i
    have j := List.inj_on_of_nodup_map d t v e
    subst c
    exact share r y
  exact ⟨fun _ _ p q => ⟨fun g m _ => congrFun (fwd p q g) m,back p q⟩,
    fun _ _ p q => ⟨fwd p q,fun g => back p q (fun m _ => congrFun g m)⟩⟩

end Estuary

end Hex.Honey.Books
