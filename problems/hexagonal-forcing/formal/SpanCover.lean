import LegBook
import LongTurns
import WordRead

/-! Reduce an arbitrary reading to the certified boards, choosing
the central catalogue by the middle entry. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 1000000

variable {A : List Pt} {L : List Seat} {P Q S T W Z : Stock}
variable {c : Bool} {F : Chart c} {s f : Seat}

open Charge

def CoversSpan (d p e : ℕ) (Z : Stock) :=
  ∀ (D : World), Optimal D.A (11+d+p+e) → (∀ i, D.PathSite i) →
    D.Reading 2 [d,p,e] → Within Z D.A

theorem cover_middle0 (r : LegRule d P) (l : LegRule e Q) (b : d+e≤3)
    (c : FitsCenter best3_0 Fixed3A.sites P Q Z) : CoversSpan d 0 e Z := by
  intro W a q h
  have hk : 3≤11+d+0+e := by omega
  have y := (W.path_kinds hk a q).binary
  obtain ⟨j,t,u,o,⟨x⟩,⟨z⟩,n⟩ := W.span_path (by omega) a q h
  have g := (W.standard_away hk a o.fee_eq).resolve_left (fun w => o.away w.1)
  obtain ⟨_,F,E⟩ := (W.six_cells_iff hk a g).mp (by simpa using (W.leaf_rates hk a o).2.2.2)
  have m := W.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed hk a
    (W.target_three g).ge E.symm
  exact W.seats_fit hk a rfl (by omega) y x z o n r l E m c

theorem cover_middle1 (r : LegRule d P) (l : LegRule e Q) (b : d+1+e≤3)
    (c : FitsCenter best4_0 Fixed4A.sites P Q Z) (v : FitsCenter best4_2 Fixed4C.sites P Q Z) :
    CoversSpan d 1 e Z := by
  intro W a q h
  have hk : 3≤11+d+1+e := by omega
  have y := (W.path_kinds hk a q).binary
  obtain ⟨j,t,u,o,⟨x⟩,⟨z⟩,n⟩ := W.span_path (by omega) a q h
  have g : W.gap j=1 := by rw [← W.fee_cast hk a,o.fee_eq];rfl
  have f := (W.leaf_rates hk a o).2.2
  have tag := W.eight_iff hk a g f.1 o.site.flat ⟨t,x.link⟩
  have m := (W.optimal_eight hk a g f.1 o.site.flat).1.ge
  rcases tag.mp f.2 with ⟨_,F,E⟩|⟨_,F,E⟩
  · exact W.seats_fit hk a rfl b y x z o n r l E
      (W.read_displays Fixed4A.identified Menu4A.checked Fixed4A.placed hk a m E.symm) c
  exact W.seats_fit hk a rfl b y x z o n r l E
    (W.read_displays Fixed4C.identified Menu4C.checked Fixed4C.placed hk a m E.symm) v

theorem triplet_reading (g : 11≤k) (l : k≤12) (a : Optimal D.A k) (q : ∀ i, D.PathSite i) :
    ∃ d p e, k=11+d+p+e ∧ e≤d ∧ D.Reading 2 [d,p,e] := by
  obtain ⟨X,h⟩ := D.has_reading (by omega) a q
  rw [show (k-3)/4=2 by omega] at h
  obtain ⟨sz,s⟩ := h.exact (by omega) a
  match X with
  | [d,p,e] =>
    simp only [List.sum_cons,List.sum_nil] at s
    rcases le_total e d with v|v
    · exact ⟨d,p,e,by omega,v,h⟩
    exact ⟨e,p,d,by omega,v,h.backwards⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at sz

end Hex.Honey.World
