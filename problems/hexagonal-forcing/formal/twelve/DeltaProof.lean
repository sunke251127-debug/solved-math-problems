import DeltaDuo
import DeltaRepair

/-! A test on the visible entries alone identifies the central region even if two readings are lost. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {q : ℕ} {X Y Z : Multiset ℕ} {h : ℕ} {s : D.Gate} {r : D.Area}

theorem Duo.fixed (d : Duo h q X Y) (w : h%35=14) :
    Fixed (X+Y) q := by
  obtain ⟨a,b,p⟩ := d
  rcases p with ⟨n,_,f,_⟩|⟨n,e,f,g⟩
  · have k := f.min_two
    obtain ⟨u,v,_,_,_,_,_,z⟩ := f
    exact .inl ⟨n,a,by rw [z];simp,k.2⟩
  refine .inr ⟨n,fun x l m => ?_⟩
  rcases Multiset.mem_add.mp l with l|l
  · have := f.min_four
    have := f.marked (by omega) w (.inr rfl) l (.inl m)
    omega
  have := g.min_four
  have := g.marked (by omega) w (.inr rfl) l (.inl m)
  omega

theorem Duo.repair (d : Duo h q X Y) (w : h%35=14) (z : Torn h X Y Z) :
    Repair h q (X+Y) Z := by
  obtain ⟨a,b,p⟩ := d
  rcases p with ⟨rfl,e,f,g⟩|⟨rfl,e,f,g⟩
  · rcases remnant w (.inl rfl) (by omega) f g z with i|i
    · exact ⟨a,b,.inl ⟨rfl,f.min_two.1,f.min_two.2,e⟩,i⟩
    exact ⟨b,a,.inl ⟨rfl,g.min_two.1,g.min_two.2,by omega⟩,i⟩
  rcases remnant w (.inr rfl) (by omega) f g z with i|i
  · exact ⟨a,b,.inr ⟨rfl,f.min_four.1,f.min_four.2,e⟩,i⟩
  exact ⟨b,a,.inr ⟨rfl,g.min_four.1,g.min_four.2,by omega⟩,i⟩

theorem widths_repair (hk : 3≤k) (a : Optimal D.A k)
    (v : Shores.Delta.variation D.A=4)
    (n : t≠s) (e : D.forks 3={t,s}) (l : 0<(D.figures r).D) :
    ∃ Z, Seen D.A Z ∧ Repair D.A.card (D.figures r).q (D.widths t+D.widths s) Z := by
  obtain ⟨w,d⟩ := D.duo_rule hk a l (by rw [e];simp) (by rw [e];simp) n
  obtain ⟨_,Z,g,f⟩ := (D.twin_peaks hk a n e).resolve_left (fun y => by have := y.1;omega)
  exact ⟨_,g,d.repair w f⟩

theorem center_type (hk : 3≤k) (a : Optimal D.A k) (b : (D.forks 3).card=2)
    (l : 0<(D.figures r).D) :
    (D.figures r).q=if ∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22 then 2 else 4 := by
  obtain ⟨t,s,n,e⟩ := card_eq_two.mp b
  obtain ⟨w,d⟩ := D.duo_rule hk a l (by rw [e];simp) (by rw [e];simp) n
  have p : ∃ Z, Seen D.A Z ∧ Fixed Z (D.figures r).q := by
    rcases D.twin_peaks hk a n e with ⟨_,g⟩|⟨_,Z,g,f⟩
    · exact ⟨_,g,d.fixed w⟩
    exact ⟨_,g,(d.repair w f).fixed⟩
  obtain ⟨Z,z,u⟩ := p
  have h (m : ℕ) : 0<Shores.Delta.excess D.A m ↔ m ∈ Z := by rw [z,Multiset.count_pos]
  simp only [h]
  rcases u with ⟨y,g⟩|⟨y,g⟩
  · rwa [if_pos g]
  rwa [if_neg (by rintro ⟨x,i,v⟩;exact g x i v)]

end World
end Hex.Honey
