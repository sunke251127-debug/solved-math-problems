import BalanceCount

namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {p : Pt} {v : V} {c : Bool}
/-- All convex vertices shared with the other cells have one colour. -/
def Guard (A D : Finset Pt) (c : Bool) : Prop :=
  ∀ v ∈ apex A, v ∈ verts D → v.1=c

def missed (A D : Finset Pt) (c : Bool) := colour (apex A) c \ verts D

theorem Guard.split (h : Guard A D c) :
    along A D+(missed A D c).card=cap A c := by
  have eq : apex A ∩ verts D=colour (apex A) c ∩ verts D := by
    ext v
    rw [mem_inter,mem_inter,in_colour]
    exact ⟨fun t => ⟨⟨t.1,h _ t.1 t.2⟩,t.2⟩,fun t => ⟨t.1.1,t.2⟩⟩
  rw [along,eq,missed,add_comm,card_sdiff_add_card_inter]
  rfl

theorem apex_at (m : p ∈ A) (i : I) :
    corner p i ∈ apex A ↔ freeAt (ringBits A p) i=true := by
  rw [in_apex,star_size m]
  by_cases a : p+dir i ∈ A <;> by_cases b : p+dir (i+1) ∈ A <;>
    simp [freeAt,ringBits,a,b]

theorem Guard.block (h : Guard A D c) (d : Disjoint A D) (m : p ∈ A)
    {i : I} (s : spikeAt (ringBits A p) c i=true) :
    corner p i ∈ missed A D c := by
  simp only [spikeAt,Bool.and_eq_true,beq_iff_eq,← apex_at m] at s
  obtain ⟨⟨⟨a,b⟩,z⟩,u⟩ := s
  refine mem_sdiff.mpr ⟨in_colour.mpr ⟨z,a⟩,?_⟩
  rw [corner_verts]
  have n := disjoint_left.mp d m
  rintro (w|w|w)
  · exact n w
  · have t := h _ b ((corner_verts ..).mpr (.inr (.inr (by
      rwa [(show ∀ i : I, i-1+1=i by decide +kernel)]))))
    rw [corner_tint,prev_tint,a] at t
    exact (Bool.not_eq_self _).mp t
  · have t := h _ u ((corner_verts ..).mpr (.inr (.inl w)))
    rw [corner_tint,diff_tint,a] at t
    exact (Bool.not_eq_self _).mp t

theorem crosses (m : p ∈ A) (c : Bool) :
    visits (colour (buried A) c) p=fullAt (ringBits A p) c := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [true_visits,in_colour,in_buried,star_full m,corner_tint,fullAt,
      Bool.and_eq_true,beq_iff_eq,true_bits]
  tauto

theorem Guard.each (h : Guard A D c) (d : Disjoint A D) (m : p ∈ A) :
    2+(corners p ∩ colour (buried A) (!c)).card ≤
      degreeA A p + (corners p ∩ missed A D c).card := by
  rw [degree_six,visits_six,crosses m,visits_six]
  exact (local_inequality _ _).trans (Nat.add_le_add_left
    (six_le fun _ s => (true_visits ..).mpr (h.block d m s)) _)

theorem Guard.bound (h : Guard A D c) (d : Disjoint A D) (f : Flat A) (b : Balanced A) :
    along A D ≤ A.card ∧ 2 ≤ (missed A D c).card+deep A c := by
  have a := sum_le_sum (s:=A) (fun _ m => h.each d m)
  have l : (∑ v ∈ colour (buried A) (!c), starV A v)=3*deep A (!c) := by
    rw [sum_congr rfl (g:=fun _ => 3)
      (by intro v m;exact in_buried.mp (in_colour.mp m).1),sum_const,nsmul_eq_mul,Nat.cast_id,
      mul_comm]
    rfl
  have r : (∑ v ∈ missed A D c, starV A v)=(missed A D c).card := by
    rw [sum_congr rfl (g:=fun _ => 1)
      (by intro v m;exact in_apex.mp (in_colour.mp (mem_sdiff.mp m).1).1),
      sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    degree_internal,← star_sum,← star_sum,l,r,b.opposite f] at a
  have t := h.split
  have g := b.span f c
  have k := (b.counts f c).2.2.2.2
  omega
end Hex.Honey
