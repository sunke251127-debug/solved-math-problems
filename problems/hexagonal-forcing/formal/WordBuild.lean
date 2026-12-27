import LetterReal
import WordMass
import WordSpan
import StripOutput

/-! Every sequence occurs. A terminal strip preserves every
coefficient at every larger area, even for nonconstant sequences. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

variable {P : Patch} {α : Type} {S : Finset α} {f : α → State} {v : α → EndRow} {h : ℕ}

theorem Pending.enlarge (a : Pending P h) (l : Record P 0 S f v) (t : ℕ) :
    ∃ (Q : Patch) (o : Pt) (g : α → State),
      Disk Q.C (h+t) ∧ Perfect Q ∧ Record Q o S g v := by
  by_cases b : t=0
  · subst t
    exact ⟨P,0,f,a.disk,a.pm,l⟩
  have u := Nat.pos_of_ne_zero b
  have z : Seam P (band t) 0 := ⟨a.endAt,line_start t u,a.paired,band_zero⟩
  exact ⟨_,_,_,Disk.join a.disk (line_disk u) 0 z.sp z.sq,
    z.perfect a.pm (band_pm u),l.expand a.pm z u⟩

theorem word_output (sz : W.length=n+1) (b : W.sum≤3) (u : k=3+4*n+W.sum) (t : ℕ) :
    ∃ A, Output A (H k+t) k (2^W.sum*total n) (X₀^k*series X₀ W) := by
  cases W with
  | nil => simp at sz
  | cons d L =>
    have e := sz
    rw [List.length_cons] at e
    have w := b
    rw [List.sum_cons] at w u
    obtain ⟨P,a,α,S,f,v,c,j⟩ := ready_word (r:=d) (W:=L) (by omega)
    obtain ⟨Q,o,g,s,p,y⟩ := a.enlarge c.record t
    obtain ⟨A,h,r,x,i⟩ := physical s p
    have z {R : Type} [CommSemiring R] (z : R) :
        grand S v z=z^k*series z (d::L) := by
      rw [close_out,j,j,j]
      unfold arrive
      rw [reduce_end,
        show 2+d+4*L.length+L.sum+1=k by omega]
      rfl
    have q (j : ℕ) : frequency A j=readout k (d::L) j := by
      rw [y.read_bins s p h,z,readout]
    refine ⟨A,?_,x,i,?_,?_,q⟩
    · rw [r,stockArea,formula,(ceil_formula (show 3≤k by omega)).1]
      omega
    · apply forcing_of_bins
      · rw [q]
        exact (word_support sz _ _).mpr ⟨le_rfl,Nat.le_add_right ..⟩
      intro m g
      rw [q]
      exact Nat.eq_zero_of_not_pos fun p => g.not_ge ((word_support sz _ _).mp p).1
    rw [y.read_mass s p h,z,one_pow,one_mul,series_one sz]

theorem word_example (sz : W.length=n+1) (b : W.sum≤3) (u : k=3+4*n+W.sum) :
    ∃ A, Optimal A k ∧ (maxima A).card=2^W.sum*total n ∧ frequency A=readout k W := by
  obtain ⟨A,a⟩ := word_output sz b u 0
  exact ⟨A,⟨a.hex,a.pm,a.level,a.card⟩,a.size,funext a.bins⟩

end Hex.Honey.Charge
