import Band
namespace Hex.Honey
variable {n : ℕ} {f : State}

theorem along_band {i : ℤ} (z : Legal (band n) f) (a : 1≤i) (b : i≤n) :
    (f (B (row (i-1)))=true → f (B (row i))=true) ∧
    (f (B (row i))=true → f (W (row i))=true) ∧
    (f (W (row i))=true → f (W (row (i-1)))=true) := by
  have ba := z.1 _ _ (on_line a b 5)
  have bb := z.1 _ _ (on_line a b 1)
  have bc := z.1 _ _ (on_line a b 3)
  obtain ⟨_,b1,_,b3,_,b5⟩ := bh i
  obtain ⟨_,w1,_,w3,_,w5⟩ := wh i
  rw [b5,w5,← z.2 _ _ (band_top a b)] at ba
  rw [b1,w1] at bb
  rw [b3,w3,z.2 _ _ (band_bottom a b)] at bc
  exact ⟨ba,bb,bc⟩

theorem constant_row (z : Legal (band n) f) (i : ℕ) (a : i≤n) :
    f (B (row i))=f (B 0) ∧ f (W (row i))=f (B 0) := by
  induction i with
  | zero => exact ⟨rfl,(z.2 _ _ band_zero).symm⟩
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    obtain ⟨l,r,s⟩ := along_band (i:=(↑(i+1:ℕ):ℤ)) z (by omega) (by omega)
    rw [show (↑(i+1:ℕ):ℤ)-1=i by omega,p] at l
    rw [show (↑(i+1:ℕ):ℤ)-1=i by omega,q] at s
    exact ⟨Bool.eq_iff_iff.mpr ⟨fun h => s (r h),l⟩,
      Bool.eq_iff_iff.mpr ⟨s,fun h => r (l h)⟩⟩

theorem constant_band (pos : 0<n) (z : Legal (band n) f) :
    ∀ v, Live (band n).C v → f v=f (B 0) := by
  have same (p q : Pt) (m : (band n).M p q) :
      f (B p)=f (B 0) ∧ f (W q)=f (B 0) := by
    have h := z.2 _ _ m
    rcases m with ⟨rfl,rfl⟩|⟨i,a,b,eq⟩
    · exact ⟨rfl,h.symm⟩
    have all := constant_row z i.toNat (by omega)
    rw [show (↑i.toNat:ℤ)=i by omega] at all
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨all.1,h.symm.trans all.1⟩
    · exact ⟨h.trans all.2,all.2⟩
  rintro _ ⟨p,q,e,rfl|rfl⟩
  · obtain ⟨b,h⟩ := ((band_pm pos).cover _ _ e).1
    exact (same _ _ h).1
  · obtain ⟨a,h⟩ := ((band_pm pos).cover _ _ e).2
    exact (same _ _ h).2

theorem band_enough (pos : 0<n) :
    Enough (band n) 0 (fun f => f (B 0)=true) :=
  ⟨∅,by simp,by simp,fun _ h a _ v hv => (constant_band pos h v hv).trans a⟩
end Hex.Honey
