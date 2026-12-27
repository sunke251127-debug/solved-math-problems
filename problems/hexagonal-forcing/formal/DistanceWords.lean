import ScaleStep

/-! The complete criterion in the integer scale, with equalities stated on whole frequency tables. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem excess_table (l : W.length=n+1) (z : L.length=n+1)
    (u : W.sum=t) (v : L.sum=t) (s : t≤3) (e : excess W=excess L) (k : ℕ) :
    readout k W=readout k L :=
  (Radial.spectrum_iff k l z (u.le.trans s) (u.trans v.symm)).mpr
    (recover_light (l.trans z.symm) (u.le.trans s) (u.trans v.symm) e)

theorem winners_iff_weak (p : 3≤n) (r : 1≤t) (s : t≤3) (l : W.length=n+1)
    (z : L.length=n+1) (u : W.sum=t) (v : L.sum=t)
    (h : readout k W≠readout k L)
    (e : apart (readout k W k) (readout k L k)≤stepValue n t) :
    Winners n t (readout k) (readout k W) (readout k L) := by
  have f := (step_iff (by omega) l z u v k).mp e
  rcases near_all p r s l z u v f with a|⟨X,Y,w,q⟩
  · exact (h (excess_table l z u v s a k)).elim
  obtain ⟨x,y,m,b⟩ := w.legal p
  refine ⟨X,Y,w,?_⟩
  rcases q with ⟨g,i⟩|⟨g,i⟩
  · exact .inl ⟨excess_table l x u m s g k,excess_table z y v b s i k⟩
  exact .inr ⟨excess_table l y u b s g k,excess_table z x v m s i k⟩

theorem win_dist {F G : ℕ → ℕ} (p : 3≤n) (h : Winners n t (readout k) F G) :
    apart (F k) (G k)=stepValue n t := by
  obtain ⟨W,L,w,q⟩ := h
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w.attains p k
  rw [apart_flip]
  exact w.attains p k

theorem distance_words (p : 3≤n) (r : 1≤t) (s : t≤3)
    (l : W.length=n+1) (z : L.length=n+1) (u : W.sum=t) (v : L.sum=t)
    (h : readout k W≠readout k L) :
    stepValue n t≤apart (readout k W k) (readout k L k) ∧
    (apart (readout k W k) (readout k L k)=stepValue n t ↔
      Winners n t (readout k) (readout k W) (readout k L)) := by
  have m := winners_iff_weak p r s l z u v h
  refine ⟨?_,fun a => m a.le,win_dist p⟩
  rcases le_total (apart (readout k W k) (readout k L k)) (stepValue n t) with g|g
  · exact (win_dist p (m g)).ge
  exact g

theorem split_spectra (p : 3≤n) (h : slot n≤a) (g : a≤slot n+1)
    (z : slot n≤b) (w : b≤slot n+1) (k : ℕ) :
    readout k (edgeWord n 2 a)≠readout k (rearWord n b) := by
  intro e
  have d := edge_pos p
  have m := edge_size (a:=a) (n:=n) (by omega) (by omega) 2
  have t := rear_size (a:=b) (n:=n) (by omega) (by omega)
  have s : (edgeWord n 2 a).sum=(rearWord n b).sum := by
    simp [edgeWord,rearWord,duo,solo,run_sum]
  have l : edgeWord n 2 a≠[] := by
    intro u
    rw [u,List.length_nil] at m
    omega
  have v := excess_eq l (m.trans t.symm) s (congrFun e k)
  have j : (0:ℕ)=n-b := ((zeros63 (a:=a-1+1) (b:=b-1+1)
    (Nat.succ_pos _) (Nat.succ_pos _) (sub_eq_zero.mp
      ((double_diff m t).symm.trans (sub_eq_zero.mpr v)))).1.mp rfl).symm
  unfold slot at *
  omega

end
end Hex.Honey.Low
