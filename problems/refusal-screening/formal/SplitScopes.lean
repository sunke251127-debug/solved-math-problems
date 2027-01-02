import SplitSelection

/-! Every verified leaf gives the required rational comparison. -/
namespace Screening.Split.Packet

def Origin (a : Data ℚ) :=
  a.x=1 ∧ a.y=1 ∧ a.u=2 ∧ a.v=2 ∧ a.h=3 ∧ a.n=0 ∧ a.d=1

def Positive (b : Band) (a : Data ℚ) : Prop :=
  ∃ k j m n,
    Permitted b a.x (a.h+a.n) a.l k ∧ Permitted b a.y (a.h+a.n) a.l j ∧
    Side m (a.h-a.v) ∧ Side n (a.h-a.u) ∧ 0 < gap rat b k j m n a

def Good (b : Band) (a : Data ℚ) : Prop :=
  a.h+a.n < 3 ∨ Origin a ∨ Positive b a

variable {p : Six ℕ}

theorem positive {b : Band} {w : Bool} {r : Data (Lifted p)}
    (h : testGap b (r.func Lifted.raw) w = true) : Positive b (r.func Lifted.val) := by
  unfold testGap at h
  dsimp only [Data.func] at h
  split at h
  · rename_i k j hx hy
    have q := r.h.good.plus r.n.good
    have a := picked r.x.good q r.l.good hx
    have c := picked r.y.good q r.l.good hy
    obtain ⟨m,mh,mc⟩ := part (r.h.good.minus r.v.good) h
    obtain ⟨n,nh,nc⟩ := part (r.h.good.minus r.u.good) mc
    refine ⟨k,j,m,n,a,c,mh,nh,?_⟩
    have g := gap_eval b k j m n r
    have i : Eval p 1 1 := by simpa using number_eval p 1
    have u := (g.minus i).nonneg nc
    exact lt_of_lt_of_le (by decide : (0:ℚ)<1) (sub_nonneg.mp u)
  contradiction

theorem leaf_good {b : Band} {t : Mode} {r : Data (Lifted p)}
    (h : leaf b (r.func Lifted.raw) t = true) : Good b (r.func Lifted.val) := by
  cases t with
  | ordinary => exact Or.inr <| Or.inr (positive (w:=false) h)
  | wide => exact Or.inr <| Or.inr (positive (w:=true) h)
  | small =>
    left
    have z : Eval p 3 3 := by simpa using number_eval p 3
    exact (r.h.good.plus r.n.good).lt z h
  | exact =>
    right
    left
    simp only [leaf,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨x,y⟩,u⟩,v⟩,hh⟩,nn⟩,d⟩ := h
    exact ⟨by simpa using r.x.good.isN x,by simpa using r.y.good.isN y,
      by simpa using r.u.good.isN u,by simpa using r.v.good.isN v,
      by simpa using r.h.good.isN hh,by simpa using r.n.good.isN nn,
      by simpa using r.d.good.isN d⟩

theorem valid (b : Band) (o : Bool) :
    Valid (test b o) (fun x => Good b (data rat b o (rat ∘ x))) := by
  intro p P x m e h
  let f : Env (Lifted p) := fun i => ⟨P i,x i,e i⟩
  let r := data (lit p) b o f
  have w : leaf b (r.func Lifted.raw) m = true := by
    unfold r
    rw [(raw_sends p).seed]
    exact h
  have u := leaf_good w
  unfold r at u
  rw [(val_sends p).seed] at u
  exact u

end Screening.Split.Packet
