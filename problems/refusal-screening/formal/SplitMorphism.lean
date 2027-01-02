import SplitTest

/-! The symbolic formula and its interpretation over the rationals. -/
namespace Screening.Split.Packet

variable {α β : Type}

def Data.func (φ : α → β) (u : Data α) : Data β :=
  ⟨φ u.x,φ u.y,φ u.u,φ u.v,φ u.h,φ u.n,φ u.l,φ u.d⟩

variable [Add α] [Sub α] [Mul α] [Add β] [Sub β] [Mul β]
  {c : ℕ → α} {d : ℕ → β} {φ : α → β}

structure Sends (φ : α → β) (c : ℕ → α) (d : ℕ → β) : Prop where
  num : ∀ n, φ (c n) = d n
  pl : ∀ x y, φ (x+y) = φ x + φ y
  mi : ∀ x y, φ (x-y) = φ x - φ y
  ti : ∀ x y, φ (x*y) = φ x * φ y

theorem Sends.seed (s : Sends φ c d) (b : Band) (o : Bool) (p : Env α) :
    (data c b o p).func φ = data d b o (φ ∘ p) := by
  cases o <;> cases b <;>
    simp only [Data.func,data,bandL,bandD,ite_true,ite_false,Bool.false_eq_true,
      Function.comp_apply,s.num,s.pl,s.ti,s.mi]

theorem Sends.polynomial (s : Sends φ c d) (b : Band) (k j : Row)
    (m n : Bool) (w : Data α) :
    φ (gap c b k j m n w) = gap d b k j m n (w.func φ) := by
  have he (x t : α) : φ (eta c b x t) = eta d b (φ x) (φ t) := by
    cases b <;> simp only [eta,s.num,s.pl,s.ti,s.mi]
  have ht (k : Row) (x q v t : α) :
      φ (tax c k x q v t) = tax d k (φ x) (φ q) (φ v) (φ t) := by
    cases k <;> simp only [tax,s.num,s.pl,s.ti,s.mi]
  have hd (k : Row) (x : α) : φ (den c k x) = den d k (φ x) := by
    cases k <;> simp only [den,s.num]
  have hf (k : Row) (z q : α) : φ (fee c k z q) = fee d k (φ z) (φ q) := by
    cases k <;> simp only [fee,s.num,s.ti,s.mi]
  simp only [gap,Data.func,loss,apply_ite φ,he,ht,hd,hf,s.num,s.pl,s.ti,s.mi]

variable {p : Six ℕ}

theorem raw_sends (p : Six ℕ) : Sends Lifted.raw (lit p) number :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem val_sends (p : Six ℕ) : Sends Lifted.val (lit p) rat :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem gap_eval (b : Band) (k j : Row) (m n : Bool) (w : Data (Lifted p)) :
    Eval p (gap number b k j m n (w.func Lifted.raw))
      (gap rat b k j m n (w.func Lifted.val)) := by
  rw [← (raw_sends p).polynomial,← (val_sends p).polynomial]
  exact (gap (lit p) b k j m n w).good

end Screening.Split.Packet
