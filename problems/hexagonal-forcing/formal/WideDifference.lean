import WidePeriod
import LawCounts

/-! Move the exceptional region one step inwards. The exact drop
in the bottom coefficient is a power of 16 times the ordinary
chain's bottom coefficient at a shorter length. -/
namespace Hex.Honey.Charge
variable {r n : ℕ}

def bottom (l r : ℕ) := moved l r (0:ℕ)

theorem travel_first (v : Vec ℕ) (r : ℕ) :
    travel 0 v (r+1)=travel 0 (stride v 0) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [travel,ih];rfl

theorem travel_after (l r : ℕ) :
    travel 0 (after 0 (0:ℕ) l) r=after 0 (0:ℕ) (l+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [travel,ih,← add_assoc,after]

def before (v : Vec ℕ) (r : ℕ) :=
  travel 0 (wideStride (stride (travel 0 v r) 0) 0) r

def later (v : Vec ℕ) (r : ℕ) :=
  travel 0 (stride (wideStride (travel 0 v r) 0) 0) r

theorem stride0 (v : Vec ℕ) : stride v 0=⟨24*v.a+34*v.b,8*v.a+12*v.b⟩ := by
  simp only [stride]
  congr 1 <;> ring

theorem wide0 (v : Vec ℕ) : wideStride v 0=⟨52*v.a+74*v.b,16*v.a+24*v.b⟩ := by
  simp only [wideStride,stride0]
  congr 1 <;> ring

set_option maxHeartbeats 700000 in
theorem before_diff (v : Vec ℕ) (r : ℕ) :
    (before v r).a=(later v r).a+16^r*(48*v.a+64*v.b) ∧
    (later v r).b=(before v r).b+16^r*(32*v.a+48*v.b) := by
  induction r generalizing v with
  | zero =>
    simp only [before,later,travel,stride0,wide0,pow_zero]
    omega
  | succ r ih =>
    have p : before v (r+1)=stride (before (stride v 0) r) 0 := by
      rw [before,travel_first v,travel,before]
    have q : later v (r+1)=stride (later (stride v 0) r) 0 := by
      rw [later,travel_first v,travel,later]
    obtain ⟨h,y⟩ := ih (stride v 0)
    rw [p,q,stride0 (before _ _),stride0 (later _ _)]
    simp only [h,y,pow_succ]
    rw [stride0 v]
    constructor <;> ring

theorem bottom_step (l r : ℕ) :
    bottom (l+r+1) r=bottom (l+r) (r+1) + 16^(r+1)*least 0 l := by
  obtain ⟨a,b⟩ := before_diff (after 0 (0:ℕ) l) r
  unfold before later at a b
  rw [travel_after] at a b
  unfold bottom moved finish least Q
  rw [travel_first _ r,after,a,b,pow_succ]
  ring

end Hex.Honey.Charge
