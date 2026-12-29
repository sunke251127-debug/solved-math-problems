import SocketList
import SteadyPack

/-! A held bound and a paired bound on the same four-port center. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

variable {U : List Opening} {bill : (Fin m → Bool) → ℕ}

theorem CenterTable.steady (e : T.CenterTable L R hop)
    (sheet : PortSheet T L z U bill) (price : MixedFloors R z (fun _ => k))
    (sep : U.Pairwise fun p q => Apart p.1 q.1) {count : ℕ} (w : L.toFinset.card=count) :
    Steady L.toFinset U k count := by
  refine ⟨e.flat,w,sep,T.patch,T.toLayout.exact_cells e.layout,
    T.toMesh.physical e.good.valid,sheet.ready,?_⟩
  exact e.mixed (target:=fun _ => k) sheet.live sheet.cut price (fun _ _ _ => rfl)

theorem two_pairs (p q u v : Bool) :
    2≤lost p true+lost q false+lost u false+lost v true+
      (if p && !q then 1 else 0) + (if v && !u then 1 else 0) :=
  (by decide +kernel : ∀ x y a b : Bool,
      2≤lost x true+lost y false+lost a false+lost b true+
        (if x && !y then 1 else 0)+(if b && !a then 1 else 0)) p q u v

theorem paired_bill (n : ℕ) (h : 2≤n) (p q u v : Bool) :
    n-(lost p true+(lost q false+(lost u false+(lost v true+0)))) ≤
      n-2+(if p && !q then 1 else 0)+(if v && !u then 1 else 0) := by
  have := two_pairs p q u v
  omega

end Hex.Honey.QuotientData
