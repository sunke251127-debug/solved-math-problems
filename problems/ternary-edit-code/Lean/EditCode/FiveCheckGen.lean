import EditCode.FiveCheck
import Lean

open Lean Elab Command

/-- Split a single fixed-symbol decision at successive possible first anchors.
Each generated declaration contains a small closed kernel computation, or an
application of the proved two-branch rule. The generator supplies no axiom. -/
elab "certifySection " s:num k:num r:num " as " out:ident : command => do
  let sn := s.getNat
  let kn := k.getNat
  if sn ≥ 3 || kn = 0 || kn > 81 then throwError "invalid section parameters"
  let ident (part : String) (i : Nat) := mkIdent (Name.mkSimple s!"{out.getId}_{part}_{i}")
  let literal := fun i : Nat => Syntax.mkNumLit (toString i)
  let endAt := 82-kn
  let endId := ident "tail" endAt
  let startAt := literal endAt
  let startFuel := literal (81-endAt)
  elabCommand (← `(private theorem $endId :
    EditCode.Anchored.search EditCode.Five.Packed.edge (EditCode.Five.Packed.finish $r)
      $startFuel $k (EditCode.Five.Packed.suffix $s $startAt) (List.finRange 243) = false := by decide +kernel))
  for pos in [:endAt] do
    let i := endAt-1-pos
    let current := literal i
    let next := literal (i+1)
    let v := literal (sn*81+i)
    let fuel := literal (80-i)
    let previousFuel := literal (81-i)
    let remaining := literal (kn-1)
    let take := ident "take" i
    let tail := ident "tail" i
    let skip := ident "tail" (i+1)
    elabCommand (← `(private theorem $take :
      EditCode.Anchored.search EditCode.Five.Packed.edge (EditCode.Five.Packed.finish $r)
        $fuel $remaining ((EditCode.Five.Packed.suffix $s $next).filter (EditCode.Five.Packed.edge $v))
          ((List.finRange 243).filter (EditCode.Five.Packed.edge $v)) = false := by decide +kernel))
    elabCommand (← `(private theorem $tail :
      EditCode.Anchored.search EditCode.Five.Packed.edge (EditCode.Five.Packed.finish $r)
        $previousFuel $k (EditCode.Five.Packed.suffix $s $current) (List.finRange 243) = false :=
          EditCode.Five.Packed.joinBranches $take $skip))
  let first := ident "tail" 0
  elabCommand (← `(theorem $out : EditCode.Five.Packed.sectionCheck $s $k $r = false := $first))
