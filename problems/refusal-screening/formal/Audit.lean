import Sharp
import Front
import Triple
import Rounds
import Comb
import Envelope
import SuffixUpper
import RectTree
import PairExact
import PairStability
import BatchLimit
import CubeGame
import PortScale
import PortModes
import HitGap

namespace Screening

/-- The fully quantified minimax statement, with T=t+1. -/
theorem minimax (r t b : ℕ) :
    (∀ (V : Type) [DecidableEq V] (G : Goal V),
      Certificates G r t → Win G (Budget V r) [] b) ↔ r*t ≤ b := by
  constructor
  · intro h
    exact (Rows.sharp r t b).mp (h _ _ (Rows.cert r t))
  · intro hb V _ G cert
    exact (frontUpper cert).compile.mono hb

-- The same example rules out a smaller total, even after pre-offer batching.
theorem rowsFrontNecessary (r t p q : ℕ)
    (h : Front (Rows.target r t) q p (Budget (Rows.Students r t) r)) :
    r*t ≤ p*q :=
  (Rows.sharp r t (p*q)).mp h.compile

#print axioms Screening.adaptiveUpper
#print axioms Screening.adaptiveLower
#print axioms Screening.Rows.sharp
#print axioms Screening.frontUpper
#print axioms Screening.Front.compile
#print axioms Screening.minimax
#print axioms Screening.rowsFrontNecessary
#print axioms Screening.Order.bound
#print axioms Screening.Rounds.normalize
#print axioms Screening.Rounds.reverse
#print axioms Screening.Rounds.mixed_bound
#print axioms Screening.Rounds.binary
#print axioms Screening.oneStatic
#print axioms Screening.Ratio.square
#print axioms Screening.Ratio.price
#print axioms Screening.Comb.lastStep
#print axioms Screening.Comb.preLower

#print axioms Screening.Envelope.threshold
#print axioms Screening.Envelope.zeroExtra

#print axioms Screening.Universal.forceHeavy
#print axioms Screening.Universal.noSpeculationGain
#print axioms Screening.Suffix.embed
#print axioms Screening.Suffix.suffixLower
#print axioms Screening.Suffix.suffixUpper
#print axioms Screening.Suffix.exactBatches

#print axioms Screening.Rect.single
#print axioms Screening.Rect.stronger
#print axioms Screening.Rect.project
#print axioms Screening.Rect.afterFirst
#print axioms Screening.Rect.twoCuts
#print axioms Screening.Rect.coverLower
#print axioms Screening.Rect.coverUpper
#print axioms Screening.Rect.tree
#print axioms Screening.Rect.exactCover
#print axioms Screening.Rect.symmetricRec
#print axioms Screening.Rect.minimaxCover
#print axioms Screening.Rect.dual

#print axioms Screening.Pairs.countFirst
#print axioms Screening.Pairs.countFlag
#print axioms Screening.Pairs.Sys.outside
#print axioms Screening.Pairs.Sys.hitMany
#print axioms Screening.Pairs.Sys.multiplicity
#print axioms Screening.Pairs.Sys.loss
#print axioms Screening.Pairs.Sys.reachable
#print axioms Screening.Pairs.Sys.linkCount
#print axioms Screening.Pairs.Sys.point
#print axioms Screening.Pairs.Sys.envelope
#print axioms Screening.Pairs.Sys.ground
#print axioms Screening.Pairs.construct
#print axioms Screening.Pairs.exactGround
#print axioms Screening.Pairs.Sys.advance
#print axioms Screening.Pairs.Sys.walk
#print axioms Screening.Pairs.Sys.stability

#print axioms Screening.BatchTwo.compress
#print axioms Screening.BatchTwo.residual
#print axioms Screening.BatchTwo.avoid
#print axioms Screening.BatchTwo.policy
#print axioms Screening.BatchTwo.completeOne
#print axioms Screening.BatchTwo.joint
#print axioms Screening.BatchTwo.merge
#print axioms Screening.BatchTwo.budget
#print axioms Screening.BatchTwo.sharpLead

#print axioms Screening.Cube.separation
#print axioms Screening.Cube.noTriple
#print axioms Screening.Cube.translate
#print axioms Screening.Cube.sliceBound
#print axioms Screening.Cube.total
#print axioms Screening.Cube.farCount
#print axioms Screening.Cube.clique
#print axioms Screening.Cube.holes
#print axioms Screening.Cube.cost
#print axioms Screening.Cube.Private.num
#print axioms Screening.Cube.conflict
#print axioms Screening.Cube.bridge

#print axioms Screening.Ports.lower
#print axioms Screening.Ports.expose
#print axioms Screening.Ports.isolateCost
#print axioms Screening.Ports.exactly
#print axioms Screening.Ports.clean
#print axioms Screening.Ports.viable
#print axioms Screening.Ports.critical
#print axioms Screening.Ports.feasible
#print axioms Screening.Ports.allPaid
#print axioms Screening.Ports.amount
#print axioms Screening.Ports.cubic
#print axioms Screening.Ports.quartic
#print axioms Screening.Ports.decode
#print axioms Screening.Ports.choices
#print axioms Screening.Ports.numbers
#print axioms Screening.Ports.numbers2
#print axioms Screening.Ports.internalModes
#print axioms Screening.Ports.oneMode
#print axioms Screening.Ports.twoModes
#print axioms Screening.Ports.padding
#print axioms Screening.Ports.sphereSize
#print axioms Screening.Ports.progression
#print axioms Screening.Ports.largeMatching
#print axioms Screening.Ports.cubeScale
#print axioms Screening.Ports.leads
#print axioms Screening.Ports.cap
#print axioms Screening.Ports.transfer

#print axioms Screening.Hits.thin
#print axioms Screening.Hits.keepMinimal
#print axioms Screening.Hits.privateEdge
#print axioms Screening.Hits.trim
#print axioms Screening.Hits.onto
#print axioms Screening.Hits.keepSupp
#print axioms Screening.Hits.identity
#print axioms Screening.Hits.pile
#print axioms Screening.Hits.weighted
#print axioms Screening.Hits.outside
#print axioms Screening.Hits.gap

end Screening
