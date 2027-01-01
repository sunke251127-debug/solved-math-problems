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
import TripleSharp
import PackSpan
import RoutePeak
import RouteSupport
import ArcParallel
import CellMaximum
import CellUnconditional
import TransitionSum
import TransitionPayers
import TransitionSmall
import TransitionParity
import TransitionMix
import ForestEnergy
import ForestChoice
import ForestOrdered
import ForestConstants
import ForestScale
import ObserveJoint
import ObserveGuess
import ObserveFixed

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

#print axioms Screening.Plane.Low.extend
#print axioms Screening.Plane.Low.widen
#print axioms Screening.Plane.prodX
#print axioms Screening.Plane.prodY
#print axioms Screening.Plane.Low.mulX
#print axioms Screening.Plane.Low.mulY
#print axioms Screening.Plane.Low.split
#print axioms Screening.Plane.Low.start
#print axioms Screening.Plane.Dep.down
#print axioms Screening.Plane.Dep.mulX
#print axioms Screening.Plane.Dep.mulY
#print axioms Screening.Plane.newMark
#print axioms Screening.Plane.monic
#print axioms Screening.Plane.pool
#print axioms Screening.Plane.vanishes
#print axioms Screening.Plane.truncate
#print axioms Screening.Plane.Clipped.down
#print axioms Screening.Plane.mem_marks
#print axioms Screening.Plane.level_bound
#print axioms Screening.Plane.count_bound
#print axioms Screening.Plane.marks_mono
#print axioms Screening.Plane.missing
#print axioms Screening.Plane.width_mono
#print axioms Screening.Plane.relative
#print axioms Screening.Plane.normalized
#print axioms Screening.Plane.capacity_pos
#print axioms Screening.Plane.descend
#print axioms Screening.Plane.jumps
#print axioms Screening.Plane.Sep.down
#print axioms Screening.Plane.density
#print axioms Screening.Plane.integral
#print axioms Screening.Plane.inverse_sum
#print axioms Screening.Plane.capacity_step
#print axioms Screening.Plane.capacity_mono
#print axioms Screening.Plane.triangle
#print axioms Screening.Plane.capacity_formula
#print axioms Screening.Plane.label_inj
#print axioms Screening.Plane.root
#print axioms Screening.Plane.clip_pairs
#print axioms Screening.Plane.sep_pairs
#print axioms Screening.Plane.weighted_pairs
#print axioms Screening.Plane.pack_pairs

#print axioms Screening.Hits.Cut.inj
#print axioms Screening.Hits.Cut.cover
#print axioms Screening.Hits.Cut.union
#print axioms Screening.Hits.selection
#print axioms Screening.Hits.mass_pos
#print axioms Screening.Hits.mass_sum
#print axioms Screening.Hits.Cut.forced
#print axioms Screening.Hits.Cut.replace
#print axioms Screening.Hits.Cut.compress
#print axioms Screening.Hits.Cut.marks_bound
#print axioms Screening.Hits.Cut.star
#print axioms Screening.Hits.starCover
#print axioms Screening.Hits.Cut.outside_bound
#print axioms Screening.Hits.compressed_support
#print axioms Screening.Hits.Minimum.keep
#print axioms Screening.Hits.Minimum.localize
#print axioms Screening.Hits.Minimum.sub
#print axioms Screening.Hits.rank_three
#print axioms Screening.Hits.base_two
#print axioms Screening.Hits.below_profile
#print axioms Screening.Hits.profile_base
#print axioms Screening.Hits.compare_next
#print axioms Screening.Hits.rank_three_error
#print axioms Screening.Hits.capacity_choose
#print axioms Screening.Hits.mem_eligible
#print axioms Screening.Hits.card_eligible
#print axioms Screening.Hits.eligible_mk
#print axioms Screening.Hits.covers_core
#print axioms Screening.Hits.core_minimum
#print axioms Screening.Hits.mem_fan
#print axioms Screening.Hits.fan_rank
#print axioms Screening.Hits.Groups.some
#print axioms Screening.Hits.Groups.minimum
#print axioms Screening.Hits.Groups.tag
#print axioms Screening.Hits.Groups.support
#print axioms Screening.Hits.group_construction
#print axioms Screening.Hits.profile_lower

#print axioms Screening.Packing.mem_cone
#print axioms Screening.Packing.mem_support
#print axioms Screening.Packing.pos_iff
#print axioms Screening.Packing.out_zero
#print axioms Screening.Packing.cone_one
#print axioms Screening.Packing.cone_add
#print axioms Screening.Packing.cone_trade
#print axioms Screening.Packing.pick
#print axioms Screening.Packing.not_edge
#print axioms Screening.Packing.Best.saturated
#print axioms Screening.Packing.shift_support
#print axioms Screening.Packing.Step.card
#print axioms Screening.Packing.Step.admissible
#print axioms Screening.Packing.Step.move
#print axioms Screening.Packing.Step.drift
#print axioms Screening.Packing.Step.drops
#print axioms Screening.Packing.Step.stable
#print axioms Screening.Packing.Base.at_state
#print axioms Screening.Packing.Base.begin_at
#print axioms Screening.Packing.Base.low
#print axioms Screening.Packing.Base.high
#print axioms Screening.Packing.Base.unchanged
#print axioms Screening.Packing.Base.always
#print axioms Screening.Packing.extension
#print axioms Screening.Packing.Base.active
#print axioms Screening.Packing.missed_mem
#print axioms Screening.Packing.Base.faces
#print axioms Screening.Packing.Base.petal_size
#print axioms Screening.Packing.Base.private_petal
#print axioms Screening.Packing.Base.lower
#print axioms Screening.Packing.Base.replace
#print axioms Screening.Packing.Base.smaller
#print axioms Screening.Packing.spanning
#print axioms Screening.Layers.Walk.self
#print axioms Screening.Layers.Walk.arc
#print axioms Screening.Layers.Walk.trans
#print axioms Screening.Layers.Walk.mono
#print axioms Screening.Layers.Walk.flip
#print axioms Screening.Layers.Tied.self
#print axioms Screening.Layers.Tied.swap
#print axioms Screening.Layers.Tied.trans
#print axioms Screening.Layers.Tied.delete
#print axioms Screening.Layers.Roots.iff
#print axioms Screening.Layers.Roots.idem
#print axioms Screening.Layers.Roots.flip
#print axioms Screening.Layers.roots_exist
#print axioms Screening.Layers.Roots.expand
#print axioms Screening.Layers.Roots.forest
#print axioms Screening.Layers.Roots.internal
#print axioms Screening.Layers.Slim.no_triangle
#print axioms Screening.Layers.end_cases
#print axioms Screening.Layers.Slim.inj_side
#print axioms Screening.Layers.Slim.quarter
#print axioms Screening.Layers.Roots.step
#print axioms Screening.Layers.Roots.goes
#print axioms Screening.Layers.Roots.needed
#print axioms Screening.Layers.Needed.unique
#print axioms Screening.Layers.Needed.distinct
#print axioms Screening.Layers.Needed.no_skip
#print axioms Screening.Layers.Roots.external
#print axioms Screening.Layers.Roots.arcs
#print axioms Screening.Layers.Valid.reduce
#print axioms Screening.Layers.Seat.three
#print axioms Screening.Layers.Solo.single
#print axioms Screening.Layers.Follows.push
#print axioms Screening.Layers.Follows.tie
#print axioms Screening.Layers.Solo.tied
#print axioms Screening.Layers.ArcRows.base
#print axioms Screening.Layers.ArcRows.rest
#print axioms Screening.Layers.ArcRows.needed
#print axioms Screening.Layers.ArcRows.unary
#print axioms Screening.Layers.shrink_score
#print axioms Screening.Layers.grow_score
#print axioms Screening.Layers.Valid.dense
#print axioms Screening.Layers.Valid.bound
#print axioms Screening.Layers.Pivotal.witness
#print axioms Screening.Layers.miss
#print axioms Screening.Layers.Pack.col
#print axioms Screening.Layers.in_core
#print axioms Screening.Layers.Pack.locate
#print axioms Screening.Layers.core_size
#print axioms Screening.Layers.pick_core
#print axioms Screening.Layers.Pack.at_slot
#print axioms Screening.Layers.Pack.size
#print axioms Screening.Layers.Pack.extract
#print axioms Screening.Layers.Pack.min_le
#print axioms Screening.Layers.Pack.fit
#print axioms Screening.Layers.Pack.row
#print axioms Screening.Layers.Pack.rows
#print axioms Screening.Layers.Rows.avoid
#print axioms Screening.Layers.Rows.must
#print axioms Screening.Layers.Rows.diff
#print axioms Screening.Layers.Rows.sparse
#print axioms Screening.Layers.Rows.never
#print axioms Screening.Layers.Rows.solo
#print axioms Screening.Layers.Rows.at_left
#print axioms Screening.Layers.Rows.at_right
#print axioms Screening.Layers.Rows.at_middle
#print axioms Screening.Layers.Rows.light
#print axioms Screening.Layers.Rows.valid
#print axioms Screening.Layers.Pack.zero
#print axioms Screening.Layers.Pack.one
#print axioms Screening.Layers.Ends.cut
#print axioms Screening.Layers.Ends.deficit
#print axioms Screening.Layers.Ends.assign
#print axioms Screening.Layers.hop.start
#print axioms Screening.Layers.hop.finish
#print axioms Screening.Layers.Ends.link
#print axioms Screening.Layers.Pack.make
#print axioms Screening.Layers.Ends.routes
#print axioms Screening.Layers.Floors.pack
#print axioms Screening.Layers.Pack.minimum
#print axioms Screening.Layers.mem_votes
#print axioms Screening.Layers.Minimum.zero
#print axioms Screening.Layers.Minimum.one
#print axioms Screening.Layers.Pivotal.mono
#print axioms Screening.Layers.pivotal_of
#print axioms Screening.Layers.all_vote
#print axioms Screening.Layers.thread
#print axioms Screening.Layers.weave_cut
#print axioms Screening.Layers.weave_left
#print axioms Screening.Layers.weave_right
#print axioms Screening.Layers.weave_min
#print axioms Screening.Layers.tree_min
#print axioms Screening.Layers.tree_middle
#print axioms Screening.Layers.tree_last
#print axioms Screening.Layers.tree_full
#print axioms Screening.Layers.grid_road
#print axioms Screening.Layers.grid_cut
#print axioms Screening.Layers.grid_min
#print axioms Screening.Layers.grid_diag
#print axioms Screening.Layers.grid_cross
#print axioms Screening.Layers.grid_full
#print axioms Screening.Layers.balanced
#print axioms Screening.Layers.tree_value
#print axioms Screening.Layers.grid_value
#print axioms Screening.Layers.Realizes.maximum
#print axioms Screening.Layers.two_examples
#print axioms Screening.Layers.exact_zero
#print axioms Screening.Layers.exact_one
#print axioms Screening.Layers.Blocks.more
#print axioms Screening.Layers.Blocks.thin
#print axioms Screening.Layers.pivotal_iff_irred
#print axioms Screening.Layers.determines_iff
#print axioms Screening.Layers.pivotal_iff_protect
#print axioms Screening.Layers.Needed.bound
#print axioms Screening.Layers.directed_grid
#print axioms Screening.Layers.double_star
#print axioms Screening.Layers.arc_maximum
#print axioms Screening.Layers.left_mono
#print axioms Screening.Layers.replace_walk
#print axioms Screening.Layers.MinimalKeep.local_need
#print axioms Screening.Layers.local_minimal
#print axioms Screening.Layers.self_minimal
#print axioms Screening.Layers.copy_mem
#print axioms Screening.Layers.forced_copies
#print axioms Screening.Layers.replace_faults
#print axioms Screening.Layers.LocalNeed.blocker
#print axioms Screening.Layers.blocker_local
#print axioms Screening.Layers.minimal_iff_cost
#print axioms Screening.Layers.preserver_cost
#print axioms Screening.Layers.MinimalKeep.copy_bound
#print axioms Screening.Layers.Needed.parallel
#print axioms Screening.Layers.fault_lower
#print axioms Screening.Cells.sparse_labels
#print axioms Screening.Cells.post_bound
#print axioms Screening.Cells.diag_inj
#print axioms Screening.Cells.diagonal_payment
#print axioms Screening.Cells.row_charge
#print axioms Screening.Cells.paid_total
#print axioms Screening.Cells.pay_differences
#print axioms Screening.Cells.intersections
#print axioms Screening.Cells.common_and_difference
#print axioms Screening.Cells.diagram_le_charge
#print axioms Screening.Cells.condition_of_degrees
#print axioms Screening.Cells.grid_row
#print axioms Screening.Cells.grid_one
#print axioms Screening.Cells.diagram_insert
#print axioms Screening.Cells.grid_payment
#print axioms Screening.Cells.Avoids.reduce
#print axioms Screening.Cells.contact_budget
#print axioms Screening.Cells.group_iff
#print axioms Screening.Cells.support_iff
#print axioms Screening.Cells.total_groups
#print axioms Screening.Cells.choose_routes
#print axioms Screening.Cells.group_forced
#print axioms Screening.Cells.selection_budget
#print axioms Screening.Cells.chosen_bound
#print axioms Screening.Cells.mem_centers
#print axioms Screening.Cells.select_centers
#print axioms Screening.Cells.middle_upper
#print axioms Screening.Cells.middle_degree
#print axioms Screening.Cells.width_iff
#print axioms Screening.Cells.mass_pos
#print axioms Screening.Cells.sum_fee
#print axioms Screening.Cells.mass_cell
#print axioms Screening.Cells.mass_total
#print axioms Screening.Cells.crowd_size
#print axioms Screening.Cells.prefix_card
#print axioms Screening.Cells.stairs_route
#print axioms Screening.Cells.stairs_active
#print axioms Screening.Cells.stairs_cut
#print axioms Screening.Cells.stairs_vote
#print axioms Screening.Cells.stair_center
#print axioms Screening.Cells.stair_count
#print axioms Screening.Cells.stair_left
#print axioms Screening.Cells.stair_right
#print axioms Screening.Cells.stair_sizes
#print axioms Screening.Cells.stair_selection
#print axioms Screening.Cells.stair_nesting
#print axioms Screening.Cells.stair_condition
#print axioms Screening.Cells.fixed_end_exact
#print axioms Screening.Cells.sum_on_support
#print axioms Screening.Cells.balance_grid
#print axioms Screening.Cells.dense_budget
#print axioms Screening.Cells.dense_middle
#print axioms Screening.Cells.fixed_end_lower
#print axioms Screening.Cells.dense_fixed_end_exact
#print axioms Screening.Transition.pair_coarse
#print axioms Screening.Transition.two_directions
#print axioms Screening.Transition.one_direction
#print axioms Screening.Transition.charge_fine
#print axioms Screening.Transition.large_difference
#print axioms Screening.Transition.reciprocal
#print axioms Screening.Transition.split_charge
#print axioms Screening.Transition.charge_at_two_sets
#print axioms Screening.Transition.positive_sum
#print axioms Screening.Transition.weight_budget
#print axioms Screening.Transition.changes
#print axioms Screening.Transition.active_cost
#print axioms Screening.Transition.squares
#print axioms Screening.Transition.positive_side
#print axioms Screening.Transition.constants
#print axioms Screening.Transition.band_compare
#print axioms Screening.Transition.balanced_odd
#print axioms Screening.Transition.far_budget
#print axioms Screening.Transition.opposite
#print axioms Screening.Transition.enough_for_small
#print axioms Screening.Transition.small_finish
#print axioms Screening.Transition.deletion
#print axioms Screening.Transition.root_exists
#print axioms Screening.Transition.root_coefficient
#print axioms Screening.Transition.coefficient_bound
#print axioms Screening.Transition.linear_range
#print axioms Screening.Transition.rounding_interval
#print axioms Screening.Transition.rounded_first
#print axioms Screening.Transition.rounded_second
#print axioms Screening.Transition.gain
#print axioms Screening.Transition.mixed_beats_split
#print axioms Screening.Transition.sum_dispersion
#print axioms Screening.Transition.dispersion
#print axioms Screening.Transition.differences
#print axioms Screening.Transition.shared_product
#print axioms Screening.Transition.share_price
#print axioms Screening.Transition.uniform_price
#print axioms Screening.Transition.exclusive_capacity
#print axioms Screening.Forest.remote
#print axioms Screening.Forest.one_small
#print axioms Screening.Forest.coarse_adjusted
#print axioms Screening.Forest.adjusted_large
#print axioms Screening.Forest.one_bound
#print axioms Screening.Forest.two_base
#print axioms Screening.Forest.extend_bound
#print axioms Screening.Forest.two_bound
#print axioms Screening.Forest.ordered_local
#print axioms Screening.Forest.order_square
#print axioms Screening.Forest.residual
#print axioms Screening.Forest.low_forces_residual
#print axioms Screening.Forest.price_extra
#print axioms Screening.Forest.small_surplus
#print axioms Screening.Forest.parity_reserve
#print axioms Screening.Forest.deletion_strict
#print axioms Screening.Forest.small_component
#print axioms Screening.Forest.split_product
#print axioms Screening.Forest.cubic_gap
#print axioms Screening.Forest.last_gap
#print axioms Screening.Forest.strict_comparison
#print axioms Screening.Forest.linear_allowance
#print axioms Screening.Forest.side_subtotal
#print axioms Screening.Forest.cost_share
#print axioms Screening.Forest.unique_isolator
#print axioms Screening.Forest.private_restored
#print axioms Screening.Forest.lift_witness
#print axioms Screening.Forest.overlap
#print axioms Screening.Forest.rooted
#print axioms Screening.Forest.sorted_linear
#print axioms Screening.Forest.centered_energy
#print axioms Screening.Forest.concentration
#print axioms Screening.Forest.parameters
#print axioms Screening.Forest.external_marks
#print axioms Screening.Forest.optional_count
#print axioms Screening.Forest.mark_rounding
#print axioms Screening.Forest.forced_degrees
#print axioms Screening.Forest.tree_not_optimal
#print axioms Screening.Forest.one_label
#print axioms Screening.Forest.need_private
#print axioms Screening.Forest.classify_external
#print axioms Screening.Forest.slope_bound
#print axioms Screening.Forest.tree_order
#print axioms Screening.Observation.balanced_range
#print axioms Screening.Observation.mass_witness
#print axioms Screening.Observation.mass_more
#print axioms Screening.Observation.mass_drop
#print axioms Screening.Observation.put_else
#print axioms Screening.Observation.put_self
#print axioms Screening.Observation.mass_set
#print axioms Screening.Observation.majority
#print axioms Screening.Observation.twin_size
#print axioms Screening.Observation.twin_weight
#print axioms Screening.Observation.twin_mass
#print axioms Screening.Observation.leaf_bound
#print axioms Screening.Observation.freeze_legal
#print axioms Screening.Observation.free_step
#print axioms Screening.Observation.twin_legal
#print axioms Screening.Observation.twin_step
#print axioms Screening.Observation.constant_test
#print axioms Screening.Observation.fixed_step
#print axioms Screening.Observation.single_step
#print axioms Screening.Observation.reply
#print axioms Screening.Observation.price_bound
#print axioms Screening.Observation.homogeneous_lower
#print axioms Screening.Observation.scan_length
#print axioms Screening.Observation.scan_data
#print axioms Screening.Observation.scan_identifies
#print axioms Screening.Observation.homogeneous_tight
#print axioms Screening.Observation.leaf_unique
#print axioms Screening.Observation.child_separation
#print axioms Screening.Observation.binary_bound
#print axioms Screening.Observation.sparse_bound
#print axioms Screening.Observation.isolation
#print axioms Screening.Observation.identical_iff
#print axioms Screening.Observation.first_optional_budget
#print axioms Screening.Observation.pair_optional_budget
#print axioms Screening.Observation.code_injective
#print axioms Screening.Observation.pop_card
#print axioms Screening.Observation.pop_mass
#print axioms Screening.Observation.out_weight
#print axioms Screening.Observation.out_injective
#print axioms Screening.Observation.containment_limit
#print axioms Screening.Observation.sized_sparse
#print axioms Screening.Observation.containment_lower
#print axioms Screening.Observation.in_population
#print axioms Screening.Observation.equality_read
#print axioms Screening.Observation.guess_length
#print axioms Screening.Observation.guess_size
#print axioms Screening.Observation.guess_unique
#print axioms Screening.Observation.critical_tight
#print axioms Screening.Observation.joint_lower
#print axioms Screening.Observation.joint_scan
#print axioms Screening.Observation.joint_637
#print axioms Screening.Observation.refusal_cap
#print axioms Screening.Observation.fill_cap
#print axioms Screening.Observation.cover_critical
#print axioms Screening.Observation.cover_short
#print axioms Screening.Observation.cover_almost_full
#print axioms Screening.Observation.must_isolate
#print axioms Screening.Observation.charge_distinct

end Screening
