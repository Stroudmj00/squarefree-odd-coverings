import Audit.Statement
import Audit.Upper
import Audit.Deletion
import Audit.Grid
import Audit.Reduction
import Audit.Prepend
import Audit.Signs
import Audit.Comparison
import Audit.TailBound
import Audit.PrimeStep
import Audit.Tail
import Audit.Path
import Audit.Rectangle

/-! Local partial formalization of review-v1. No lower bound is asserted. -/
#print axioms OddCover.example7_counts
#print axioms OddCover.six_attained
#print axioms OddCover.example7_irredundant
#print axioms OddCover.Grid.counts
#print axioms OddCover.Grid.reduce
#print axioms OddCover.PrimeStep.one_prime
#print axioms OddCover.Tail.cubic_gate
#print axioms OddCover.Tail.diagonal_update
#print axioms OddCover.Tail.block_product
#print axioms OddCover.Tail.block_step
#print axioms OddCover.Path.path_bound
#print axioms OddCover.Path.path_total
#print axioms OddCover.Rect.compress
#print axioms OddCover.Rect.anchor_bound
#print axioms OddCover.Low.normalize
#print axioms OddCover.Low.reduce_cover
#print axioms OddCover.Low.project_hit
#print axioms OddCover.Low.projected_later
#print axioms OddCover.Low.projected_cover
#print axioms OddCover.Low.projected_count
#print axioms OddCover.Low.projected_template
#print axioms OddCover.Low.shared_image
#print axioms OddCover.Low.sum_locations
#print axioms OddCover.Low.extend_maximal
#print axioms OddCover.Low.necessary_template
#print axioms OddCover.Low.insert_frontier
#print axioms OddCover.Low.enumerate_frontier
#print axioms OddCover.Low.candidate_maximal
#print axioms OddCover.Low.necessary_candidates
#print axioms OddCover.Anchor.make_window
#print axioms OddCover.Anchor.Window.survives
#print axioms OddCover.Anchor.necessary_windows
#print axioms OddCover.Stride.project_hit
#print axioms OddCover.Stride.restrict_tail
#print axioms OddCover.Stride.restrict_cover
#print axioms OddCover.Anchor.line_budget
#print axioms OddCover.Anchor.dot_budget
#print axioms OddCover.Anchor.suffix_count
#print axioms OddCover.Anchor.Window.cuts
#print axioms OddCover.Anchor.Window.cover
#print axioms OddCover.Anchor.window_price
#print axioms OddCover.Anchor.necessary_obstruction
#print axioms OddCover.Anchor.slice_cover
#print axioms OddCover.Anchor.slice_count
#print axioms OddCover.Anchor.single_price
#print axioms OddCover.Recursion.split_counts
#print axioms OddCover.Recursion.total_extra
#print axioms OddCover.Recursion.prepend_necessary
#print axioms OddCover.Slope.step_diff
#print axioms OddCover.Slope.inc_x
#print axioms OddCover.Recursion.max_shape
#print axioms OddCover.Recursion.fixed_shape
#print axioms OddCover.Recursion.prepend_shape
#print axioms OddCover.Recursion.prepend_law
#print axioms OddCover.Recursion.common_multiple
#print axioms OddCover.Recursion.finite_deficit
#print axioms OddCover.Recursion.finite_schedule
#print axioms OddCover.Recursion.finite_cubic
#print axioms OddCover.Recursion.tail_law
#print axioms OddCover.Recursion.tail_diagonal
#print axioms OddCover.Dyadic.binom_identity
#print axioms OddCover.Dyadic.prime_count
#print axioms OddCover.Dyadic.block_bounds
#print axioms OddCover.Dyadic.tail_bound
#print axioms OddCover.Dyadic.padded_law
#print axioms OddCover.Dyadic.padded_diagonal
#print axioms OddCover.Compare.common_path
#print axioms OddCover.Compare.priced_endpoint
#print axioms OddCover.Compare.majorization
#print axioms OddCover.Recursion.squarefree_product
#print axioms OddCover.Recursion.extend_schedule
#print axioms OddCover.Recursion.flat_schedule
#print axioms OddCover.Recursion.cost_exists
#print axioms OddCover.Recursion.comparison
#print axioms OddCover.Recursion.cost_on_labels
#print axioms OddCover.Fees.fee_convex
#print axioms OddCover.Fees.bill_upper
#print axioms OddCover.Fees.fee_total
#print axioms OddCover.Fees.independent
#print axioms OddCover.Fees.diagonal_midpoint
#print axioms OddCover.Intervals.scaled_mono
#print axioms OddCover.Intervals.directed
#print axioms OddCover.Intervals.enclosure
#print axioms OddCover.Intervals.large_exact
#print axioms OddCover.Intervals.update_valid
#print axioms OddCover.Intervals.high_valid
#print axioms OddCover.Intervals.table_sound
#print axioms OddCover.Intervals.diagonal_box
#print axioms OddCover.Intervals.Tests.short_enclosure
#print axioms OddCover.Intervals.Tests.high_sample
#print axioms OddCover.Intervals.Tests.missing_partner
#print axioms OddCover.Signs.list_check
#print axioms OddCover.Signs.strict
#print axioms OddCover.Signs.exclude
