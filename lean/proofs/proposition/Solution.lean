-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open Filter Topology

theorem wishpool_solution : wishpool_target_prop := by
  intro S hOdd hgcd
  first
  | exact D5.S3.Combinatorics.Games.CapitelliSommaParityLimits.parityLimits_and_rational_prefix
      hOdd hgcd
  | with_unfolding_all
      exact D5.S3.Combinatorics.Games.CapitelliSommaParityLimits.parityLimits_and_rational_prefix
        hOdd hgcd
