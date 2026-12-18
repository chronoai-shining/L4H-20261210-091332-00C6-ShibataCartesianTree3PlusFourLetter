import Target
import Morphism
import MorphismLong

open CartesianSquareFree

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨encoded ternary, ?_⟩
  intro i h hh
  by_cases hs : h ≤ 11
  · apply encoded_short _ i h hh hs
    intro n he
    apply ternary_square_free 1 (by decide) n
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simpa using he
  · exact encoded_long ternary ternary_square_free i h (by omega)
