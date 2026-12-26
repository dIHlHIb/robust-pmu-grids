/- Axioms used by the final statements, and concrete checks that they are not empty. -/
import Pmu.Extras
namespace Pmu

/-- the open entries of the table for the six by six grid: 8 for four failures, 10 for five -/
example : IsMinimum 6 4 none 8 ∧ IsMinimum 6 5 none 10 := ⟨six 4, six 5⟩
example : IsMinimum 6 0 none 2 ∧ IsMinimum 6 1 none 4 ∧ IsMinimum 6 2 none 5 ∧
    IsMinimum 6 3 none 7 := ⟨six 0, six 1, six 2, six 3⟩
/-- one device per site: 28 devices for 15 failures, and 16 failures are impossible -/
example : IsMinimum 6 15 (some 1) 28 := six_capped 1 15 (by decide)
example : ¬∃ w : Load 6, Within (some 1) w ∧ Tolerates 16 w := by
  rw [six_feasible]; decide

#print axioms observed_iff_rounds
#print axioms tolerates_iff_exact
#print axioms six
#print axioms six_capped
#print axioms six_feasible
#print axioms five
#print axioms five_capped
#print axioms five_feasible
#print axioms four
#print axioms four_capped
#print axioms four_feasible
#print axioms optimal_order_six
#print axioms optimal_order_five
#print axioms optimal_order_four
#print axioms general_lower
#print axioms general_upper
#print axioms general_feasible
#print axioms general_upper_capped
#print axioms minimum_exists
#print axioms leading_term
#print axioms IsMinimum.unique
#print axioms two
#print axioms three
#print axioms eight_sites
#print axioms ten_sites
#print axioms triple_fails

end Pmu
