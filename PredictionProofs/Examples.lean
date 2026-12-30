import PredictionProofs.Convexity
import PredictionProofs.Variance
import Mathlib.Algebra.BigOperators.Fin

namespace PredictionProofs.Examples

-- Three fictional flights. Each delay is in minutes.
def departure (i : Fin 3) : Real := 10 * (i.val : Real)
def arrival (i : Fin 3) : Real := if i.val = 2 then 8 else 2

/-- Fit the line to (0, 2), (10, 2), and (20, 8). The claim covers every
real intercept and slope, including values outside the range of the data. -/
theorem flight_fit (a b : Real) :
    BestFit departure arrival a b ↔ a = 1 ∧ b = 3 / 10 := by
  have hx : 0 < spread departure := by
    norm_num [spread, center, mean, sumSq, Fin.sum_univ_three, departure]
  rw [unique_fit _ _ hx]
  norm_num [intercept, slope, projection, cross, center, mean, sumSq,
    Fin.sum_univ_three, arrival, departure]

theorem flight_loss : loss departure arrival 1 (3 / 10) = 6 := by
  norm_num [loss, sumSq, Fin.sum_univ_three, arrival, departure]

-- If all departures were 10 minutes late, the data could not
-- distinguish a constant prediction of 4 from the line 1 + 0.3 * x.
def sameDeparture (_ : Fin 3) : Real := 10

theorem two_best_lines :
    BestFit sameDeparture arrival 4 0 ∧
    BestFit sameDeparture arrival 1 (3 / 10) ∧
    (4 : Real) + 0 * 20 ≠ 1 + 3 / 10 * 20 := by
  rw [best_iff, best_iff]
  norm_num [spread, center, mean, sumSq, Fin.sum_univ_three, sameDeparture, arrival]

/-- A single reading of 0 and two readings of 9 have no variation within
either group. After pooling the three readings, the mean is 6 and the
population variance is 18. -/
theorem group_example :
    let first := fun _ : Unit => (0 : Real)
    let second := fun _ : Bool => (9 : Real)
    let both := Sum.elim first second
    spread first + spread second = 0 ∧ mean both = 6 ∧
      spread both / Fintype.card (Unit ⊕ Bool) = 18 := by
  dsimp only
  rw [combined_mean, pooled_spread]
  norm_num [spread, sumSq, center, mean, Fintype.sum_bool, Fintype.card_sum]

end PredictionProofs.Examples
