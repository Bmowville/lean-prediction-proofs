import PredictionProofs.ConfusionMatrix

namespace BinaryClassification

/-- A positive prediction sends a case for review. -/
def reviewed (m : ConfusionMatrix) : Nat := m.truePositive + m.falsePositive

def delayed (m : ConfusionMatrix) : Nat := m.truePositive + m.falseNegative

/-- Even the best ranking cannot catch more delays than there are slots. -/
theorem minimum_misses (m : ConfusionMatrix) (slots : Nat)
    (limited : reviewed m <= slots) :
    delayed m - slots <= m.falseNegative := by
  unfold reviewed at limited
  unfold delayed
  omega

/-- When there are enough delays to fill the queue, each false alarm and
each unused slot accounts for one miss above the lower bound. -/
theorem explain_misses (m : ConfusionMatrix) (slots : Nat)
    (limited : reviewed m <= slots) (busy : slots <= delayed m) :
    m.falseNegative = delayed m - slots + m.falsePositive + (slots - reviewed m) := by
  unfold reviewed at limited
  unfold delayed at busy
  unfold delayed reviewed
  omega

/-- A rate printed to six decimals is within half a millionth of the exact
fraction. Allow either rounding convention at a tie. -/
def withinRounding (hits cases millionths : Nat) : Prop :=
  0 < cases /\
  2000000 * hits <= (2 * millionths + 1) * cases /\
  2 * millionths * cases <= 2000000 * hits + cases

-- CivicOps ML, logistic_no_geography, test split, January through June 2026.
-- The source file and interpretation of each field are linked in the README.
def MatchesReport (m : ConfusionMatrix) : Prop :=
  total m = 136083 /\ delayed m = 26679 /\ reviewed m = 13609 /\
  withinRounding m.truePositive 13609 779043 /\
  withinRounding m.truePositive 26679 397391

-- Check that the reported rates really are consistent with a whole count.
example : MatchesReport (ConfusionMatrix.mk 10602 3007 106397 16077) := by
  unfold MatchesReport total delayed reviewed withinRounding
  decide

/-- The rounded rates and the published totals allow only one table. -/
theorem recover_counts (m : ConfusionMatrix) (report : MatchesReport m) :
    m = ConfusionMatrix.mk 10602 3007 106397 16077 := by
  cases m with
  | mk tp fp tn fn =>
    simp only [MatchesReport, total, delayed, reviewed, withinRounding] at report
    have hits : tp = 10602 := by omega
    have alarms : fp = 3007 := by omega
    have correct : tn = 106397 := by omega
    have missed : fn = 16077 := by omega
    rw [hits, alarms, correct, missed]

/-- This bound covers every ranking with the same review limit, including
one that leaves slots unused. -/
theorem civicops_bound (m : ConfusionMatrix) (cases : delayed m = 26679)
    (limit : reviewed m <= 13609) : 13070 <= m.falseNegative := by
  have lower := minimum_misses m 13609 limit
  rw [cases] at lower
  exact lower

/-- Of the missed delays, 13070 were unavoidable at this budget.
The other 3007 slots went to requests closed within a week. -/
theorem civicops_gap (m : ConfusionMatrix) (report : MatchesReport m) :
    m.falseNegative - 13070 = 3007 := by
  rw [recover_counts m report]
  decide

end BinaryClassification
