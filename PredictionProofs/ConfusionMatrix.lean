import Lean

namespace BinaryClassification

structure Prediction where
  actual : Bool
  predicted : Bool

structure ConfusionMatrix where
  truePositive : Nat
  falsePositive : Nat
  trueNegative : Nat
  falseNegative : Nat
  deriving Repr

def empty : ConfusionMatrix := ⟨0, 0, 0, 0⟩

def classify (row : Prediction) : ConfusionMatrix :=
  match row.actual, row.predicted with
  | true, true => ⟨1, 0, 0, 0⟩
  | false, true => ⟨0, 1, 0, 0⟩
  | false, false => ⟨0, 0, 1, 0⟩
  | true, false => ⟨0, 0, 0, 1⟩

def combine (left right : ConfusionMatrix) : ConfusionMatrix :=
  { truePositive := left.truePositive + right.truePositive
    falsePositive := left.falsePositive + right.falsePositive
    trueNegative := left.trueNegative + right.trueNegative
    falseNegative := left.falseNegative + right.falseNegative }

def count : List Prediction → ConfusionMatrix
  | [] => empty
  | row :: rest => combine (classify row) (count rest)

def total (matrix : ConfusionMatrix) : Nat :=
  matrix.truePositive + matrix.falsePositive + matrix.trueNegative + matrix.falseNegative

def correct (matrix : ConfusionMatrix) : Nat :=
  matrix.truePositive + matrix.trueNegative

/-- Count one pair of labels directly, without using the matrix. -/
def matchingRows (rows : List Prediction) (actual predicted : Bool) : Nat :=
  (rows.filter fun row => row.actual == actual && row.predicted == predicted).length

/-- Each entry agrees with a separate count of the rows that belong there. -/
theorem count_cells (rows : List Prediction) :
    count rows =
      { truePositive := matchingRows rows true true
        falsePositive := matchingRows rows false true
        trueNegative := matchingRows rows false false
        falseNegative := matchingRows rows true false } := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [count, ih]
    rcases row with ⟨actual, predicted⟩
    cases actual <;> cases predicted <;>
      simp [classify, combine, matchingRows, List.filter_cons, Nat.add_comm]

private theorem combine_empty (matrix : ConfusionMatrix) :
    combine empty matrix = matrix := by
  cases matrix
  simp [combine, empty]

private theorem combine_assoc (first second third : ConfusionMatrix) :
    combine (combine first second) third = combine first (combine second third) := by
  simp [combine, Nat.add_assoc]

/-- Counting in two batches gives the same matrix as counting them together. -/
theorem count_append (left right : List Prediction) :
    count (left ++ right) = combine (count left) (count right) := by
  induction left with
  | nil => simp [count, combine_empty]
  | cons row rest inductionHypothesis =>
    simp [count, inductionHypothesis, combine_assoc]

private theorem total_combine (left right : ConfusionMatrix) :
    total (combine left right) = total left + total right := by
  simp [total, combine] <;> omega

private theorem total_classify (row : Prediction) : total (classify row) = 1 := by
  rcases row with ⟨actual, predicted⟩
  cases actual <;> cases predicted <;> decide

/-- The four counts add up to the number of predictions. -/
theorem count_total (rows : List Prediction) : total (count rows) = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest inductionHypothesis =>
    simp [count, total_combine, total_classify, inductionHypothesis, Nat.add_comm]

private theorem correct_combine (left right : ConfusionMatrix) :
    correct (combine left right) = correct left + correct right := by
  simp [correct, combine] <;> omega

private theorem correct_classify (row : Prediction) :
    correct (classify row) = if row.actual == row.predicted then 1 else 0 := by
  rcases row with ⟨actual, predicted⟩
  cases actual <;> cases predicted <;> decide

/-- True positives and true negatives count exactly the matching labels. -/
theorem count_correct (rows : List Prediction) :
    correct (count rows) = (rows.filter fun row => row.actual == row.predicted).length := by
  induction rows with
  | nil => rfl
  | cons row rest inductionHypothesis =>
    rw [count, correct_combine, correct_classify, inductionHypothesis]
    cases labelsMatch : (row.actual == row.predicted) <;> simp [labelsMatch, Nat.add_comm]

-- Ten made-up flights. Each pair gives the actual result first, then the
-- prediction. True means delayed and false means on time.
def morning : List Prediction :=
  [⟨true, true⟩, ⟨false, false⟩]

def afternoon : List Prediction :=
  [⟨true, true⟩, ⟨false, false⟩, ⟨false, false⟩, ⟨false, false⟩,
   ⟨false, true⟩, ⟨true, false⟩, ⟨true, false⟩, ⟨true, false⟩]

example : count (morning ++ afternoon) = ⟨2, 1, 4, 3⟩ := by rfl

end BinaryClassification

open BinaryClassification

def main : IO Unit := do
  let am := count morning
  let pm := count afternoon
  let day := combine am pm
  IO.println s!"Morning     {correct am} of {total am} correct"
  IO.println s!"Afternoon   {correct pm} of {total pm} correct"
  IO.println s!"Full day    {correct day} of {total day} correct"
  IO.println s!"Delays correctly predicted    {day.truePositive}"
  IO.println s!"False alarms                  {day.falsePositive}"
  IO.println s!"On-time flights called right  {day.trueNegative}"
  IO.println s!"Missed delays                 {day.falseNegative}"
