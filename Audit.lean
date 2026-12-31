import PredictionProofs

-- This separate report uses print commands on purpose.
set_option linter.hashCommand false

-- Lean prints each public theorem and the axioms it uses.

-- ConfusionMatrix
#print axioms BinaryClassification.count_cells
#print axioms BinaryClassification.count_append
#print axioms BinaryClassification.count_total
#print axioms BinaryClassification.count_correct

-- Convexity
#print axioms PredictionProofs.mix_gap
#print axioms PredictionProofs.loss_convex
#print axioms PredictionProofs.loss_strict

-- Examples
#print axioms PredictionProofs.Examples.flight_fit
#print axioms PredictionProofs.Examples.flight_loss
#print axioms PredictionProofs.Examples.two_best_lines
#print axioms PredictionProofs.Examples.group_example

-- FiniteData
#print axioms PredictionProofs.sumSq_nonneg
#print axioms PredictionProofs.sumSq_zero_iff
#print axioms PredictionProofs.expand_error
#print axioms PredictionProofs.projection_equation
#print axioms PredictionProofs.cauchy_gap
#print axioms PredictionProofs.cauchy_schwarz
#print axioms PredictionProofs.cauchy_equality
#print axioms PredictionProofs.spread_zero_iff
#print axioms PredictionProofs.sum_center
#print axioms PredictionProofs.shift_zero_sum
#print axioms PredictionProofs.constant_loss_gap

-- LeastSquares
#print axioms PredictionProofs.loss_split
#print axioms PredictionProofs.loss_gap
#print axioms PredictionProofs.fitted_best
#print axioms PredictionProofs.best_iff
#print axioms PredictionProofs.unique_fit
#print axioms PredictionProofs.flat_best
#print axioms PredictionProofs.parameters_unique_iff
#print axioms PredictionProofs.prediction_unique

-- Variance
#print axioms PredictionProofs.combined_mean
#print axioms PredictionProofs.pooled_spread
#print axioms PredictionProofs.pooled_spread_eq_iff

-- ReviewBudget
#print axioms BinaryClassification.minimum_misses
#print axioms BinaryClassification.explain_misses
#print axioms BinaryClassification.recover_counts
#print axioms BinaryClassification.civicops_bound
#print axioms BinaryClassification.civicops_gap
