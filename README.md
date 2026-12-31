# When is a least squares line unique?

[![Lean proofs](https://github.com/Bmowville/lean-prediction-proofs/actions/workflows/proofs.yml/badge.svg?branch=main)](https://github.com/Bmowville/lean-prediction-proofs/actions/workflows/proofs.yml)

Suppose three flights all left 10 minutes late. They arrived 2, 2 and 8 minutes
late. The best single prediction for those flights is 4 minutes. Two different
lines make that prediction.

| Departure delay | Always predict 4 | Predict 1 + 0.3 times the departure delay |
| ---: | ---: | ---: |
| 10 minutes | 4 minutes | 4 minutes |
| 20 minutes | 4 minutes | 7 minutes |

The first row is the only departure delay in this sample. The second is a
hypothetical case. Both lines minimize the sum of squared errors on the sample.
They disagree about a flight that leaves 20 minutes late.

[The worked examples](PredictionProofs/Examples.lean) check both claims in
Lean 4 with Mathlib. All flight data here are fictional.

## The main result

For any nonempty finite sample of real numbers, a least squares line with an
intercept has a unique slope and intercept exactly when the inputs vary.
All best lines agree at every observed input, even when more than one slope works.

In [LeastSquares.lean](PredictionProofs/LeastSquares.lean), see
`parameters_unique_iff` and `prediction_unique`.
[The proof in plain English](Proof.md) explains the argument and the
assumption that makes the difference.

## Other results

| File | What the proofs establish |
| --- | --- |
| [Finite data](PredictionProofs/FiniteData.lean) | The Cauchy-Schwarz inequality for finite sums, when equality holds for a nonzero first vector, and the extra error from shifting away from the mean. |
| [Convexity](PredictionProofs/Convexity.lean) | The exact difference between the loss of a blend of two lines and the same blend of their losses. With two distinct inputs, the inequality is strict for distinct lines and a blend strictly between them. |
| [Variance](PredictionProofs/Variance.lean) | How to combine two groups of any positive sizes, accounting for the difference between their means. |
| [Confusion matrix](PredictionProofs/ConfusionMatrix.lean) | Each count agrees with checking the rows individually. Counting in batches gives the same answer as counting all rows together. |
| [Examples](PredictionProofs/Examples.lean) | An exact line fit, a counterexample to unconditional uniqueness, and a variance calculation for two groups of different sizes. |

## Check the proofs

Use Lean 4.8.0 and Mathlib v4.8.0. The toolchain and package versions are pinned
in this folder. With Git and [elan](https://lean-lang.org/install/) installed,
run the following commands from the project root. The first command downloads
precompiled dependencies and may take several minutes.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run PredictionProofs/ConfusionMatrix.lean
```

The build treats warnings as errors. [Audit.lean](Audit.lean) lists the axioms
used by the public theorems. The only ones expected are `propext`,
`Classical.choice` and `Quot.sound`. The last command prints the counts for
a separate ten-flight example.

## What the proofs cover

Lean checked these proofs using Mathlib. They cover finite data and exact
arithmetic. They give no guarantee about future flights or rounding errors
in a numerical library.
