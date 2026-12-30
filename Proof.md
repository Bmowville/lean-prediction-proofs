# When can two best lines disagree?

Consider a line that predicts arrival delay from departure delay. Write the
prediction as `a + b*x`. Here `a` is the intercept and `b` is the slope.
The error for a flight is its actual arrival delay minus the prediction.
We want to minimize the sum of the squared errors over all flights.

## A claim worth checking

"Every nonempty set of observations has exactly one best line."

The problem is the word "one." For the three flights in the
[example](PredictionProofs/Examples.lean), the departure delay is always
10 minutes. Any line that predicts 4 at 10 has the same errors, namely
-2, -2 and 4. Their squares add up to 24.

To see why no other line does better, let p be its prediction at 10.
Its total squared error is

```text
(2 - p)^2 + (2 - p)^2 + (8 - p)^2 = 24 + 3*(p - 4)^2.
```

The smallest value is 24. This fixes p but leaves infinitely many choices
for a and b. For any slope b, the intercept can be set to 4 - 10*b.

## What is true in general

Take a nonempty, finite sample. Call the two means X and Y. Subtract each
mean from its observations to get the centered values u and v.

```text
u[i] = x[i] - X
v[i] = y[i] - Y
S = sum of u[i]^2
C = sum of u[i]*v[i]
```

If S is positive, set the fitted slope B to C/S. If S is zero, every u[i]
is zero, so C is zero as well. In that case choose B = 0. Either way,
B*S = C. The fitted intercept A is Y - B*X.

Write L(a,b) for the total squared error and n for the number of observations.
The [loss_gap proof](PredictionProofs/LeastSquares.lean) establishes

```text
L(a,b) - L(A,B) = S*(b - B)^2 + n*(Y - (a + b*X))^2.
```

To get this identity, write each error as the sum of `v[i] - b*u[i]`
and the same offset `Y - (a + b*X)`. When the squares are added, the
cross term cancels because the centered values each sum to zero.
Expanding the remaining squares and using B*S = C gives the formula.

Both terms on the right are nonnegative. This proves that the fitted line
is a minimum. For another line to tie, both terms must be zero.

- Since n is positive, every best line passes through (X,Y).
- If S is positive, the slope must be B. That fixes the intercept too.
- If S is zero, every observed input is X. All best lines predict Y there,
  even if they disagree everywhere else.

This gives the corrected statement. The best line is unique exactly when
the inputs vary. The fitted values on the sample are always unique.

## What changes when the departure delays vary?

Keep the same arrival delays but use departure delays of 0, 10 and 20.
The means are 10 and 4. Now S = 200 and C = 60, so the fitted slope is
3/10 and the intercept is 1. The predictions are 1, 4 and 7. The errors
are 1, -2 and 1, which give a total squared error of 6.

The theorem `flight_fit` proves that this pair of coefficients is the only
minimum over all real choices of a and b. The theorem `flight_loss` checks
the value 6 separately.
