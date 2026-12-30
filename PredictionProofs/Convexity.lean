import PredictionProofs.LeastSquares

namespace PredictionProofs

variable {I : Type*} [Fintype I]

/-- Move a fraction t of the way from the first value to the second. -/
def mix (t u v : Real) : Real := (1 - t) * u + t * v

/-- The improvement from averaging two lines depends on how far apart
their predictions are. This identity holds for every real t. -/
theorem mix_gap (x y : I -> Real) (a b c d t : Real) :
    mix t (loss x y a b) (loss x y c d) - loss x y (mix t a c) (mix t b d) =
      t * (1 - t) * sumSq (fun i => (a + b * x i) - (c + d * x i)) := by
  unfold mix loss sumSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  ring

theorem loss_convex (x y : I -> Real) (a b c d : Real) {t : Real}
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    loss x y (mix t a c) (mix t b d) ≤ mix t (loss x y a b) (loss x y c d) := by
  rw [← sub_nonneg, mix_gap]
  exact mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sumSq_nonneg _)

/-- Two different lines cannot agree at two different inputs. Thus a proper
blend of those lines has strictly less loss than the blend of their losses. -/
theorem loss_strict (x y : I -> Real) {i j : I} (hx : x i ≠ x j)
    {a b c d t : Real} (hline : (a, b) ≠ (c, d)) (ht : 0 < t) (hu : t < 1) :
    loss x y (mix t a c) (mix t b d) < mix t (loss x y a b) (loss x y c d) := by
  rw [← sub_pos, mix_gap]
  apply mul_pos (mul_pos ht (sub_pos.mpr hu))
  apply lt_of_le_of_ne (sumSq_nonneg _)
  intro hz
  have same := (sumSq_zero_iff _).mp hz.symm
  have eqn : (b - d) * (x i - x j) = 0 := by
    linear_combination same i - same j
  have hbd := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_right (sub_ne_zero.mpr hx))
  have hac := sub_eq_zero.mp (same i)
  rw [hbd] at hac
  exact hline (Prod.ext (add_right_cancel hac) hbd)

end PredictionProofs
