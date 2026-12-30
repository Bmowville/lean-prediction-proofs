import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- All data in this file are finite. Each index labels one observation. -/
namespace PredictionProofs

variable {I : Type*} [Fintype I]

def sumSq (x : I -> Real) : Real := ∑ i, (x i) ^ 2

def cross (x y : I -> Real) : Real := ∑ i, x i * y i

theorem sumSq_nonneg (x : I -> Real) : 0 ≤ sumSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sumSq_zero_iff (x : I -> Real) : sumSq x = 0 ↔ ∀ i, x i = 0 := by
  unfold sumSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sq_eq_zero_iff]

/-- Expand the squared error for a line through the origin. -/
theorem expand_error (x y : I -> Real) (b : Real) :
    sumSq (fun i => y i - b * x i) =
      sumSq y - 2 * b * cross x y + b ^ 2 * sumSq x := by
  unfold sumSq cross
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  ring

/-- Choose slope zero when all the inputs are zero. -/
noncomputable def projection (x y : I -> Real) : Real :=
  if sumSq x = 0 then 0 else cross x y / sumSq x

theorem projection_equation (x y : I -> Real) :
    projection x y * sumSq x = cross x y := by
  unfold projection
  by_cases h : sumSq x = 0
  · have hz := (sumSq_zero_iff x).mp h
    simp [h, cross, hz]
  · rw [if_neg h, div_mul_cancel₀ _ h]

/-- The difference between the two sides of Cauchy-Schwarz is a sum of
squares times a nonnegative number. This works even when every input is zero. -/
theorem cauchy_gap (x y : I -> Real) :
    sumSq x * sumSq y - cross x y ^ 2 =
      sumSq x * sumSq (fun i => y i - projection x y * x i) := by
  rw [expand_error, ← projection_equation x y]
  ring

theorem cauchy_schwarz (x y : I -> Real) :
    cross x y ^ 2 ≤ sumSq x * sumSq y := by
  rw [← sub_nonneg, cauchy_gap]
  exact mul_nonneg (sumSq_nonneg x) (sumSq_nonneg _)

/-- If x is nonzero, equality means y is a multiple of x. -/
theorem cauchy_equality (x y : I -> Real) (hx : 0 < sumSq x) :
    cross x y ^ 2 = sumSq x * sumSq y ↔ ∃ b : Real, ∀ i, y i = b * x i := by
  constructor
  · intro h
    have hz := cauchy_gap x y
    rw [h, sub_self] at hz
    have hr := (mul_eq_zero.mp hz.symm).resolve_left hx.ne'
    exact ⟨projection x y, fun i => sub_eq_zero.mp ((sumSq_zero_iff _).mp hr i)⟩
  · rintro ⟨b, hb⟩
    have hxy : cross x y = b * sumSq x := by
      unfold cross sumSq
      rw [Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun i => by rw [hb i]; ring
    have hy : sumSq y = b ^ 2 * sumSq x := by
      unfold sumSq
      rw [Finset.mul_sum]
      exact Fintype.sum_congr _ _ fun i => by rw [hb i, mul_pow]
    rw [hxy, hy]
    ring

noncomputable def mean (x : I -> Real) : Real := (∑ i, x i) / Fintype.card I

noncomputable def center (x : I -> Real) (i : I) : Real := x i - mean x

noncomputable def spread (x : I -> Real) : Real := sumSq (center x)

theorem spread_zero_iff (x : I -> Real) :
    spread x = 0 ↔ ∀ i, x i = mean x := by
  simp only [spread, sumSq_zero_iff, center, sub_eq_zero]

variable [Nonempty I]

theorem sum_center (x : I -> Real) : ∑ i, center x i = 0 := by
  have hn : (Fintype.card I : Real) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  simp only [center, mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

/-- Adding the same offset to every centered observation increases the
sum of squares by the sample size times the square of that offset. -/
theorem shift_zero_sum (z : I -> Real) (hz : ∑ i, z i = 0) (d : Real) :
    sumSq (fun i => z i + d) = sumSq z + Fintype.card I * d ^ 2 := by
  unfold sumSq
  simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hz, mul_zero, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem constant_loss_gap (x : I -> Real) (a : Real) :
    sumSq (fun i => x i - a) = spread x + Fintype.card I * (mean x - a) ^ 2 := by
  have h : (fun i => x i - a) = (fun i => center x i + (mean x - a)) := by
    funext i
    unfold center
    ring
  rw [h, shift_zero_sum _ (sum_center x)]
  rfl

end PredictionProofs
