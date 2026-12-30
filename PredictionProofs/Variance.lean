import PredictionProofs.FiniteData

namespace PredictionProofs

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Two groups can have different sizes. Each row gets equal weight. -/
theorem combined_mean (x : I -> Real) (y : J -> Real) :
    mean (Sum.elim x y) =
      (Fintype.card I * mean x + Fintype.card J * mean y) /
        ((Fintype.card I : Real) + Fintype.card J) := by
  have hi : (Fintype.card I : Real) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  have hj : (Fintype.card J : Real) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  simp only [mean, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.card_sum,
    Nat.cast_add, mul_div_cancel₀ _ hi, mul_div_cancel₀ _ hj]

private theorem mean_offset (m n u v : Real) (h : 0 < m + n) :
    m * (u - (m * u + n * v) / (m + n)) ^ 2 +
    n * (v - (m * u + n * v) / (m + n)) ^ 2 =
    m * n / (m + n) * (u - v) ^ 2 := by
  field_simp [h.ne']
  ring

/-- The pooled sum of squared deviations includes a term for the difference
between the two group means. Divide by the total size for population variance. -/
theorem pooled_spread (x : I -> Real) (y : J -> Real) :
    spread (Sum.elim x y) = spread x + spread y +
      (Fintype.card I : Real) * Fintype.card J / (Fintype.card I + (Fintype.card J : Real)) *
        (mean x - mean y) ^ 2 := by
  let a := mean (Sum.elim x y)
  have hi : 0 < (Fintype.card I : Real) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hj : 0 < (Fintype.card J : Real) := by exact_mod_cast (Fintype.card_pos (α := J))
  have split : spread (Sum.elim x y) =
      sumSq (fun i => x i - a) + sumSq (fun j => y j - a) := by
    unfold spread sumSq center
    rw [Fintype.sum_sum_type]
    rfl
  rw [split, constant_loss_gap, constant_loss_gap, add_add_add_comm]
  dsimp only [a]
  rw [combined_mean, mean_offset _ _ _ _ (add_pos hi hj)]

/-- Keeping only the within-group totals loses no information about the
pooled spread precisely when the two means are the same. -/
theorem pooled_spread_eq_iff (x : I -> Real) (y : J -> Real) :
    spread (Sum.elim x y) = spread x + spread y ↔ mean x = mean y := by
  have hi : 0 < (Fintype.card I : Real) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hj : 0 < (Fintype.card J : Real) := by exact_mod_cast (Fintype.card_pos (α := J))
  have hw := div_pos (mul_pos hi hj) (add_pos hi hj)
  rw [pooled_spread, add_right_eq_self, mul_eq_zero, or_iff_right hw.ne',
    sq_eq_zero_iff, sub_eq_zero]

end PredictionProofs
