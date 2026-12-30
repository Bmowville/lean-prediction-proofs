import PredictionProofs.FiniteData

namespace PredictionProofs

variable {I : Type*} [Fintype I]

/-- Squared errors for the line with intercept a and slope b. -/
def loss (x y : I -> Real) (a b : Real) : Real :=
  sumSq (fun i => y i - (a + b * x i))

noncomputable def slope (x y : I -> Real) : Real :=
  projection (center x) (center y)

noncomputable def intercept (x y : I -> Real) : Real :=
  mean y - slope x y * mean x

/-- A line is a best fit if every other line has at least as much error. -/
def BestFit (x y : I -> Real) (a b : Real) : Prop :=
  ∀ c d : Real, loss x y a b ≤ loss x y c d

variable [Nonempty I]

/-- Centering separates the error in the slope from the error at the mean. -/
theorem loss_split (x y : I -> Real) (a b : Real) :
    loss x y a b =
      (spread y - 2 * b * cross (center x) (center y) + b ^ 2 * spread x) +
      Fintype.card I * (mean y - (a + b * mean x)) ^ 2 := by
  let z := fun i => center y i - b * center x i
  have hz : ∑ i, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_center, mul_zero, sub_zero]
  have h : (fun i => y i - (a + b * x i)) =
      (fun i => z i + (mean y - (a + b * mean x))) := by
    funext i
    simp only [z, center]
    ring
  unfold loss
  rw [h, shift_zero_sum z hz]
  dsimp only [z]
  rw [expand_error]
  rfl

/-- Exact extra error from using any proposed line instead of the fitted line.
Both terms on the right are nonnegative, even with constant input data. -/
theorem loss_gap (x y : I -> Real) (a b : Real) :
    loss x y a b - loss x y (intercept x y) (slope x y) =
      spread x * (b - slope x y) ^ 2 +
      Fintype.card I * (mean y - (a + b * mean x)) ^ 2 := by
  have normal : slope x y * spread x = cross (center x) (center y) :=
    projection_equation _ _
  rw [loss_split, loss_split, ← normal]
  unfold intercept
  ring

theorem fitted_best (x y : I -> Real) :
    BestFit x y (intercept x y) (slope x y) := by
  intro a b
  rw [← sub_nonneg, loss_gap]
  exact add_nonneg (mul_nonneg (sumSq_nonneg _) (sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- All best fits pass through the point of means. The slope is fixed
exactly when the inputs have positive spread. -/
theorem best_iff (x y : I -> Real) (a b : Real) :
    BestFit x y a b ↔
    (spread x = 0 ∨ b = slope x y) ∧ a + b * mean x = mean y := by
  have hn : 0 < (Fintype.card I : Real) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hs : 0 ≤ spread x := sumSq_nonneg _
  constructor
  · intro h
    have hgap := loss_gap x y a b
    rw [le_antisymm (h _ _) (fitted_best x y a b), sub_self] at hgap
    have hl := mul_nonneg hs (sq_nonneg (b - slope x y))
    have hr := mul_nonneg hn.le (sq_nonneg (mean y - (a + b * mean x)))
    have hleft : spread x * (b - slope x y) ^ 2 = 0 := by linarith only [hl, hr, hgap]
    have hright : (Fintype.card I : Real) * (mean y - (a + b * mean x)) ^ 2 = 0 := by
      linarith only [hl, hr, hgap]
    rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hleft
    have hp := (mul_eq_zero.mp hright).resolve_left hn.ne'
    exact ⟨hleft, (sub_eq_zero.mp (sq_eq_zero_iff.mp hp)).symm⟩
  · rintro ⟨hslope, hmean⟩ c d
    have heq : loss x y a b = loss x y (intercept x y) (slope x y) := by
      rw [← sub_eq_zero, loss_gap, hmean, sub_self]
      rcases hslope with hz | hb
      · rw [hz]
        ring
      · rw [hb]
        ring
    rw [heq]
    exact fitted_best x y c d

theorem unique_fit (x y : I -> Real) (hx : 0 < spread x) (a b : Real) :
    BestFit x y a b ↔ a = intercept x y ∧ b = slope x y := by
  rw [best_iff, or_iff_right hx.ne']
  constructor
  · rintro ⟨hb, hm⟩
    rw [hb] at hm
    exact ⟨eq_sub_of_add_eq hm, hb⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, sub_add_cancel _ _⟩

/-- With constant inputs, any slope can be used if the intercept compensates. -/
theorem flat_best (x y : I -> Real) (hx : spread x = 0) (b : Real) :
    BestFit x y (mean y - b * mean x) b :=
  (best_iff x y _ _).mpr ⟨Or.inl hx, sub_add_cancel _ _⟩

/-- Having some variation in the inputs is both necessary and sufficient
for the fitted intercept and slope to be unique. -/
theorem parameters_unique_iff (x y : I -> Real) :
    (∀ a b c d : Real, BestFit x y a b -> BestFit x y c d -> (a, b) = (c, d)) ↔
      0 < spread x := by
  constructor
  · intro unique
    have hs : 0 ≤ spread x := sumSq_nonneg _
    apply lt_of_le_of_ne hs
    intro hz
    -- Slopes zero and one both work when every input is the same.
    have eqn := unique _ _ _ _ (flat_best x y hz.symm 0) (flat_best x y hz.symm 1)
    exact zero_ne_one (congrArg Prod.snd eqn : (0 : Real) = 1)
  · intro hx a b c d h k
    obtain ⟨rfl, rfl⟩ := (unique_fit x y hx _ _).mp h
    obtain ⟨rfl, rfl⟩ := (unique_fit x y hx _ _).mp k
    rfl

/-- Even when two best lines have different slopes, they make identical
predictions at each observed input. -/
theorem prediction_unique (x y : I -> Real) {a b c d : Real}
    (h : BestFit x y a b) (k : BestFit x y c d) (i : I) :
    a + b * x i = c + d * x i := by
  by_cases hx : spread x = 0
  · rw [(spread_zero_iff x).mp hx i, ((best_iff _ _ _ _).mp h).2,
      ((best_iff _ _ _ _).mp k).2]
  · have hp := lt_of_le_of_ne (sumSq_nonneg (center x)) (Ne.symm hx)
    have eqn := (parameters_unique_iff x y).mpr hp _ _ _ _ h k
    cases eqn
    rfl

end PredictionProofs
