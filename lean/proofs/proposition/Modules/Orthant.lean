import Core

open scoped BigOperators

namespace DNN

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def coordinateSquare (x : Vec I) : Vec I := fun i => x i ^ 2

def Orthant (x : Vec I) : Prop := ∀ i, 0 ≤ x i

theorem act_unitVec (A : Mat I) (i j : I) : act A (unitVec j) i = A i j := by
  simp [act, unitVec, mul_ite]

theorem quadratic_unitVec (A : Mat I) (i : I) : quadratic A (unitVec i) = A i i := by
  simp [quadratic, act_unitVec, unitVec, ite_mul]

theorem twoCoordinate (A : Mat I) (i j : I) (a b : ℝ) :
    quadratic A (fun t => a * unitVec i t + b * unitVec j t) =
      a ^ 2 * A i i + b ^ 2 * A j j + a * b * (A i j + A j i) := by
  have hx (t : I) :
      act A (fun s => a * unitVec i s + b * unitVec j s) t = a * A t i + b * A t j := by
    simp only [act, mul_add, Finset.sum_add_distrib]
    simp [unitVec, mul_ite]
    ring
  simp only [quadratic, hx, add_mul, mul_add, Finset.sum_add_distrib]
  simp [unitVec, mul_ite, ite_mul]
  ring

omit [Fintype I] in
theorem square_unitVec (i : I) : coordinateSquare (unitVec i) = unitVec i := by
  ext x
  by_cases h : x = i <;> simp [coordinateSquare, unitVec, h]

omit [Fintype I] in
theorem square_twoCoordinate (i j : I) (hij : i ≠ j) (b : ℝ) (hb : b ^ 2 = 1) :
    coordinateSquare (fun t => 1 * unitVec i t + b * unitVec j t) =
      (fun t => 1 * unitVec i t + 1 * unitVec j t) := by
  ext t
  by_cases ht : t = i
  · subst t; simp [coordinateSquare, unitVec, hij]
  · by_cases hu : t = j
    · subst t; simp [coordinateSquare, unitVec, hij.symm, hb]
    · simp [coordinateSquare, unitVec, ht, hu]

/-- Evaluations at a coordinate vector and at sums and differences of two
coordinate vectors recover the diagonal and mixed coefficients. -/
theorem sos_orthant_coefficients {A : Mat I} (hA : Symmetric A) {k : ℕ} {Q : Fin k → Mat I}
    (hQ : ∀ x, quadratic A (coordinateSquare x) = ∑ b, (quadratic (Q b) x) ^ 2) :
    (∀ i, A i i = ∑ b, (Q b i i) ^ 2) ∧
    ∀ i j, i ≠ j → A i j = ∑ b,
      (Q b i i * Q b j j + (Q b i j + Q b j i) ^ 2 / 2) := by
  have diag (i : I) : A i i = ∑ b, (Q b i i) ^ 2 := by
    simpa only [square_unitVec, quadratic_unitVec] using hQ (unitVec i)
  refine ⟨diag, ?_⟩
  intro i j hij
  have plus : A i i + A j j + (A i j + A i j) =
      ∑ b, (Q b i i + Q b j j + (Q b i j + Q b j i)) ^ 2 := by
    have h := hQ (fun t => 1 * unitVec i t + 1 * unitVec j t)
    rw [square_twoCoordinate i j hij 1 (by norm_num), twoCoordinate] at h
    simp_rw [twoCoordinate] at h
    simpa [hA j i] using h
  have minus : A i i + A j j + (A i j + A i j) =
      ∑ b, (Q b i i + Q b j j - (Q b i j + Q b j i)) ^ 2 := by
    have h := hQ (fun t => 1 * unitVec i t + (-1) * unitVec j t)
    rw [square_twoCoordinate i j hij (-1) (by norm_num), twoCoordinate] at h
    simp_rw [twoCoordinate] at h
    simpa [hA j i, sub_eq_add_neg, add_comm] using h
  have hs :
      (∑ b : Fin k, (Q b i i + Q b j j + (Q b i j + Q b j i)) ^ 2) +
        (∑ b : Fin k, (Q b i i + Q b j j - (Q b i j + Q b j i)) ^ 2) =
      2 * (∑ b : Fin k, (Q b i i) ^ 2) + 2 * (∑ b : Fin k, (Q b j j) ^ 2) +
        4 * ∑ b : Fin k, (Q b i i * Q b j j + (Q b i j + Q b j i) ^ 2 / 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [← diag i, ← diag j] at hs
  linarith only [plus, minus, hs]

theorem orthant_bd_nn {X : Mat I} (hX : BD Orthant X) : NN coordinateSquare X := by
  refine ⟨hX.1, ?_⟩
  intro A hA ⟨k,Q,hQ⟩
  let d (b : Fin k) : Vec I := fun i => Q b i i
  have Xnonneg (i j : I) : 0 ≤ X i j := by
    have h := hX.2.2 (unitVec j) (by intro t; simp [unitVec]; positivity) i
    simpa only [act_unitVec] using h
  obtain ⟨diagonal,offDiagonal⟩ := sos_orthant_coefficients hA hQ
  have excess (i j : I) : 0 ≤ A i j - ∑ b, d b i * d b j := by
    by_cases h : i = j
    · subst j
      simp [diagonal, d, pow_two]
    · rw [offDiagonal i j h]
      simp only [Finset.sum_add_distrib, d, add_sub_cancel_left]
      positivity
  have hpart : 0 ≤ ∑ i, ∑ j, X i j * (A i j - ∑ b, d b i * d b j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (Xnonneg i j) (excess i j)
  have hdiag : 0 ≤ ∑ b, pairing X (outer (d b) (d b)) := by
    apply Finset.sum_nonneg
    intro b _
    rw [pairing_outer]
    exact hX.2.1 _
  have hidentity : (∑ i, ∑ j, X i j * (∑ b, d b i * d b j)) =
       ∑ b, pairing X (outer (d b) (d b)) := by
    unfold pairing
    simp only [outer, Finset.mul_sum]
    calc
      _ = ∑ i, ∑ b, ∑ j, X i j * (d b i * d b j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [mul_sub, Finset.sum_sub_distrib, hidentity] at hpart
  change 0 ≤ pairing X A - ∑ b, pairing X (outer (d b) (d b)) at hpart
  linarith only [hpart, hdiag]

end DNN
