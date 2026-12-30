import Block

open scoped BigOperators MatrixOrder

namespace DNN

variable {p r : ℕ} {m : Fin r → ℕ}

noncomputable def entryForm (h : Fin r) (i j : Fin (m h)) : Vec (Index p m) :=
  fun t => unitVec (entryIndex h i j) t / scale i j

theorem dot_entryForm (h : Fin r) (i j : Fin (m h)) (x : Vec (Index p m)) :
    dot (entryForm h i j) x = smat x h i j := by
  calc
    _ = dot (unitVec (entryIndex h i j)) x / scale i j := by
      simp only [dot, entryForm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [dot_unitVec]; rfl

theorem dot_jordan (u x : Vec (Index p m)) :
    dot u (jordan x) = (∑ i : Fin p, u (.inl i) * (x (.inl i)) ^ 2) +
      ∑ h : Fin r, ∑ k : Fin (m h), quadratic (smat u h) (fun i => smat x h i k) := by
  rw [dot_blocks]
  change (∑ i : Fin p, u (.inl i) * (x (.inl i)) ^ 2) + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  simp only [smat_jordan, Finset.mul_sum, quadratic, act]
  calc
    _ = ∑ i : Fin (m h), ∑ k : Fin (m h), ∑ j : Fin (m h),
        smat u h i j * (smat x h i k * smat x h j k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k : Fin (m h), ∑ i : Fin (m h), ∑ j : Fin (m h),
        smat u h i j * (smat x h i k * smat x h j k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem quadratic_sum {I J : Type*} [Fintype I] [Fintype J]
    (f : J → Mat I) (x : Vec I) :
    quadratic (fun i j => ∑ a, f a i j) x = ∑ a, quadratic (f a) x := by
  simp only [quadratic, act, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ a, ∑ j, x i * (f a i j * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem quadratic_scale {I : Type*} [Fintype I] (c : ℝ) (A : Mat I) (x : Vec I) :
    quadratic (fun i j => c * A i j) x = c * quadratic A x := by
  simp only [quadratic, act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private abbrev Products (p : ℕ) {r : ℕ} (m : Fin r → ℕ) :=
  Fin p ⊕ (Σ h : Fin r, Fin (m h) × Fin (m h) × Fin (m h))

private noncomputable def productMatrix (u : Vec (Index p m)) : Products p m → Mat (Index p m)
  | .inl i => fun s t => u (.inl i) * outer (unitVec (Sum.inl i)) (unitVec (Sum.inl i)) s t
  | .inr ⟨h,(k,i,j)⟩ => fun s t => smat u h i j * outer (entryForm h i k) (entryForm h j k) s t

theorem jordan_quadratic (u : Vec (Index p m)) :
    ∃ Q : Mat (Index p m), ∀ x, dot u (jordan x) = quadratic Q x := by
  refine ⟨fun i j => ∑ a, productMatrix u a i j, ?_⟩
  intro x
  rw [quadratic_sum, dot_jordan]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, productMatrix,
    quadratic_scale, quadratic_outer, dot_unitVec, dot_entryForm, pow_two]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  simp only [quadratic, act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem factor_psd {J : Type*} [Fintype J] [DecidableEq J] (A : Mat J)
    (hs : Symmetric A) (hp : ∀ z, 0 ≤ quadratic A z) :
    ∃ B : Mat J, ∀ i j, A i j = ∑ a, B a i * B a j := by
  have hA : A.PosSemidef := .of_dotProduct_mulVec_nonneg
    (.ext fun i j => by simpa using hs j i) (by
      intro x
      simpa [quadratic, act, dotProduct, Matrix.mulVec] using hp x)
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨B, ?_⟩
  intro i j
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp

private theorem quadratic_factor {J : Type*} [Fintype J] (A B : Mat J)
    (hB : ∀ i j, A i j = ∑ a, B a i * B a j) (z : Vec J) :
    quadratic A z = ∑ a, (∑ i, B a i * z i) ^ 2 := by
  simp only [quadratic, act, hB, Finset.mul_sum, Finset.sum_mul, pow_two]
  calc
    _ = ∑ i, ∑ a, ∑ j, z i * (B a i * B a j * z j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, z i * (B a i * B a j * z j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private abbrev Squares (p : ℕ) {r : ℕ} (m : Fin r → ℕ) :=
  Fin p ⊕ (Σ h : Fin r, Fin (m h) × Fin (m h))

private noncomputable def squareForms (u : Vec (Index p m)) (B : ∀ h : Fin r, Mat (Fin (m h))) :
    Squares p m → Vec (Index p m)
  | .inl i => fun t => Real.sqrt (u (.inl i)) * unitVec (Sum.inl i) t
  | .inr ⟨h,(k,a)⟩ => fun t => ∑ i, B h a i * entryForm h i k t

/-- Pairing a point in the product cone with a Jordan square is a sum of
linear squares, using a positive semidefinite factorization in each block. -/
theorem cone_linearSquares {u : Vec (Index p m)} (hu : Cone u) : LinearSquares jordan u := by
  have hf (h : Fin r) : ∃ B : Mat (Fin (m h)), ∀ i j,
      smat u h i j = ∑ a, B a i * B a j := factor_psd _ (smat_symm u h) (hu.2 h)
  choose B hB using hf
  let e := Fintype.equivFin (Squares p m)
  refine ⟨_, fun a => squareForms u B (e.symm a), ?_⟩
  intro x
  rw [← e.sum_comp, dot_jordan]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
    squareForms, quadratic_factor _ _ (hB _)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hs : dot (fun t => Real.sqrt (u (.inl i)) * unitVec (Sum.inl i) t) x =
        Real.sqrt (u (.inl i)) * x (.inl i) := by
      rw [← dot_unitVec (Sum.inl i) x]
      simp only [dot, Finset.mul_sum, mul_assoc]
    rw [hs, mul_pow, Real.sq_sqrt (hu.1 i)]
  · apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    simp only [dot_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← dot_entryForm h i k x]
    simp only [dot, Finset.mul_sum, mul_assoc]

/-- The bilinear tests recover the orthant entries and every rank-one test
of the output semidefinite blocks. -/
theorem blocks_nn_bd {X : Mat (Index p m)} (hX : NN jordan X) : BD Cone X := by
  refine ⟨hX.1, ?_, ?_⟩
  · intro u
    obtain ⟨Q,hQ⟩ := jordan_quadratic u
    exact test_positive hX u hQ
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro i
      rw [← dot_unitVec (Sum.inl i : Index p m) (act X x)]
      exact test_bilinear hX (cone_linearSquares (coord_cone i)) (cone_linearSquares hx)
    · intro h z
      rw [← dot_rankOne]
      exact test_bilinear hX (cone_linearSquares (rankOne_cone h z)) (cone_linearSquares hx)

end DNN
