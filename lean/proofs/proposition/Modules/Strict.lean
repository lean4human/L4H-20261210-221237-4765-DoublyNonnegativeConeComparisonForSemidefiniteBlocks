import Forward

open scoped BigOperators

namespace DNN

variable {I : Type*} [Fintype I]

theorem quadratic_sub_half (A B : Mat I) (x : Vec I) (d : ℝ) :
    quadratic (fun i j => A i j - B i j / d) x = quadratic A x - quadratic B x / d := by
  simp only [quadratic, act, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [DecidableEq I]

theorem identity_act (x : Vec I) : act (1 : Mat I) x = x := by
  funext i
  simp [act, Matrix.one_apply, ite_mul]

theorem identity_pairing (A : Mat I) : pairing (1 : Mat I) A = ∑ i, A i i := by
  simp [pairing, Matrix.one_apply, ite_mul]

theorem identity_bd {cone : Vec I → Prop} : BD cone (1 : Mat I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [Matrix.one_apply, eq_comm]
  · intro x
    rw [quadratic, identity_act]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  · intro x hx; simpa only [identity_act] using hx

variable {p r : ℕ} {m : Fin r → ℕ}

/-- The determinant of a two-by-two principal minor in scaled coordinates. -/
private noncomputable def detTest (a b c : Index p m) : Mat (Index p m) :=
  fun i j => symOuter (unitVec a) (unitVec b) i j - outer (unitVec c) (unitVec c) i j / 2

private theorem detTest_symm (a b c : Index p m) : Symmetric (detTest a b c) := by
  intro i j
  unfold detTest
  rw [symOuter_symm _ _ i j]
  unfold outer
  ring

private theorem detTest_quadratic (a b c : Index p m) (x : Vec (Index p m)) :
    quadratic (detTest a b c) x = x a * x b - (x c) ^ 2 / 2 := by
  unfold detTest
  rw [quadratic_sub_half, quadratic_symOuter, quadratic_outer,
    dot_unitVec, dot_unitVec, dot_unitVec, pow_two]

private theorem detTest_trace (a b c : Index p m) (hab : a ≠ b) :
    pairing (1 : Mat (Index p m)) (detTest a b c) = -(1 / 2) := by
  rw [identity_pairing]
  have ha (i : Index p m) : symOuter (unitVec a) (unitVec b) i i = 0 := by
    by_cases hi : i = a
    · subst i; simp [symOuter, unitVec, hab]
    · simp [symOuter, unitVec, hi]
  have hc (i : Index p m) : outer (unitVec c) (unitVec c) i i = unitVec c i := by
    unfold outer unitVec
    split <;> norm_num
  simp only [detTest, ha, hc, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hs : (∑ i : Index p m, unitVec c i) = 1 := by
    unfold unitVec
    rw [Finset.sum_ite_eq']
    simp
  rw [hs]

private theorem lagrange {J : Type*} [Fintype J] (a b : Vec J) :
    (∑ i, a i ^ 2) * (∑ i, b i ^ 2) - (∑ i, a i * b i) ^ 2 =
      (∑ i, ∑ j, (a i * b j - a j * b i) ^ 2) / 2 := by
  have hab : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = ∑ i, ∑ j, a i ^ 2 * b j ^ 2 := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hba : (∑ i, a i ^ 2) * (∑ i, b i ^ 2) = ∑ i, ∑ j, a j ^ 2 * b i ^ 2 :=
    hab.trans Finset.sum_comm
  have hc : (∑ i, a i * b i) ^ 2 = ∑ i, ∑ j, (a i * b i) * (a j * b j) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ = (∑ i, ∑ j, a i ^ 2 * b j ^ 2) + (∑ i, ∑ j, a j ^ 2 * b i ^ 2) -
        2 * ∑ i, ∑ j, (a i * b i) * (a j * b j) := by
      rw [← hab, ← hba, ← hc]; ring
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private noncomputable def minorForm (h : Fin r) (a b i j : Fin (m h)) : Mat (Index p m) :=
  fun s t => outer (entryForm h a i) (entryForm h b j) s t -
    outer (entryForm h a j) (entryForm h b i) s t

private theorem minorForm_quad (h : Fin r) (a b i j : Fin (m h)) (x : Vec (Index p m)) :
    quadratic (minorForm h a b i j) x =
      smat x h a i * smat x h b j - smat x h a j * smat x h b i := by
  have he : minorForm (p:=p) h a b i j = (fun s t =>
      outer (entryForm h a i) (entryForm h b j) s t -
        outer (entryForm h a j) (entryForm h b i) s t / 1) := by
    ext s t; simp [minorForm]
  rw [he, quadratic_sub_half, quadratic_outer, quadratic_outer,
    dot_entryForm, dot_entryForm, dot_entryForm, dot_entryForm, div_one]

private theorem diagonal_jordan (x : Vec (Index p m)) (h : Fin r) (i : Fin (m h)) :
    jordan x (.inr ⟨h, ⟨(i,i), le_rfl⟩⟩) = ∑ k, smat x h i k ^ 2 := by
  change scale i i * (∑ k, smat x h i k * smat x h k i) = _
  rw [show scale i i = 1 by simp [scale], one_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [smat_symm x h k i, pow_two]

/-- On a block square the determinant becomes a sum of squared row minors. -/
private theorem minor_witness (h : Fin r) {a b : Fin (m h)} (hab : a < b) :
    SOS jordan (detTest (p:=p) (.inr ⟨h, ⟨(a,a), le_rfl⟩⟩)
      (.inr ⟨h, ⟨(b,b), le_rfl⟩⟩) (.inr ⟨h, ⟨(a,b), hab.le⟩⟩)) := by
  let e := Fintype.equivFin (Fin (m h) × Fin (m h))
  refine ⟨_, fun t i j => (Real.sqrt 2)⁻¹ * minorForm h a b (e.symm t).1 (e.symm t).2 i j, ?_⟩
  intro x
  rw [detTest_quadratic, diagonal_jordan, diagonal_jordan, ← e.sum_comp]
  have hm : jordan x (.inr ⟨h, ⟨(a,b), hab.le⟩⟩) =
      Real.sqrt 2 * ∑ k, smat x h a k * smat x h b k := by
    change scale a b * (∑ k, smat x h a k * smat x h k b) = _
    rw [show scale a b = Real.sqrt 2 by simp [scale, hab.ne]]
    exact congrArg (Real.sqrt 2 * ·) (Finset.sum_congr rfl fun k _ =>
      congrArg (smat x h a k * ·) (smat_symm x h k b))
  have hroot : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Equiv.symm_apply_apply, quadratic_scale, minorForm_quad, hm, mul_pow, inv_pow,
    hroot, ← Finset.mul_sum]
  have hcancel (z : ℝ) : 2 * z ^ 2 / 2 = z ^ 2 := by ring
  rw [hcancel, lagrange, Fintype.sum_prod_type]
  ring

/-- The identity acts on the cone and pairs negatively with the minor test. -/
theorem strict_if_large_block (h : Fin r) (hm : 1 < m h) :
    ¬ ∀ X : Mat (Index p m), BD Cone X → NN jordan X := by
  intro H
  let a : Fin (m h) := ⟨0, by omega⟩
  let b : Fin (m h) := ⟨1, hm⟩
  have hab : a < b := by
    change (0 : ℕ) < 1
    decide
  have hne : (Sum.inr ⟨h, ⟨(a,a), le_rfl⟩⟩ : Index p m) ≠ .inr ⟨h, ⟨(b,b), le_rfl⟩⟩ := by
    intro he
    let f : Index p m → ℕ := fun i => match i with
      | .inl _ => 0
      | .inr ⟨_,u⟩ => u.1.1.val
    have e := congrArg f he
    change (0 : ℕ) = 1 at e
    omega
  have hNN := H 1 identity_bd
  have hsign := hNN.2 _ (detTest_symm _ _ _) (minor_witness h hab)
  rw [detTest_trace _ _ _ hne] at hsign
  norm_num at hsign

end DNN
