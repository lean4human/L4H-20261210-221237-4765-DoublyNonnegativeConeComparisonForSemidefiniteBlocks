import Core

open scoped BigOperators MatrixOrder

namespace DNN

abbrev Upper (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
abbrev Index (p : ℕ) {r : ℕ} (m : Fin r → ℕ) := Fin p ⊕ (Σ h : Fin r, Upper (m h))

variable {p r : ℕ} {m : Fin r → ℕ}

noncomputable def scale {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else Real.sqrt 2

theorem scale_ne_zero {n : ℕ} (i j : Fin n) : scale i j ≠ 0 := by
  unfold scale
  split <;> positivity

theorem scale_sq {n : ℕ} (i j : Fin n) : scale i j ^ 2 = if i = j then 1 else 2 := by
  by_cases h : i = j <;> simp [scale, h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

noncomputable def entryIndex (h : Fin r) (i j : Fin (m h)) : Index p m :=
  if hij : i ≤ j then .inr ⟨h, ⟨(i,j), hij⟩⟩
  else .inr ⟨h, ⟨(j,i), le_of_lt (lt_of_not_ge hij)⟩⟩

noncomputable def smat (x : Vec (Index p m)) (h : Fin r) (i j : Fin (m h)) : ℝ :=
  x (entryIndex h i j) / scale i j

noncomputable def jordan (x : Vec (Index p m)) : Vec (Index p m)
  | .inl i => x (.inl i) ^ 2
  | .inr ⟨h, ⟨(i,j), _⟩⟩ => scale i j * ∑ k, smat x h i k * smat x h k j

def Cone (x : Vec (Index p m)) : Prop :=
  (∀ i : Fin p, 0 ≤ x (.inl i)) ∧
    ∀ (h : Fin r) (z : Vec (Fin (m h))), 0 ≤ quadratic (smat x h) z

theorem smat_symm (x : Vec (Index p m)) (h : Fin r) : Symmetric (smat x h) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [smat, entryIndex, scale, hij.le, not_le_of_gt hij, hij.ne, hij.ne.symm]
  · rfl
  · simp [smat, entryIndex, scale, hji.le, not_le_of_gt hji, hji.ne, hji.ne.symm]

theorem smat_upper (x : Vec (Index p m)) (h : Fin r) {i j : Fin (m h)} (hij : i ≤ j) :
    smat x h i j = x (.inr ⟨h, ⟨(i,j),hij⟩⟩) / scale i j := by
  simp [smat, entryIndex, hij]

theorem smat_jordan (x : Vec (Index p m)) (h : Fin r) (i j : Fin (m h)) :
    smat (jordan x) h i j = ∑ k, smat x h i k * smat x h j k := by
  wlog hij : i ≤ j generalizing i j
  · rw [smat_symm (jordan x) h i j, this j i (le_of_lt (lt_of_not_ge hij))]
    simp only [mul_comm]
  rw [smat_upper _ _ hij]
  change (scale i j * ∑ k, smat x h i k * smat x h k j) / scale i j = _
  rw [mul_comm, mul_div_cancel_right₀ _ (scale_ne_zero i j)]
  exact Finset.sum_congr rfl fun k _ => congrArg (smat x h i k * ·) (smat_symm x h k j)

private theorem upper_sum {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f j i = f i j) :
    (∑ u : Upper n, scale u.1.1 u.1.2 ^ 2 * f u.1.1 u.1.2) = ∑ i, ∑ j, f i j := by
  let g : Fin n → Fin n → ℝ := fun i j => if i ≤ j then scale i j ^ 2 * f i j else 0
  have expand : (∑ u : Upper n, scale u.1.1 u.1.2 ^ 2 * f u.1.1 u.1.2) = ∑ i, ∑ j, g i j := by
    rw [← Fintype.sum_prod_type (fun v : Fin n × Fin n => g v.1 v.2)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun v : Fin n × Fin n => v.1 ≤ v.2))
      (by simp) (fun v => scale v.1 v.2 ^ 2 * f v.1 v.2), Finset.sum_filter]
  rw [expand]
  have hsum : ∑ i, ∑ j, (g i j + g j i) = ∑ i, ∑ j, 2 * f i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij.le, not_le_of_gt hij, scale_sq, hij.ne]
    · simp [g, scale_sq]; ring
    · simp [g, hji.le, not_le_of_gt hji, scale_sq, hji.ne, hf]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm (f := fun i j => g j i)] at hsum
  linarith only [hsum]

/-- The off-diagonal weights make the coordinate inner product agree with the
entrywise matrix inner product on each symmetric block. -/
theorem dot_blocks (u x : Vec (Index p m)) :
    dot u x = (∑ i : Fin p, u (.inl i) * x (.inl i)) +
      ∑ h : Fin r, ∑ i : Fin (m h), ∑ j : Fin (m h), smat u h i j * smat x h i j := by
  simp only [dot, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [← upper_sum (fun i j => smat u h i j * smat x h i j)
    (fun i j => by rw [smat_symm u h j i, smat_symm x h j i])]
  apply Finset.sum_congr rfl
  intro ij _
  rw [smat_upper _ _ ij.2, smat_upper _ _ ij.2]
  field_simp [scale_ne_zero]

noncomputable def rankOneBlock (h : Fin r) (z : Vec (Fin (m h))) : Vec (Index p m)
  | .inl _ => 0
  | .inr ⟨k,u⟩ => if e : k = h then scale u.1.1 u.1.2 * z (e ▸ u.1.1) * z (e ▸ u.1.2) else 0

theorem smat_rankOne_same (h : Fin r) (z : Vec (Fin (m h))) (i j : Fin (m h)) :
    smat (rankOneBlock (p:=p) h z) h i j = z i * z j := by
  wlog hij : i ≤ j generalizing i j
  · rw [smat_symm _ h, this j i (le_of_lt (lt_of_not_ge hij)), mul_comm]
  rw [smat_upper _ _ hij]
  simp only [rankOneBlock, dite_true]
  field_simp [scale_ne_zero]

theorem smat_rankOne_other {h k : Fin r} (e : k ≠ h) (z : Vec (Fin (m h))) (i j : Fin (m k)) :
    smat (rankOneBlock (p:=p) h z) k i j = 0 := by
  wlog hij : i ≤ j generalizing i j
  · rw [smat_symm _ k, this j i (le_of_lt (lt_of_not_ge hij))]
  simp [smat_upper _ _ hij, rankOneBlock, e]

theorem dot_rankOne (h : Fin r) (z : Vec (Fin (m h))) (x : Vec (Index p m)) :
    dot (rankOneBlock h z) x = quadratic (smat x h) z := by
  rw [dot_blocks]
  simp only [rankOneBlock, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single h]
  · simp only [smat_rankOne_same, quadratic, act, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro k _ e
    simp [smat_rankOne_other e]
  · simp

theorem rankOne_cone (h : Fin r) (z : Vec (Fin (m h))) : Cone (rankOneBlock (p:=p) h z) := by
  refine ⟨by simp [rankOneBlock], ?_⟩
  intro k w
  by_cases e : k = h
  · subst k
    have ha : smat (rankOneBlock (p:=p) h z) h = outer z z := by
      ext i j; exact smat_rankOne_same h z i j
    rw [ha, quadratic_outer]
    exact mul_self_nonneg _
  · have ha : smat (rankOneBlock (p:=p) h z) k = 0 := by
      ext i j; exact smat_rankOne_other e z i j
    simp [ha, quadratic, act]

theorem coord_cone (i : Fin p) : Cone (unitVec (Sum.inl i : Index p m)) := by
  refine ⟨?_, ?_⟩
  · intro j; unfold unitVec; split <;> norm_num
  · intro h z
    have he : smat (unitVec (Sum.inl i : Index p m)) h = 0 := by
      ext j k
      simp [smat, entryIndex, unitVec]
      split <;> simp
    simp [he, quadratic, act]

end DNN
