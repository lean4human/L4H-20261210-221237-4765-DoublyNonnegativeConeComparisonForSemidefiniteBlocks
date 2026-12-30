import Mathlib

open scoped BigOperators

namespace DNN

variable {I : Type*} [Fintype I]

abbrev Vec (I : Type*) := I → ℝ
abbrev Mat (I : Type*) := Matrix I I ℝ

noncomputable def dot (u v : Vec I) : ℝ := ∑ i, u i * v i
noncomputable def act (A : Mat I) (u : Vec I) : Vec I := fun i => ∑ j, A i j * u j
noncomputable def quadratic (A : Mat I) (u : Vec I) : ℝ := ∑ i, u i * act A u i
noncomputable def pairing (X A : Mat I) : ℝ := ∑ i, ∑ j, X i j * A i j
noncomputable def unitVec [DecidableEq I] (i : I) : Vec I := fun j => if j = i then 1 else 0
noncomputable def outer (u v : Vec I) : Mat I := fun i j => u i * v j
noncomputable def symOuter (u v : Vec I) : Mat I :=
  fun i j => (u i * v j + v i * u j) / 2

def Symmetric (A : Mat I) : Prop := ∀ i j, A i j = A j i

def SOS (sq : Vec I → Vec I) (A : Mat I) : Prop :=
  ∃ (k : ℕ) (Q : Fin k → Mat I), ∀ x, quadratic A (sq x) = ∑ b, (quadratic (Q b) x) ^ 2

def NN (sq : Vec I → Vec I) (X : Mat I) : Prop :=
  Symmetric X ∧ ∀ A, Symmetric A → SOS sq A → 0 ≤ pairing X A

def BD (cone : Vec I → Prop) (X : Mat I) : Prop :=
  Symmetric X ∧ (∀ x, 0 ≤ quadratic X x) ∧ ∀ x, cone x → cone (act X x)

def LinearSquares (sq : Vec I → Vec I) (u : Vec I) : Prop :=
  ∃ (k : ℕ) (v : Fin k → Vec I), ∀ x, dot u (sq x) = ∑ a, (dot (v a) x) ^ 2

theorem dot_sum {J : Type*} [Fintype J] (f : J → Vec I) (x : Vec I) :
    dot (fun i => ∑ j, f j i) x = ∑ j, dot (f j) x := by
  simp only [dot, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_unitVec [DecidableEq I] (i : I) (x : Vec I) : dot (unitVec i) x = x i := by
  simp [dot, unitVec, ite_mul]

theorem quadratic_outer (u v x : Vec I) : quadratic (outer u v) x = dot u x * dot v x := by
  rw [dot, dot, Finset.sum_mul]
  simp only [quadratic, act, outer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadratic_symOuter (u v x : Vec I) : quadratic (symOuter u v) x = dot u x * dot v x := by
  have h : quadratic (symOuter u v) x =
      (quadratic (outer u v) x + quadratic (outer v u) x) / 2 := by
    simp only [quadratic, act, symOuter, outer, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, quadratic_outer, quadratic_outer]
  ring

omit [Fintype I] in
theorem symOuter_symm (u v : Vec I) : Symmetric (symOuter u v) := by
  intro i j; unfold symOuter; ring

theorem pairing_outer (X : Mat I) (u v : Vec I) : pairing X (outer u v) = dot u (act X v) := by
  simp only [pairing, outer, dot, act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pairing_symOuter (X : Mat I) (hX : Symmetric X) (u v : Vec I) :
    pairing X (symOuter u v) = dot u (act X v) := by
  have flip : pairing X (outer v u) = pairing X (outer u v) := by
    unfold pairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hX j i]
    unfold outer
    ring
  have h : pairing X (symOuter u v) = (pairing X (outer u v) + pairing X (outer v u)) / 2 := by
    simp only [pairing, symOuter, outer, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, flip, pairing_outer]
  ring

theorem test_positive {sq : Vec I → Vec I} {X : Mat I} (hX : NN sq X) (u : Vec I)
    {Q : Mat I} (hQ : ∀ x, dot u (sq x) = quadratic Q x) : 0 ≤ quadratic X u := by
  have hS : SOS sq (symOuter u u) := by
    refine ⟨1, fun _ => Q, ?_⟩
    intro x
    rw [quadratic_symOuter, Fin.sum_univ_one, hQ, pow_two]
  have h := hX.2 _ (symOuter_symm u u) hS
  rwa [pairing_symOuter X hX.1] at h

theorem test_bilinear {sq : Vec I → Vec I} {X : Mat I} (hX : NN sq X) {u v : Vec I}
    (hu : LinearSquares sq u) (hv : LinearSquares sq v) : 0 ≤ dot u (act X v) := by
  obtain ⟨k, f, hf⟩ := hu
  obtain ⟨l, g, hg⟩ := hv
  let e := Fintype.equivFin (Fin k × Fin l)
  have hS : SOS sq (symOuter u v) := by
    refine ⟨Fintype.card (Fin k × Fin l), fun i =>
      outer (f (e.symm i).1) (g (e.symm i).2), ?_⟩
    intro x
    rw [quadratic_symOuter, hf, hg, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply, quadratic_outer, Fintype.sum_prod_type, mul_pow,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  exact pairing_symOuter X hX.1 u v ▸ hX.2 _ (symOuter_symm u v) hS

end DNN
