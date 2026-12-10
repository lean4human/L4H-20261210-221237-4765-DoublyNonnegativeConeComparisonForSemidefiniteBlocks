import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p r : ℕ) (m : Fin r → ℕ), 0 < r → (∀ h : Fin r, 1 ≤ m h) →
    let I := Fin p ⊕ (Σ h : Fin r, {ij : Fin (m h) × Fin (m h) // ij.1 ≤ ij.2})
    let V := I → ℝ
    let S := Matrix I I ℝ
    let smat (x : V) (h : Fin r) (i j : Fin (m h)) : ℝ :=
      if hij : i ≤ j then
        x (Sum.inr ⟨h, ⟨(i, j), hij⟩⟩) / (if i = j then 1 else Real.sqrt 2)
      else
        x (Sum.inr ⟨h, ⟨(j, i), le_of_lt (lt_of_not_ge hij)⟩⟩) / Real.sqrt 2
    let jordanSquare : V → V := fun x a =>
      match a with
      | Sum.inl i => (x (Sum.inl i)) ^ 2
      | Sum.inr ⟨h, ij⟩ =>
        let i := ij.val.1
        let j := ij.val.2
        (if i = j then 1 else Real.sqrt 2) *
          Finset.univ.sum (fun k : Fin (m h) => smat x h i k * smat x h k j)
    let inK (x : V) : Prop :=
      (∀ i : Fin p, 0 ≤ x (Sum.inl i)) ∧
        ∀ (h : Fin r) (z : Fin (m h) → ℝ),
          0 ≤ Finset.univ.sum (fun i : Fin (m h) =>
            Finset.univ.sum (fun j : Fin (m h) => z i * smat x h i j * z j))
    let symmetric (A : S) : Prop := ∀ i j : I, A i j = A j i
    let act (A : S) (x : V) : V :=
      fun i => Finset.univ.sum (fun j : I => A i j * x j)
    let quadratic (A : S) (x : V) : ℝ :=
      Finset.univ.sum (fun i : I => x i * act A x i)
    let pairing (X A : S) : ℝ :=
      Finset.univ.sum (fun i : I => Finset.univ.sum (fun j : I => X i j * A i j))
    let sosPullback (A : S) : Prop :=
      ∃ (k : ℕ) (Q : Fin k → S), ∀ x : V,
        quadratic A (jordanSquare x) =
          Finset.univ.sum (fun b : Fin k => (quadratic (Q b) x) ^ 2)
    let nn (X : S) : Prop :=
      symmetric X ∧ ∀ A : S, symmetric A → sosPullback A → 0 ≤ pairing X A
    let bd (X : S) : Prop :=
      symmetric X ∧ (∀ x : V, 0 ≤ quadratic X x) ∧ ∀ x : V, inK x → inK (act X x)
    (∀ X : S, nn X → bd X) ∧
      ((∀ X : S, bd X → nn X) ↔ ∀ h : Fin r, m h = 1)
