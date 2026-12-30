import Orthant
import Block

open scoped BigOperators

namespace DNN

variable {p r : ℕ} {m : Fin r → ℕ}

private theorem fin_unique {n : ℕ} (hn : n = 1) (i j : Fin n) : i = j := by
  subst n
  exact Subsingleton.elim i j

private theorem sum_unit_block {n : ℕ} (hn : n = 1) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, f j) = f i := by
  rw [Finset.sum_eq_single i]
  · intro j _ h; exact (h (fin_unique hn j i)).elim
  · simp

theorem unit_jordan (hm : ∀ h, m h = 1) :
    (jordan : Vec (Index p m) → Vec (Index p m)) = coordinateSquare := by
  funext x v
  cases v with
  | inl i => rfl
  | inr a =>
    rcases a with ⟨h, ⟨⟨i,j⟩,hij⟩⟩
    have e : j = i := fin_unique (hm h) j i
    subst j
    change scale i i * (∑ k, smat x h i k * smat x h k i) = _
    rw [sum_unit_block (hm h) i, smat_upper _ _ (le_refl i)]
    simp [scale, coordinateSquare, pow_two]

private theorem unit_block_quadratic (x : Vec (Index p m)) (hm : ∀ h, m h = 1)
    (h : Fin r) (i : Fin (m h)) (z : Vec (Fin (m h))) :
    quadratic (smat x h) z = x (.inr ⟨h, ⟨(i,i),le_rfl⟩⟩) * z i ^ 2 := by
  unfold quadratic act
  rw [sum_unit_block (hm h) i, sum_unit_block (hm h) i, smat_upper _ _ (le_refl i)]
  simp [scale]
  ring

theorem unit_cone (hm : ∀ h, m h = 1) :
    (Cone : Vec (Index p m) → Prop) = Orthant := by
  funext x
  apply propext
  constructor
  · intro hx i
    cases i with
    | inl i => exact hx.1 i
    | inr t =>
      rcases t with ⟨h,⟨⟨i,j⟩,hij⟩⟩
      have he : j = i := fin_unique (hm h) j i
      subst j
      simpa [unit_block_quadratic x hm h i] using hx.2 h (fun _ => 1)
  · intro hx
    refine ⟨fun i => hx (.inl i), ?_⟩
    intro h z
    let i : Fin (m h) := ⟨0, by rw [hm]; decide⟩
    rw [unit_block_quadratic x hm h i]
    exact mul_nonneg (hx _) (sq_nonneg _)

/-- When every block has size one, both the cone and its squaring operation
reduce to the orthant case. -/
theorem unit_blocks_reverse (hm : ∀ h, m h = 1) :
    ∀ X : Mat (Index p m), BD Cone X → NN jordan X := by
  rw [unit_jordan hm, unit_cone hm]
  exact fun _ => orthant_bd_nn

end DNN
