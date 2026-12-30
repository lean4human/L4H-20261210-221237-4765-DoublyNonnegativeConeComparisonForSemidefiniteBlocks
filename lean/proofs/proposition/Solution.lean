import Target
import Forward
import Strict
import UnitBlocks

open scoped BigOperators

/-- Identify the frozen coordinate model with the helpers and combine the
forward inclusion, the scalar-block equality and the strictness witness. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro p r m _ hm I V S smat jordanSquare inK symmetric act quadratic pairing sosPullback nn bd
  have smat_eq : smat = (DNN.smat : DNN.Vec (DNN.Index p m) →
      (h : Fin r) → DNN.Mat (Fin (m h))) := by
    funext x h i j
    by_cases hij : i ≤ j
    · simp [smat, DNN.smat, DNN.entryIndex, DNN.scale, hij]
    · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
      simp [smat, DNN.smat, DNN.entryIndex, DNN.scale, hij, hne]
  have jordan_eq : jordanSquare = (DNN.jordan : DNN.Vec (DNN.Index p m) → _) := by
    funext x i
    cases i with
    | inl i => rfl
    | inr z =>
      rcases z with ⟨h,⟨⟨a,b⟩,hab⟩⟩
      simp [jordanSquare, DNN.jordan, DNN.scale, smat_eq]
  have cone_eq : inK = (DNN.Cone : DNN.Vec (DNN.Index p m) → Prop) := by
    funext x
    simp only [inK, DNN.Cone, DNN.quadratic, DNN.act, smat_eq, Finset.mul_sum, mul_assoc]
  have nn_eq : nn = (DNN.NN DNN.jordan : DNN.Mat (DNN.Index p m) → Prop) := by
    funext X
    simp only [nn, DNN.NN, sosPullback, DNN.SOS, jordan_eq]
    rfl
  have bd_eq : bd = (DNN.BD DNN.Cone : DNN.Mat (DNN.Index p m) → Prop) := by
    funext X
    simp only [bd, DNN.BD, cone_eq]
    rfl
  rw [nn_eq, bd_eq]
  refine ⟨fun _ h => DNN.blocks_nn_bd h, ?_⟩
  constructor
  · intro H h
    by_contra he
    have hh : 1 < m h := by have hn := hm h; omega
    exact DNN.strict_if_large_block (p:=p) h hh H
  · exact DNN.unit_blocks_reverse
