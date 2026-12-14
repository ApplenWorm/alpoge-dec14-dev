import P.M91970
import P.M53092
set_option autoImplicit false

open MvPolynomial w341306

namespace w675311

theorem w075485 : w705132 → w341306.w752521 → w329409 := by
  intro lm w015032 k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, w106960, w008801, w124289⟩ := w803503.first fg t
  obtain ⟨δ, hδ⟩ := (w015032 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm.w514618 k E ⟨M, x, x0, w106960, w008801⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (w106960 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.w667821 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s w321856 using fun b => w803503.w312980 (A := Y.w667821 b) (P := fun σ => w902646.w196953 p (Y.w667821 b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, w617143, w020316, -, w209388, w574720⟩ := h b q u
    rw [← w]
    exact w902646.v807956 rfl (w803503.v407508 Y.w501751 Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (w106960 _) (w106960 _))) (fun i => ⟨(w617143 i).1, (w617143 i).2.1⟩) w020316 w209388 (w574720 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.w667821 (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (w106960 _) (w106960 _), fun a u => ?_, (d _).1⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := w124289 a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.w667821 (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := w803503.v642218 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := w321856 b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.w667821 ν.1, a ∈ O) ∧ (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧
      O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, fun j i => ?_, ?_⟩
    · rw [(d ⟨b, σ, u⟩).2]
      split_ifs
      exacts [c _ σ.2, zero_mem _]
    · have dg : (Matrix.of fun j i => D ⟨b, σ, u⟩ j (z ⟨b, σ, u⟩ i) / z ⟨b, σ, u⟩ i) = Matrix.diagonal fun _ => (σ : E) := Matrix.ext fun j i => (d ⟨b, σ, u⟩).2 j i
      rw [dg, Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun _ _ => v

end w675311
