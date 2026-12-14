module
public import P.M49927
public import P.M51198

@[expose] public section
namespace w387988

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem w357599 (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def w169644 (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← w357599, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← w357599, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem w416726 (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    w169644 p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem w169726 {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (w169644 p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (w169644 p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : w169644 p g 0 = 0 := by simp [w416726]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (w169644 p g).injective (h.trans h0.symm)⟩

theorem w655936 (hW : w341627) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    w437322 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (w437322 k p l τ) := by
  obtain ⟨e, he⟩ := w171317 l hl g
  change _ = rename (Option.map (w169644 p g)) _
  simp only [w437322]
  rw [map_sub (rename (R := ℂ) (Option.map (w169644 p g))),
    map_mul (rename (R := ℂ) (Option.map (w169644 p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (w169644 p g))), rename_X, Option.map_none, map_sum,
      ← w169726 p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (w169644 p g))), rename_X, rename_C, Option.map_some,
      w416726]
    congr 2
    rw [w734798 hl.pos hγ, Matrix.mulVec_mulVec, ← w357599, hγ,
      w357599, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (w169644 p g))), rename_X, Option.map_none,
        map_sum, ← w169726 p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (w169644 p g))), rename_X, rename_C,
        Option.map_some, w416726]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (w169644 p g))),
        map_pow (rename (R := ℂ) (Option.map (w169644 p g))), rename_X,
        Option.map_none, map_sum, ← w169726 p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (w169644 p g))),
        map_pow (rename (R := ℂ) (Option.map (w169644 p g))), rename_X,
        rename_C, Option.map_some, w416726, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end w387988
