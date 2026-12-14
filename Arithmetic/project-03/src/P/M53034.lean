import P.M01339
import P.M11249
import P.M04962

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

private theorem w619829 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : w137641 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → w935068 g M) :
    w867325 M f (τ, z) = w938599 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (w304546 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => w304546 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, w938599, ← e, w867325]
  congr 1
  ext s t
  cases t with
  | none => simp [w899672, w457676]
  | some j =>
    have d := ((w093723 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, w899672, w457676, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem w195857 : w630291 := by
  intro g
  refine ⟨w001898 g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((w494803 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold w001898 w493923 w586307
  positivity

theorem w267256 : w719317 := by
  intro g
  obtain ⟨N, hN, h⟩ := w789484 g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← w619829 hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end w595962
