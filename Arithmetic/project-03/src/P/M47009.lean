import P.M01339
import P.M84517
import P.M07088

noncomputable section

namespace w439130.w611278

open Matrix

private theorem w133218 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have w706694 : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [w706694]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem w619829 {g M : ℕ} (I : Option (Fin g) → w935068 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : w137641 τ) :
    w595962.w867325 M I (τ, z) =
      w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have w841431 : (of fun s t : Option (Fin g) =>
      w595962.w899672 M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (w304546 M τ z (I s)) fun j =>
        fderiv ℂ (fun w => w304546 M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [w595962.w899672, w595962.w457676]
    | some j =>
      have hdiff := w250189 g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [w595962.w899672]
      simp only [w595962.w457676, Sum.elim_inr]
      rw [w133218 hdiff j, div_eq_mul_inv]
  unfold w595962.w867325 w938599
  rw [w841431, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem w442915 : w719317 := by
  intro g
  obtain ⟨N, hN, h⟩ := w595962.w789484 g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : w595962.w057356 g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * w595962.w457676 M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * w667951 M τ c)
        (fun c => (t : ℂ) * w304546 M τ z c) := by
    funext r
    cases r <;> simp [w595962.w457676]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, w619829 I z hτ] at key
  exact key

end w439130.w611278
