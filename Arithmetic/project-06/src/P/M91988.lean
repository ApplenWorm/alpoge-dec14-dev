module
public import P.M43492
public import P.M78418
public import P.M97309

@[expose] public section

namespace w439130.v875870

open w098820 in
theorem w855691 : w098820 := by
  intro hden w592256 k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    w485335 hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, w190203, w277753⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : w738815 k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using w277753 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, w738815 k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using w277753 (Sum.inl i)
  have w744670 : ∀ a, w738815 k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using w277753 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => w190203 (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have w920755 : ∀ j a, w738815 k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    w759254 hq hqb (w744670 a) (hfb j)
  choose Q w382668 w902579 using fun j a => w592256 k K n (c * (e + 1)) τ _ hτ.1 (w920755 j a)
  have hN := w443019 β (pow_ne_zero (e + 1) hs0) hf Q w382668 w902579
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end w439130.v875870
