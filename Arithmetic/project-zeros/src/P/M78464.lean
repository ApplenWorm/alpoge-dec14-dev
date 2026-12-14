module

public import P.M82919
public import P.M24581
public import P.M56586
public import P.M05633

@[expose] public section

namespace w920300.v335278

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w683106 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : w043154 K)
    (hc : w838591 ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (w258296 (fun g => (ψ g : ℂ)) s) = c.w040367 s := by
  have hS := w133070 (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have w660186 : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, w365565 (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - w326614.w434864 c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (w326614.w149979
      (w326614.w630671 c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [w365565, w845956 ψ c hc v (j + 1) (by omega), w326614.w197188,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [w258296, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr w660186,
    ← w326614.w124654 c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - w326614.w434864 c s P.1))]
  rfl

end w920300.v335278
