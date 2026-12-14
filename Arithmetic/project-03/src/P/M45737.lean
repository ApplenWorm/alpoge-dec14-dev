module
public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField MeasureTheory

def w045559 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (φ : w837537 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def w309324 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (φ : w837537 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
              ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : w508860 hM ρ) : F) z = φ k) →
            w304546 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨w944897 hM ρ c / w944897 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                w304546 M τ z₀ c / w304546 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : w837537 hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (w837537 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (w837537 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : w508860 hM ρ) / (t : w508860 hM ρ) :
                      w508860 hM ρ) : F) z = H z) →
              φ t ≠ 0

def w264472 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    w045559 g M hM ∧ w309324 g M hM) → w695167

end w439130.w611278
