module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module MvPolynomial MeasureTheory

def w500387 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ c : w935068 g M, Differentiable ℂ fun z => w304546 M τ z c

def w313331 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (b : w935068 g M) (z : Fin g → ℂ),
      w304546 M τ z b ≠ 0 → ∃ I : Fin g → w935068 g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def w413991 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (φ : w837537 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) →
            (∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
              ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : w508860 hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, w304546 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨w944897 hM ρ c / w944897 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                w304546 M τ z c / w304546 M τ z b

def w949092 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (r : w508860 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | w304546 M τ z b ≠ 0} ∧
              ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : w508860 hM ρ)) : F) z = H z) → r ∈ w837537 hM ρ b

def w788668 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ →
      ∀ (m : w219925 L (w508860 hM ρ) g) (r : Fin g → w508860 hM ρ),
        ∃ J : w508860 hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.w876779 L (w508860 hM ρ) ∧
          ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : w508860 hM ρ)) : F) z * w248793 hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : w508860 hM ρ)) : F)) z (Pi.single k 1)).det

def w361780 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, w248793 hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def w849798 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : w935068 g M) (I : Fin g → w935068 g M),
            ∃ J ∈ w837537 hM ρ b, w325040 hM ρ b I = J • m.w876779 L (w508860 hM ρ) ∧
              ∀ᵐ z, c * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : w508860 hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
                (Pi.single k 1)).det

def w349646 : Prop :=
  w500387 → w788668 → w361780 → w949092 →
    w849798

def w266229 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∀ b : w935068 g M, ∃ (n : ℕ) (a J : Fin n → w508860 hM ρ)
            (I : Fin n → Fin g → w935068 g M),
            (∀ k, a k ∈ w837537 hM ρ b ∧ J k ∈ w837537 hM ρ b ∧
              w325040 hM ρ b (I k) = J k • m.w876779 L (w508860 hM ρ)) ∧
            ∑ k, a k * J k = 1

def w843472 : Prop :=
  w500387 → w313331 → w413991 → w849798 → w266229

def w523923 : Prop := w266229 → w917187

theorem w855436 (w903666 : w500387) (w016013 : w313331)
    (w228464 : w413991) (w064394 : w949092) (w511750 : w788668)
    (w553999 : w361780) (w758730 : w349646) (w328260 : w843472)
    (w951566 : w523923) : w917187 :=
  w951566 (w328260 w903666 w016013 w228464 (w758730 w903666 w511750 w553999 w064394))

def w944295 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ c : w935068 g M, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ

def w521579 : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def w590119 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (w935068 g M) L),
      Q ∉ w798904 L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q ≠ 0

def w589034 : Prop := w944295 → w521579 → w590119

def w428899 : Prop := w944295 → w590119 → w788668

def w044007 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ p : w935068 g M → ℂ, p ≠ 0 →
      (∀ P ∈ w798904 ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * w304546 M τ z c

def w796956 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : w508860 hM ρ)) : F) z = 0) →
          ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def w995227 : Prop :=
  w277865 → w944295 → w590119 → w044007 →
    w796956 → w413991

def w695167 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (φ : w837537 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) →
            (∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
              ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : w508860 hM ρ)) : F) z = φ k) →
            w304546 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨w944897 hM ρ c / w944897 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                w304546 M τ z₀ c / w304546 M τ z₀ b) →
            ∀ r : w508860 hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : w508860 hM ρ)) : F) z = H z) →
            ∃ s t : w837537 hM ρ b, φ t ≠ 0 ∧ r * t = s

def w010334 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ →
          ∀ (b : w935068 g M) (r : w508860 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | w304546 M τ z b ≠ 0} ∧
              ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : w508860 hM ρ)) : F) z = H z) → r ∈ w837537 hM ρ b

def w797020 : Prop :=
  w944295 → w521579 → w590119 → w413991 →
    w695167 → w010334

def w280485 : Prop :=
  w944295 → w590119 → w788668 → w361780 →
    w010334 → w849798

def w352135 : Prop :=
  w944295 → w590119 → w313331 → w413991 → w849798 →
    w266229

theorem w533337 (w990699 : w277865) (hAn : w944295) (w025539 : w521579)
    (w016013 : w313331) (w330560 : w044007) (w418712 : w796956)
    (w820612 : w695167) (w553999 : w361780)
    (w823719 : w589034) (w901567 : w428899) (w746938 : w995227)
    (w407404 : w797020) (w758730 : w280485)
    (w328260 : w352135) (w951566 : w523923) : w917187 := by
  have w115381 := w823719 hAn w025539
  have w228464 := w746938 w990699 hAn w115381 w330560 w418712
  exact w951566 (w328260 hAn w115381 w016013 w228464 (w758730 hAn w115381 (w901567 hAn w115381) w553999 (w407404 hAn w025539 w115381 w228464 w820612)))

end w439130.w611278
