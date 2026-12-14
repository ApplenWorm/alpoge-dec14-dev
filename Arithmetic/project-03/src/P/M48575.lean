module
public import P.M97343

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Module Polynomial w387988.w897473

def w887221 (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (w827966 n)) (f : w827966 n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w387988.w897473.w236986 F K = g →
      ∀ (G : F[X][X]) (t y : K), w887255 G t y → w027929 G n → w728699 I f (w029893 n G) →
        ∀ J : ℝ, v319926 G ≤ J →
          (N : ℕ∞) < {O ∈ v566686 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            w351061.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), w887255 G' t' y' ∧ w027929 G' n₀ ∧
            v319926 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def w695584 (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (w827966 n)) (f : w827966 n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w387988.w897473.w236986 F K = g →
      ∀ (G : F[X][X]) (t y : K), w887255 G t y → w027929 G n → w728699 I f (w029893 n G) →
        {O ∈ v566686 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          w351061.ht a ≤ A * (v319926 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def w357732 : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (w827966 n), ℘.IsPrime → ∃ f ∉ ℘, w887221 𝒟 g n₀ n A η ℘ f) → w887221 𝒟 g n₀ n A η ⊥ 1

def w340413 : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (w827966 n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ w695584 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ w695584 𝒟 g n N A ⊥ 1

def w532305 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (w827966 n), ℘.IsPrime → ∃ f ∉ ℘, w887221 𝒟 g n₀ n A η ℘ f

def w965117 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (w827966 n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ w695584 𝒟 g n N A ℘ f

def w165845 : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    w030724 F K → w387988.w897473.w236986 F K = g → w887255 G t y → w027929 G n → ¬ w728699 ℘ f (w029893 n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (w286863 ℘) K) (t y : K), w030724 (w286863 ℘) K ∧
    w387988.w897473.w236986 (w286863 ℘) K = g ∧ w887255 (w005213 ℘) t y

def w199315 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (w286863 ℘) K] (t y : K),
    w030724 (w286863 ℘) K → w387988.w897473.w236986 (w286863 ℘) K = g → w887255 (w005213 ℘) t y →
      ∃ f ∉ ℘, w887221 𝒟 g n₀ n A η ℘ f

def w226305 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (w286863 ℘) K] (t y : K),
    w030724 (w286863 ℘) K → w387988.w897473.w236986 (w286863 ℘) K = g → w887255 (w005213 ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ w695584 𝒟 g n N A ℘ f

def w074059 : Prop := ∀ 𝒟 : Set ℕ, w165845 → w199315 𝒟 → w532305 𝒟

def w195784 : Prop := ∀ 𝒟 : Set ℕ, w165845 → w226305 𝒟 → w965117 𝒟

end w439130.w843312
