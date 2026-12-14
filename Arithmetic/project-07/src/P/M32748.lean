module
public import P.M48575

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial w387988.w897473

def w359663 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (w286863 ℘) K) (t y : K), w887255 (w005213 ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      w887255 G t y → w027929 G n → ¬ w728699 ℘ f (w029893 n G)

def w067028 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (w286863 ℘) K] (t y : K), w887255 (w005213 ℘) t y → ¬ w030724 (w286863 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      w030724 F K' → w887255 G t' y' → w027929 G n → ¬ w728699 ℘ f (w029893 n G)

def w339242 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (w827966 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (w286863 ℘) K] (t y : K), w887255 (w005213 ℘) t y → w030724 (w286863 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      w030724 F K' → w887255 G t' y' → w027929 G n → w728699 ℘ f (w029893 n G) →
        w236986 F K' = w236986 (w286863 ℘) K

def w362340 : Prop := w359663 → w067028 → w339242 → w165845

end w439130.w843312
