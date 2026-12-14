import P.M88889

namespace w439130.w208215
open w439130.w057554

def w691468 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), w030724 ℂ L → w236986 ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ w619517 (w982453 a)

def w454583 : Prop := w040873 → w759762 → w376741.w208598 → w376741.w216856 → w325710 → w691468

end w439130.w208215
