module
public import P.M52733

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Module Polynomial w387988.w897473

def w383773 : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), w387988.w897473.w887255 G t y → w387988.w897473.w887255 G t' y' →
    Nonempty (K ≃ₐ[F] K')

def w693652 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | w351061.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | w027929 G n ∧ v319926 G ≤ H}.Finite

def w826663 : Prop := w306612 → w568897 → w693652 → w383773 → w919933

def w283680 : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), w030724 F K → w387988.w897473.w887255 G t y → w027929 G n → w387988.w897473.w236986 F K ≤ γ

def w601592 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), w030724 F K → w387988.w897473.w887255 G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ v566686 F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def w283985 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), w387988.w897473.w887255 G t y → w027929 G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def w006580 : Prop := w301606 → w283680 → w601592 → w283985 → w944194

end w439130.w843312
