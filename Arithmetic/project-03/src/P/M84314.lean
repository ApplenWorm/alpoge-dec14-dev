module
public import P.M76684

@[expose] public section

noncomputable section
namespace w439130.w843312.w798481
open NumberField Module Polynomial w351061 w387988.w897473

def w784222 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), w030724 k K → w887255 G t y → w027929 G n →
    (v566686 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (v566686 k K).encard + c) ∧ w236986 k K ≤ c

def w188745 : Prop := w784222 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => C * (1 + L)) → (∀ d, w944021 n {d} fun C L => C * (1 + L)) → v998863

def w269276 : Prop := w784222 → ∀ n, w016441 n →
  (w885911 Set.univ fun C L => C * (1 + L)) → (w944021 n Set.univ fun C L => C * (1 + L)) → w306612

def w417541 : Prop := w784222 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => L + C) → (∀ d, w944021 n {d} fun C L => L + C) → w301606

def w300542 : Prop := w784222 → w301606 → w944194

end w439130.w843312.w798481
