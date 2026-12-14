import P.M43263

namespace w595962

open w807688 NumberField in
def w024036 (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : w870640) [NumberField K] (A : w589644 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ w300491 A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) → w236420 (U := U) t u → P u.ker

def w431242 : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, w024036 b n (w067386 (H n) (R n))

def w411132 : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ w024036 b n fun {g} Λ => ∃ Λ' ∈ S g, w489685 Λ Λ'

end w595962
