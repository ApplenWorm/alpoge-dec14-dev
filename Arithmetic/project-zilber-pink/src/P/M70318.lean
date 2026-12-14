import P.M24435
import P.M37564

set_option autoImplicit false
noncomputable section
namespace w399838.w682172
open w581521 w581521.w260135

def w095298 (P : ∀ {n : ℕ} (_ : w148367 n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : w148367 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), w524132 R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def w001338 (F : ℕ → ℕ) : Prop := w095298 fun L ι _ _ c₀ R => (w715738 L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.w591806 → w055914 L O ((c.factorial * β) ^ c) U
def w775187 (F : ℕ → ℕ) : Prop := w095298 fun L ι _ _ c₀ R => w497769 (F R) (w760293 c₀ L ι)

end w399838.w682172
