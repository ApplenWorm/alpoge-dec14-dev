import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M16968

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w382647 {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : w043154 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ w507089.w988379 K L p ∧ c.toFun p = ψ (w507089.v254319 K L p) := by
  obtain ⟨L, w674330, w399631, w514551, w532452, hab, ψ, a, ha, -, h⟩ :=
    v648205.w538264.w107924.w460569 hn hζ c hc ∅ (by simp)
  exact ⟨L, w674330, w399631, w514551, w532452, hab, ψ, a, ha, h⟩

end

end v648205.w538264
