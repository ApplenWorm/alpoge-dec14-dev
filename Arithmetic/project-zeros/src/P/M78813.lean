import Mathlib
import P.M33870
import P.M96595
import P.M68724
import P.M46765

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

theorem w675391 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (w363334 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (w092302 : ¬ w988379 K L p) (w371023 : ¬ w988379 K L' p) :
    (v254319 K L' p).restrictNormal L = v254319 K L p ∧ v254319 K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, w044968, w457723⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := w457723.over.symm
  have hσ := w015166 hab' hp w371023 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := w923181 (F := L) P (v254319 K L' p) hσ
    have w563765 : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have w660186 := w715210 w092302 (P.under (𝓞 L)) w563765
    have h2 := w135951 hab (P.under (𝓞 L)) w660186 _ h1
    rw [w563765] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := w151570 (v254319 K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem w811543 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (w363334 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply w363334
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end w507089

end v648205
