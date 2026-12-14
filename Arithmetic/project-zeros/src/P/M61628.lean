import Mathlib
import P.M16619
import P.M93809

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem w057237 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ w419925 (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ w419925 (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with w340954
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have w452736 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have w483633 : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := v607141 v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, w483633]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * w419925 (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [w419925, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ w452736]
    simp
  rw [hsplit, map_mul, w483633]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = w419925 (j + r) := by
      rw [w419925, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring

theorem w790411 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ w502884 K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ w502884 K M v α (j + r) := by
  obtain ⟨B, -, w119982⟩ := w118398 (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ w419925 (j + r) := by
    intro τ r
    have h := (w119982 _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    w057237 v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (w119982 _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r

end v349236

end w836705

end w507089

end v648205
