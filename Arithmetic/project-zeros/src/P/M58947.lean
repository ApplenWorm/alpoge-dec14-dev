import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w454474 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {w : Kˣ} (h : w777038 K n L {w}) : IsCyclic Gal(L/K) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have hw0 : (algebraMap K L (w : K)) ≠ 0 := by
    rw [map_ne_zero]; exact w.ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact hw0 hα.symm
  have w901455 : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have w432456 : ∀ β : L, β ^ n = algebraMap K L (w : K) → ∃ c : K, β = algebraMap K L c * α := by
    intro β hβ
    have h1 : (β / α) ^ n = 1 := by
      rw [div_pow, hβ, hα, div_self hw0]
    obtain ⟨i, -, hi⟩ := w901455.eq_pow_of_pow_eq_one h1
    refine ⟨ζ ^ i, ?_⟩
    rw [map_pow, hi, div_mul_cancel₀ _ hα0]
  have hσ : ∀ σ : Gal(L/K), ∃ c : K, σ α = algebraMap K L c * α := by
    intro σ
    apply w432456
    rw [← map_pow, hα, AlgEquiv.commutes]
  let f : Gal(L/K) →* L :=
    { toFun := fun σ => σ α / α
      map_one' := by
        simp only [AlgEquiv.one_apply]
        exact div_self hα0
      map_mul' := by
        intro σ τ
        obtain ⟨c, hc⟩ := hσ τ
        obtain ⟨d, hd⟩ := hσ σ
        simp only [AlgEquiv.mul_apply]
        rw [hc, map_mul, AlgEquiv.commutes, hd]
        field_simp }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hfix : σ α = α := by
      have : σ α / α = 1 := hσ1
      rwa [div_eq_one_iff_eq hα0] at this
    apply h.2 σ
    rintro β ⟨u, hu, hβ⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    obtain ⟨c, hc⟩ := w432456 β hβ
    rw [hc, map_mul, AlgEquiv.commutes, hfix]
  exact isCyclic_of_injective_ringHom f hf

end

end v648205.w538264.w107924
