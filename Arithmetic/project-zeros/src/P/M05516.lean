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

theorem w338026 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {G : Set Kˣ} (h : w777038 K n L G) :
    (∀ a b : Gal(L/K), a * b = b * a) ∧ ∀ σ : Gal(L/K), σ ^ n = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have w901455 : IsPrimitiveRoot (algebraMap K L ζ) n :=
    hζ.map_of_injective (algebraMap K L).injective
  have key : ∀ (σ : Gal(L/K)) (α : L), (∃ u ∈ G, α ^ n = algebraMap K L u) →
      ∃ i : ℕ, σ α = algebraMap K L ζ ^ i * α := by
    intro σ α ⟨u, _, hu⟩
    have hα : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hu
      exact u.ne_zero ((map_eq_zero_iff _ (algebraMap K L).injective).mp hu.symm)
    have h1 : (σ α / α) ^ n = 1 := by
      rw [div_pow, ← map_pow, hu, AlgEquiv.commutes, div_self]
      rw [← hu]; exact pow_ne_zero _ hα
    obtain ⟨i, _, hi⟩ := w901455.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ hα]⟩
  have w829522 : ∀ (σ : Gal(L/K)) (i : ℕ), σ (algebraMap K L ζ ^ i) = algebraMap K L ζ ^ i := by
    intro σ i; rw [map_pow, AlgEquiv.commutes]
  refine ⟨fun a b => ?_, fun σ => ?_⟩
  · have hfix : (a * b)⁻¹ * (b * a) = 1 := by
      apply h.2
      intro α hα
      obtain ⟨i, hi⟩ := key a α hα
      obtain ⟨j, hj⟩ := key b α hα
      have hab : (a * b) α = (b * a) α := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hj, hi, map_mul, map_mul, w829522, w829522, hi, hj]
        ring
      rw [AlgEquiv.mul_apply, ← hab, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    exact (inv_mul_eq_one.mp hfix)
  · apply h.2
    intro α hα
    obtain ⟨i, hi⟩ := key σ α hα
    have hk : ∀ k : ℕ, (σ ^ k) α = algebraMap K L ζ ^ (i * k) * α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hi, map_mul, w829522, ih, Nat.mul_succ, pow_add]
        ring
    rw [hk, mul_comm i n, pow_mul, w901455.pow_eq_one, one_pow, one_mul]

end

end v648205.w538264.w107924
