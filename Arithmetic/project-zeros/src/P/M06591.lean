import Mathlib
import P.M33870
import P.M00242
import P.M24093
import P.M64010

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]


private lemma w511719 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} := by
  have := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  refine Finite.of_injective
    (fun x ↦ (⟨x.1.1, x.2⟩ : {J : Ideal (𝓞 K) | Ideal.absNorm J = n})) ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  exact h'

private lemma w674255 (K : Type*) [Field K] [NumberField K] :
    IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = 0} := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : (x.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.1 x.2
  have h2 : (x.1 : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 x.1.2
  exact h2 (by rw [h1]; rfl)

private def w350433 (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {J : Ideal (𝓞 K) // Ideal.absNorm J = n} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, mem_nonZeroDivisors_iff_ne_zero.2 fun h ↦ hn (by
    rw [← y.2, Ideal.absNorm_eq_zero_iff]; exact h)⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma w645291 (K : Type*) [Field K] [NumberField K] (h : Ideal (𝓞 K) → ℂ) (s : ℂ)
    (n : ℕ) :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        h x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
      LSeries.term (fun m ↦ ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = m), h I) s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := w674255 K
    rw [tsum_empty, LSeries.term_zero]
  have := w511719 K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofFinite _
  have : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
    Finite.of_equiv _ (w350433 K n hn)
  have : Fintype {J : Ideal (𝓞 K) // Ideal.absNorm J = n} := Fintype.ofFinite _
  rw [tsum_fintype, LSeries.term_of_ne_zero hn, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype]
  have hx : ∀ x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
      h x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        h x.1 * (n : ℂ) ^ (-s) := fun x ↦ by rw [x.2]
  rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.sum_mul, cpow_neg, ← div_eq_mul_inv]
  congr 1
  exact Fintype.sum_equiv (w350433 K n hn) _ _ fun _ ↦ rfl

private lemma w375680 (K : Type*) [Field K] [NumberField K] (c : w043154 K) (s : ℂ)
    (n : ℕ) :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖LSeries.term (fun m ↦ (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = m} : ℂ)) s n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := w674255 K
    rw [tsum_empty]
    exact norm_nonneg _
  have := w511719 K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofFinite _
  rw [tsum_fintype, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  calc ∑ x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖
      ≤ ∑ _x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
          (n : ℝ) ^ (-s.re) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul, x.2, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
        exact mul_le_of_le_one_left (by positivity) (c.norm_le_one _)
    _ = (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n} : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_congr (w350433 K n hn)]
    _ = ‖(Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n} : ℂ)‖ / (n : ℝ) ^ s.re := by
        rw [Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

theorem w914095 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  apply Summable.of_norm
  rw [← (Equiv.sigmaFiberEquiv
    (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ ?_, ?_⟩
  · have := w511719 K n
    exact Summable.of_finite
  · exact Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ w375680 K c s n) (v481545.w728293 (K := K) hs).norm

theorem w526318 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    c.w040367 s = ∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  have key : (∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)) =
      ∑' n : ℕ, ∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n},
        c.toFun x.1 * ((Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
    rw [← (Equiv.sigmaFiberEquiv
      (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))).tsum_eq]
    exact Summable.tsum_sigma' (fun n ↦ by have := w511719 K n; exact Summable.of_finite)
      ((Equiv.sigmaFiberEquiv _).summable_iff.2 (w914095 c hs))
  rw [key, w043154.w040367, LSeries]
  exact tsum_congr fun n ↦ (w645291 K c.toFun s n).symm

end w838313

end v648205
