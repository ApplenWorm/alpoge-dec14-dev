import Mathlib
import P.M33870
import P.M96595
import P.M46765

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w458673 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K)) : w930419 K F m 1 :=
  ⟨one_ne_zero, by simp, fun v _ => by simp⟩

private theorem w253676 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p)
    (I : Ideal (𝓞 K)) : I ≠ ⊥ → IsCoprime I m → ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧
      IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) A = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd Ideal.zero_eq_bot h0
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨⊤, top_ne_bot, ?_, Ideal.relNorm_top (𝓞 K)⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  | h₃ a p ha hp ih =>
    intro w713276 hcop
    have hp0 : p ≠ ⊥ := fun e => w713276 (by rw [e, Ideal.bot_mul])
    have ha0 : a ≠ ⊥ := fun e => w713276 (by rw [e, Ideal.mul_bot])
    have w527694 : IsCoprime p m := hcop.of_mul_left_left
    have ham : IsCoprime a m := hcop.of_mul_left_right
    have w271331 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
    obtain ⟨P, hP0, hPc, w773064⟩ := h p w271331 w527694
    obtain ⟨A, w671926, w539986, hAn⟩ := ih ha0 ham
    refine ⟨P * A, fun e => (Ideal.mul_eq_bot.mp e).elim hP0 w671926, hPc.mul_left w539986, ?_⟩
    rw [map_mul, w773064, hAn]

theorem w572372 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p) :
    w618426 K F m ≤ 1 := by
  have htop : IsCoprime (⊤ : Ideal (𝓞 F)) (m.map (algebraMap (𝓞 K) (𝓞 F))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have w116649 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  let T : w504818 K m := ⟨⊤, top_ne_bot, w116649⟩
  have key : ∀ I : w504818 K m,
      Quot.mk (fun I J : w504818 K m => w139705 K F m I.1 J.1) I = Quot.mk _ T := by
    intro I
    apply Quot.sound
    obtain ⟨A, w671926, w539986, hAn⟩ := w253676 m h I.1 I.2.1 I.2.2
    refine ⟨1, 1, ⊤, A, w458673 K F m, w458673 K F m, top_ne_bot, w671926, htop,
      w539986, ?_⟩
    simp [Ideal.relNorm_top (𝓞 K), hAn, T]
  have hsub : Subsingleton (Quot fun I J : w504818 K m => w139705 K F m I.1 J.1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => exact (key a).trans (key b).symm
  have : Finite (Quot fun I J : w504818 K m => w139705 K F m I.1 J.1) := Finite.of_subsingleton
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem w889021 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (hab : ∀ a b : Gal(F/K), a * b = b * a)
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (w092302 : ¬ w988379 K F p) (h1 : v254319 K F p = 1) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.under (𝓞 K) = p ∧ Ideal.relNorm (𝓞 K) P = p := by
  obtain ⟨Q, w544475, w070215⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p
  have w659561 : Q.under (𝓞 K) = p := w070215.1.symm
  have := w544475
  have := w070215
  have := hp
  have hfr := w015166 hab hp w092302 Q w659561
  rw [h1] at hfr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hfr
  have hx : ∀ x : 𝓞 F ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hfr y
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hy
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hy
  rw [w659561] at hx hfin
  set q := Nat.card (𝓞 K ⧸ p) with hq
  have w167635 : p ≠ ⊤ := hp.ne_top
  have w094685 : 1 < q := Finite.one_lt_card
  let : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ Q) := Module.finite_of_finite (𝓞 K ⧸ p)
  let : Fintype (𝓞 F ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 F ⧸ Q) ≤ q := by
    have w713276 := FiniteField.X_pow_card_sub_X_ne_zero (K' := 𝓞 F ⧸ Q) w094685
    have hsub : (Finset.univ : Finset (𝓞 F ⧸ Q)).val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ Q)).roots := by
      intro a _
      rw [Polynomial.mem_roots w713276]
      simp [hx a]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ w094685, Finset.card_univ] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  have w462571 : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 F ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg p Q (R := 𝓞 K)
    simpa [Submodule.cardQuot_apply, hq] using this
  have hf : Q.inertiaDeg (𝓞 K) = 1 := by
    have hpos := Ideal.inertiaDeg_pos Q (𝓞 K)
    by_contra w713276
    have h2 : 2 ≤ Q.inertiaDeg (𝓞 K) := by omega
    have : q ^ 2 ≤ q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) h2
    have : q < q ^ 2 := by nlinarith
    omega
  refine ⟨Q, w544475, w659561, ?_⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal Q p, hf, pow_one]

end

end w507089

end v648205
