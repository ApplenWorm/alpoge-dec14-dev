import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M33510
import P.M88849

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem w883806 [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ w507089.w988379 K L p)
    (S : Finset (Ideal (𝓞 K)))
    (w613992 : ∀ p ∈ S, w507089.v254319 K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have w271331 : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p w271331 Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := w507089.w889021 hab w271331 (w092302 p w271331)
      (w613992 p hpS)
    obtain ⟨w672824, w146621, w674354⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * w672824, mul_ne_zero hP0 w146621, ?_⟩
    rw [map_mul, hP, w674354]

theorem v779947 [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ w507089.w988379 K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (w005232 : w507089.w836705.w853607 K (· ∈ S)) (w613992 : ∀ p ∈ S, w507089.v254319 K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, w157548, hle⟩ := w507089.w276177 K L hcyc
  have w757341 : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact w092302 p hp ((w157548 p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq w757341.symm)
  have w815496 : ∀ a : 𝓞 K, a ≠ 0 → w507089.w930419 K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : w507089.w618426 K L ⊤ ≤ 1 := by
    unfold w507089.w618426
    have key : ∀ I : w507089.w504818 K ⊤, w507089.w139705 K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, w513829, heq, hsupp⟩ := w005232 I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := w883806 hcyc w092302 S w613992 J w513829 hsupp
      refine ⟨a, b, ⊤, B, w815496 a ha, w815496 b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : w507089.w504818 K ⊤ => w507089.w139705 K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : w507089.w504818 K ⊤ => w507089.w139705 K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : w507089.w504818 K ⊤ => w507089.w139705 K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : w507089.w504818 K ⊤ => w507089.w139705 K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end v648205.w538264.w107924
