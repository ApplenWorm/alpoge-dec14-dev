import Mathlib
import P.M33870
import P.M00242
import P.M72012
import P.M23237
import P.M53296
import P.M94951
import P.M92828

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w573795 (c : w043154 K) :
    ∃ (n : ℕ) (Λ M : Fin n → FractionalIdeal (𝓞 K)⁰ K) (w : Fin n → K → ℂ) (a : Fin n → ℂ)
      (β : Fin n → ℝ) (B : ℝ),
      (∀ i, Λ i ≠ 0 ∧ M i ≠ 0 ∧ M i ≤ Λ i ∧ (∀ x ∈ Λ i, ∀ m ∈ M i, w i (x + m) = w i x) ∧
        (∀ x, ‖w i x‖ ≤ B) ∧
        (∀ (ε : (𝓞 K)ˣ) (x : K), w i ((ε : K) * x) * w194233 c.w340140 ((ε : 𝓞 K) : K) = w i x) ∧
        0 < β i) ∧
      (∀ s : ℂ, 1 < s.re → c.w040367 s =
        ∑ i, a i * (β i : ℂ) ^ s * w801888 (Λ i : Set K) (fun x ↦ w i x * w194233 c.w340140 x) s) ∧
      (c.w340140 = ∅ → ¬ c.v137734 → ∑ i, a i * w i 0 = 0) ∧
      (c.w340140 = ∅ → ¬ c.v137734 → ∑ i, a i * (β i : ℂ) *
        w195822 (Λ i : Submodule (𝓞 K) K).toAddSubgroup (M i : Submodule (𝓞 K) K).toAddSubgroup
          (w i) 0 / ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) = 0) := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) c.modulus :=
    fun C ↦ w629352 c.modulus c.w980209 C
  choose R hR using hrep
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with w094489
  have w531709 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ (hR _).1
    rw [this]
    exact e.symm.bijective
  have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus := fun i ↦ (hR _).2
  have w173942 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have w277847 : ∀ i, c.toFun (J i) ≠ 0 := fun i h ↦
    ((c.eq_zero_iff _ (w173942 i)).mp h) (hcop i)
  have hN : ∀ i, Ideal.absNorm (J i : Ideal (𝓞 K)) ≠ 0 := fun i h ↦
    w173942 i (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨Fintype.card (ClassGroup (𝓞 K)),
    fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ w652678 c (J i), fun _ ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹,
    fun i ↦ (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ), ∑ i, ‖c.toFun (J i)‖⁻¹,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (w173942 i)
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero c.w980209 (w173942 i))
  · exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right
  · exact fun x hx m hm ↦ w660033 c (J i) hx hm
  · intro x
    refine (w741864 c (J i) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖c.toFun (J j)‖⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i)
  · exact fun ε x ↦ w170870 c (J i) ε x
  · show (0 : ℝ) < (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (hN i)
  · intro s hs
    rw [w827436 c J w531709 hcop hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  · intro hA hnp
    have h0 : ∀ i, w652678 c (J i) 0 = w563351 c 0 / c.toFun (J i) := fun i ↦ by
      simpa using w592078 c (J i) 0
    have w918091 : ∀ i, w652678 c (J i) 0 = (if c.modulus = ⊤ then 1 else 0) / c.toFun (J i) :=
      fun i ↦ by rw [h0]; simp [w563351]
    simp only [w918091]
    by_cases htop : c.modulus = ⊤
    · simp only [htop, ↓reduceIte, one_div]
      rw [← Finset.mul_sum]
      have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := fun a ha _ ↦ by
        rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top), hA, Finset.prod_empty]
      rw [w694681 c hc hnp J w531709 hcop, mul_zero]
    · simp [htop]
  · intro hA hnp
    have w220495 : ∀ i, ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        (((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)) : ℂ) *
        w195822 (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup
          (((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup (w652678 c (J i)) 0 /
        ((FractionalIdeal.absNorm ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) =
        ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * w753007 c * (c.toFun (J i))⁻¹ := fun i ↦ by
      rw [w204560 c (J i) (hcop i), FractionalIdeal.coeIdeal_absNorm]
      have : ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN i
      push_cast at this ⊢
      field_simp
    simp_rw [w220495]
    rw [← Finset.mul_sum]
    by_cases hκ : w753007 c = 0
    · rw [hκ, mul_zero, zero_mul]
    · have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := by
        intro a ha w340314
        by_contra h1
        apply hκ
        refine w472786 c ha w340314 ?_
        rw [w563351, hA, w157133, mul_one]
        simp only [ha, ↓reduceIte]
        exact h1
      rw [w694681 c hc hnp J w531709 hcop, mul_zero]

end w838313

end v648205
