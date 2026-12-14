import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def w723038 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma w727969 {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have w713276 : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P w713276

private lemma w626038 (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (w513829 : J ≠ ⊥) : w723038 S (I * J) = w723038 S I * w723038 S J := by
  classical
  unfold w723038
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI w513829, Multiset.filter_add,
    Multiset.prod_add]

private lemma w455199 (S : Finset (Ideal (𝓞 K))) : w723038 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold w723038
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma w573260 (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : w831993 K S A) (hB : w691864 K S B) : w723038 S (A * B) = B := by
  classical
  have w671926 : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [w626038 S w671926 hB0]
  have h1 : w723038 S A = ⊤ := by
    unfold w723038
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (w727969 hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : w723038 S B = B := by
    unfold w723038
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP w572634
      exact hB P w572634 (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma w032409 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : w723038 S I ≠ ⊥ := by
  classical
  unfold w723038
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma w887211 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : w691864 K S (w723038 S I) := by
  classical
  intro p hp hle
  unfold w723038 at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have w544475 := w727969 hQ.1
  have : Q = p := w544475.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem w658857 (d : w043154 K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → w831993 K S A → w691864 K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have w713276 : ∀ I : Ideal (𝓞 K), d.toFun (w723038 S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (w032409 S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact w887211 S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (w723038 S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, w455199, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          w626038 S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (w723038 S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact w713276 _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B w960908 hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using w960908)
  have w477261 : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, w960908, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (w723038 S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, w573260 S (hAB ▸ w477261) hA hB]

end

end v648205.w538264.w107924
