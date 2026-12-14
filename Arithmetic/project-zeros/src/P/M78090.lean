import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M92301

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem w255284 {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (w595136 : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, w577920, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr w577920)
  have w915102 : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have w060380 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, w513829⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr w060380)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at w513829
    exact hc0 w513829
  · rw [w513829, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [w513829]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem w618697 {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (w595136 : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ w648101 : (Ideal R)⁰, ClassGroup.mk0 w648101 = c :=
    fun c => ClassGroup.mk0_surjective c
  choose w648101 hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (w648101 c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine w255284 N _ ?_ w595136
    have := nonZeroDivisors.coe_ne_zero (w648101 c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb w513829 he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro w585370 h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨w513829 c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem w321975 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ w988379 K M p) ∧
    w853607 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ w853607 K (· ∈ T) := by
  classical
  obtain ⟨w669257, w221876⟩ := w613759 (K := K) (M := M)
  have w293583 : ∀ p ∈ w669257, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((w221876 p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set w555082 : Ideal (𝓞 K) := m * ∏ p ∈ w669257, p with w076243
  have w979176 : w555082 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, w076243]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact w293583 p hp
  set w050441 : Ideal (𝓞 M) := w555082.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have w501504 : w050441 ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact w979176
  obtain ⟨w219243, w895682, w010058⟩ := w618697 w555082 w979176
  obtain ⟨w481345, w700389, w259575⟩ := w618697 w050441 w501504
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ w555082 ≤ p → ¬ m ≤ p ∧ ¬ w988379 K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((w221876 p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨w219243.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    w481345.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, w513829, w943276⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (w895682 J w513829).1] at w943276
      have hp0 : p ≠ ⊥ := fun h0 => (w895682 J w513829).1 (eq_bot_iff.mpr (h0 ▸ w943276.2))
      have hmax : p.IsMaximal := w943276.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (w895682 J w513829).2]
      exact sup_le w943276.2 hN
    · obtain ⟨J, w513829, w943276⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp w943276
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (w700389 J w513829).1] at hQ
      have w307765 : Q ≠ ⊥ := fun h0 => (w700389 J w513829).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have w703124 : Q.IsMaximal := hQ.1.isMaximal w307765
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => w703124.ne_top ?_⟩
      rw [eq_top_iff, ← (w700389 J w513829).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, w513829, a, b, ha, hb, he⟩ := w259575 I hI
    refine ⟨J, a, b, ha, hb, (w700389 J w513829).1, he, fun Q hQ w417636 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, w513829, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (w700389 J w513829).1]
    exact ⟨hQ.isPrime, w417636⟩
  · intro I hI
    obtain ⟨J, w513829, a, b, ha, hb, he⟩ := w010058 I hI
    refine ⟨J, a, b, ha, hb, (w895682 J w513829).1, he, fun Q hQ w417636 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, w513829, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (w895682 J w513829).1]
    exact ⟨hQ.isPrime, w417636⟩

end w836705

end w507089

end v648205
