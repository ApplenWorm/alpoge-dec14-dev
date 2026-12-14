import Mathlib
import R.M88175
import R.M58578
import R.M70167
import R.M25312

namespace w947660
namespace w165449

private theorem w910200 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem w049400 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem w638673
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (w941877 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (w513829 : Ideal.span {v724479 k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (w516337 k J) ≤ Ideal.span {v724479 k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    w175951 k ι S₁ i g ∈ L ⊔ L' := by
  have w860493 : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      w175951 k ι S₁ i x ∈ Ideal.span {v724479 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : w175951 k ι S₁ i (φ f)
        = v724479 k ι S₁ s * φ (w175951 k ι S i f) :=
      w565656 k ι S S₁ φ T s w660186 hs hout i w941877 his f
    have h2 : φ (w175951 k ι S i f) ∈ Ideal.map φ (w516337 k J) :=
      Ideal.mem_map_of_mem φ
        (w441353 k J (w175951 k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have w232560 : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {v724479 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [w860493, ← w513829]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : v724479 k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [w860493, ← w513829]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := w958088 (w175951 k ι S₁ i) w232560 hgen hmem
  have w215061 : w175951 k ι S₁ i (v724479 k ι S₁ s) = 0 :=
    w484034 k ι S₁ i s his
  have w125137 : w175951 k ι S₁ i (v724479 k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, w215061, smul_zero, smul_zero]
  have w354342 : w175951 k ι S₁ i (v724479 k ι S₁ s ^ (c + 1) * g)
      = v724479 k ι S₁ s ^ (c + 1) * w175951 k ι S₁ i g := by
    rw [Derivation.leibniz, w125137, smul_zero, add_zero, smul_eq_mul]
  rw [w354342] at key
  obtain ⟨w, hw, w933906⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : v724479 k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (w175951 k ι S₁ i g - w) * v724479 k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -w933906
  have h1 : w175951 k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : w175951 k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem w334161 [Fintype ι]
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (w941877 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (w513829 : Ideal.map φ J ≤ Ideal.span {v724479 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (w153257 k (Ideal.span {v724479 k ι S i}) J)
      ≤ Ideal.span {v724479 k ι S₁ s ^ (m - 1)}
          * w153257 k (Ideal.span {v724479 k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have w846661 : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = v724479 k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (w513829 (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      w175951 k ι S₁ j ∈ w428697 k (Ideal.span {v724479 k ι S₁ i}) := by
    intro j hj
    rw [w433476]
    rw [w484034 k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have w557002 : (v724479 k ι S₁ i) • w175951 k ι S₁ i
      ∈ w428697 k (Ideal.span {v724479 k ι S₁ i}) :=
    w004852 k (Ideal.span {v724479 k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (w175951 k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, w644904]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := w846661 f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨v724479 k ι S₁ s * f₁, ?_, ?_⟩
    · exact w791376 k (Ideal.span {v724479 k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := w846661 f hf
    have hpd : ∀ j : ι, j ≠ i →
        w175951 k ι S₁ j f₁ ∈ w153257 k (Ideal.span {v724479 k ι S₁ i}) J₁ := by
      intro j hj
      exact w167468 k (Ideal.span {v724479 k ι S₁ i}) J₁
        (w175951 k ι S₁ j) (htan j hj) hf₁
    have w635874 : v724479 k ι S₁ i * w175951 k ι S₁ i f₁
        ∈ w153257 k (Ideal.span {v724479 k ι S₁ i}) J₁ := by
      have h := w167468 k (Ideal.span {v724479 k ι S₁ i}) J₁
        ((v724479 k ι S₁ i) • w175951 k ι S₁ i) w557002 hf₁
      rwa [w049400] at h
    have w793388 : D (v724479 k ι S i) ∈ Ideal.span {v724479 k ι S i} :=
      (w433476 k (v724479 k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp w793388
    have hDf : φ (D f) = ∑ j : ι, φ (D (v724479 k ι S j)) * φ (w175951 k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (v724479 k ι S j) * w175951 k ι S j f := by
        conv_lhs => rw [w128283 k ι S D]
        rw [w910200]
        exact Finset.sum_congr rfl (fun j _ => w049400 _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (w175951 k ι S i f)
          = v724479 k ι S₁ s ^ e * w175951 k ι S₁ i f₁ :=
        w266367 k ι S S₁ φ T s w660186 hs hout hnzd i w941877 his f f₁ e hfe
      have h2 : φ (D (v724479 k ι S i)) = φ a * (v724479 k ι S₁ i * v724479 k ι S₁ s) := by
        rw [← ha, map_mul, w660186 i w941877 his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * v724479 k ι S₁ s * (v724479 k ι S₁ i * w175951 k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ w635874, by ring⟩
    · have w036682 : φ (w175951 k ι S j f)
          ∈ Ideal.span {v724479 k ι S₁ s ^ e}
              * w153257 k (Ideal.span {v724479 k ι S₁ i}) J₁ := by
        by_cases w415066 : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := w891802 k ι S S₁ φ T s w660186 hs hout w941848 hnzd f f₁ e hfe
            have w751357 : v724479 k ι S₁ s * w175951 k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, v724479 k ι S₁ l * w175951 k ι S₁ l f₁
                ∈ w153257 k (Ideal.span {v724479 k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (w791376 k (Ideal.span {v724479 k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact w635874
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, w751357, rfl⟩
          · have h1 :=
              w266367 k ι S S₁ φ T s w660186 hs hout hnzd j w415066 hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            w096535 k ι S S₁ φ T s w660186 hs hout w941848 j w415066 f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨v724479 k ι S₁ s * w175951 k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ w036682

theorem w623217 [Fintype ι]
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (w941877 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (w513829 : Ideal.map φ J ≤ Ideal.span {v724479 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (w191813 k (Ideal.span {v724479 k ι S i}) j J)
      ≤ Ideal.span {v724479 k ι S₁ s ^ (m - j)}
          * w191813 k (Ideal.span {v724479 k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [w992961, w992961, Nat.sub_zero]
      exact w513829
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := w334161 k ι S S₁ φ T s w660186 hs hout w941848 hnzd i w941877 his
        (w191813 k (Ideal.span {v724479 k ι S i}) j J)
        (w191813 k (Ideal.span {v724479 k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [w167359, w167359]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end w165449
end w947660
