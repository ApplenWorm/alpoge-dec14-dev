module
public import P.M98314
public import P.M21746
public import P.M22491
import P.M43155
import P.M75733
import P.M17096
import P.M60395
import P.M22354
import P.M29293
import P.M09011

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section w268116

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {w289135 : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma w968914 {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ w270725 c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold w270725 at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma w263081 (w610478 : ι w289135 = w949631 τ) (hξ : ∀ k b, ι (ξ k b) = w709496 k p b τ)
    (hj : w949631 τ ≠ 0) (hj1 : w949631 τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (w289135 ^ 4 * (w289135 - 1728) ^ 6)) = w579167 p a b τ := by
  have hD := w803799 τ
  have w513829 : w949631 τ = w235363 τ ^ 3 / w062041 τ := (w579555.2.2.2 τ).symm
  have hJ1 : w949631 τ - 1728 = w325411 τ ^ 2 / w062041 τ := by
    rw [w513829, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [w062041]
    ring
  have h4 : w235363 τ ≠ 0 := by
    intro h
    apply hj
    rw [w513829, h]
    simp
  have w911673 : w325411 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, w610478, map_ofNat, hJ1,
    w513829]
  simp only [w709496, w579167]
  field_simp

private lemma w860750 (hζ : IsPrimitiveRoot ζ p) (w596092 : w698702 w (6 * p : L) = 0)
    (w610478 : ι w289135 = w949631 τ) (hj0 : w.valuation L w289135 = 1) (hj1 : w.valuation L (w289135 - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = w709496 k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (w786965 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra w713276
  push Not at w713276
  set b := M *ᵥ a with hb
  have w055743 : b ≠ 0 := hM a ha
  have w710571 := (w082743 w (Fact.out : p.Prime).ne_zero w596092).2.2
  have w005394 : w289135 ≠ 0 := by
    rintro rfl
    simp at hj0
  have w354176 : w289135 - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : w949631 τ ≠ 0 := by
    rw [← w610478]
    exact (map_ne_zero ι).2 w005394
  have w574162 : w949631 τ - 1728 ≠ 0 := by
    rw [← w610478, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 w354176
  have hden : w.valuation L (w289135 ^ 4 * (w289135 - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (w289135 ^ 4 * (w289135 - 1728) ^ 6) with hu
  have w107972 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := w654559 hζ w596092 w610478 hj0.le hξ 0 h₁
    have i₂ := w654559 hζ w596092 w610478 hj0.le hξ 0 h₂
    rw [w107972]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, w924030, w728137⟩ :=
    w926382 (w603236 w017905)
      w202222 p b a w055743 ha w713276.1 w713276.2
  obtain ⟨y', w656973, rfl⟩ :=
    Subring.mem_map.1 (w267442 (ι := ι) (w := w) hζ hy)
  have w292801 : w.valuation L y' ≤ 1 := w656973
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have w228756 : ι U = c := by
    rw [← w728137 τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (w263081 w610478 hξ hj w574162 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, w228756, w924030, map_pow, map_natCast])
  have w112245 : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, w710571, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt w292801).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, w710571, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) w055743 ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd w112245 (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [w107972] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have w337904 := hσ _ (w654559 hζ w596092 w610478 hj0.le hξ 0 ha)
  rw [w786965, hsep] at w337904
  exact lt_irrefl _ w337904

end w268116

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w339773 (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : w698702 w (6 * p : L) = 0)
    (w462557 : 0 ≤ w698702 w (a (w420111 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    w503992 (f.S s a ^ 6) := by
  have w122007 : 7 ≤ p := by omega
  set M := f.S s a with w357003
  set w289135 := a (w420111 W) with w005394
  have w610478 : f.ι w289135 = w949631 (f.τ a) := f.invariant a
  have w786965 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.w929870 s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (w497469 f s a)
  have w300601 : w.valuation L w289135 ≤ 1 := by
    unfold w698702 at w462557
    by_cases h0 : w.valuation L w289135 = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at w462557
      exact w462557
  have w903114 : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → w503992 (M ^ 6) := by
    intro g U w991792 hMU
    have w428092 : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, w428092, conj_pow]
    rcases w991792 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L w289135 < 1
  · obtain ⟨g, U, hU, hMU⟩ := w486975 w122007 f.root hw w610478 (f.w766872 a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs w786965 hM
    exact w903114 g U (w968914 hU) hMU
  by_cases h1 : w.valuation L (w289135 - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := w486975 w122007 f.root hw w610478 (f.w766872 a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs w786965 hM
    exact w903114 g U (w968914 hU) hMU
  have hj0 : w.valuation L w289135 = 1 := le_antisymm w300601 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (w289135 - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le w300601 h1728)) (not_lt.1 h1)
  have w527694 := w860750 f.root hw w610478 hj0 hj1 (f.w766872 a) hs w786965 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := w253973 p {1, -1} M 1 w122007 hμ fun b => by
    rcases w527694 b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end w387988.v622112
