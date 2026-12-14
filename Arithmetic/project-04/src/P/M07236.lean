module
public import P.M67225
public import P.M72712

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w011738 (hLP : w140468) (w630093 : w048152) {B : ℕ → ℕ}
    (hB : w873721 B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : w146552 W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (w350140 : 6 * d < p) (w790301 : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ w081896 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), w698702 w (6 * p * M : L) = 0 →
        0 ≤ w698702 w (a (w420111 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have w729210 : 5 ≤ p := by omega
  have w260458 : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have w159584 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.w347741 s a
    rwa [hs] at h
  have w112085 : (f.J a).det ≠ 0 := w165984 (f.w933886 a)
  obtain ⟨⟨K, w110566, hK⟩, Φ, w026163, hΦ, w782644⟩ := w630093 p (f.J a) d (f.w933886 a) w729210 w350140
  by_cases hl : ∃ X, w891620 X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, w640087, w251464, w033702, w646646, hMp, w660186⟩ :=
      hLP B hB F W p d L f a b hW hd hp w790301 hab hl
    refine ⟨Φ.image (Y * ·), M, w646646, hMp, (Finset.card_image_le).trans w026163, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero w251464 (hΦ φ hφ).1
      · rw [hY] at w251464 ⊢
        exact w462910 w640087 w251464 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨w410042, m, hm1, w424745, w890153⟩ := w660186 w s hw hj hs hsab
      have w684056 : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ w251464) (w260458 s a)
      obtain ⟨φ, hφ, w592256⟩ := w782644 (Y.adjugate * f.S s a) m w684056
        (w744724 w251464 w033702 (w159584 s hsab)) w410042 hm1 w424745 w890153
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [w782189, w592256]⟩
  · have hnc : ∀ X, ¬ w891620 X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, w690488 ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact w260458 s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (w260458 s₀ a) w110566
      · intro w s _ _ _ hsab
        rcases w161512 hp2 w112085 hK (w260458 s a) (w159584 s hsab) (w159584 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end w387988.v622112
