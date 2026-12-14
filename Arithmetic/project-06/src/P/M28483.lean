import P.M21329

noncomputable section
namespace w439130.V.w121505
open w439130.v875870 w439130.w966260.w930355

namespace w567339

private lemma w920146 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : v721114 X b P) : v721114 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma w594278 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.w131981 a X L k) (hL : L ≤ L') (hle : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' := by
  obtain ⟨hs, w073567, hX, hH⟩ := h
  refine ⟨hs, w073567.trans hL, hX, fun H w152520 w387345 => hH H w152520 (w920146 (by omega) ?_ w387345)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma w466131 (a : ℕ) : w353121 a 4 = w353121 a 2 * w353121 a 2 := by
  unfold w353121; ring

private lemma w129182 (a : ℕ) : a + 2 ≤ w353121 a 2 := by
  unfold w353121
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma w276373 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : w311652)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.w131981 a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (w573381 : ∀ l i, 𝒢.w799124 X (L + 2 * w353121 a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.w799124 X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.w799124 X (L + (Λ.length + 2) * w353121 a 2) (w761390 v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := w129182 a
    set c := w353121 a 2 with w839225
    have hk : Λ.length + 3 ≤ c := by omega
    have w262821 : 𝒢.w131981 a X (L + (Λ.length + 2) * c) 2 := by
      refine w594278 hr (by omega) ?_
      rw [w466131, ← w839225]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have w013595 : ∀ i, 𝒢.w799124 X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (w573381 l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) w262821
      (ih (by omega)) w013595
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma w977792 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : w311652)
    (w149453 : w573378) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.w131981 a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.w799124 X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.w799124 X (L + 2 * w353121 a 2) (w296222 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := w129182 a
  have w367731 : 𝒢.w131981 a X L 2 := w594278 hr le_rfl (by
    rw [w466131]; nlinarith)
  have w199058 : 𝒢.w131981 a X (L + w353121 a 2) 2 := w594278 hr (by omega) (by
    rw [w466131]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have w023342 : ∀ b k, 𝒢.w799124 X (L + w353121 a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) w367731 (ht (I k)) fun i => hD b i
  have hinv := ((w149453 F 𝒢 a X (L + w353121 a 2) w199058).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) w023342).2.1 l i
  have w107972 : w296222 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [w296222, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [w107972, show L + 2 * w353121 a 2 = L + w353121 a 2 + w353121 a 2 by ring]
  exact hinv

private lemma v708517 (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end w567339

open w567339 in
theorem w722232 : w567339 := by
  intro hR w149453 F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => w761390 (w296222 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : w834560 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (v708517 a)
  · have hc := w129182 a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := w276373 hR hX hr _ (w977792 hR w149453 hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [w466131]
      have : (Λ.length + 2) * w353121 a 2 ≤ w353121 a 2 * w353121 a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end w439130.V.w121505
