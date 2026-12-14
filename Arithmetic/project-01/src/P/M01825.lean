import P.M49330

namespace w595962

open w242173.K Matrix w807688 MvPolynomial w051455

variable {K : w870640} {e : w340002 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : w051455 g q m C (v050344 (e '' K))} {Y' : w051455 g q m' C' (v050344 (e '' K))} {c : w838412 g k m}
  {c' : w838412 g k m'}

private theorem w079990 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((w357067.K.w672972.v249343 φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem w585264 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem w988702 (k₀ : k ≠ 0) : w019135 g k ≠ 0 := by
  unfold w019135 w100696
  positivity

private theorem w280025 {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : w529675 (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), w561525.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := w561525.v040221 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show w561525.up (0 : w529675 (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem w950729 (l : w920138 g k) :
    w278148 l = ((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w502884 (w561525.up l) := by
  rw [w278148, v422919, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem w465916 (k₀ : k ≠ 0) (l : w920138 g k) : ∃ l' : w920138 g k,
    (∃ t, w561525.up l' = 2 • (w561525.up l + (8 * k * w019135 g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : w051455 g q m C Γ), q ∣ k → Y.cover.map (w278148 l') = Y.cover.map (2 • w278148 l) := by
  obtain ⟨l', t, h⟩ := w280025 (s := 16 * k * w019135 g k)
    (by have := w988702 (g := g) k₀; positivity) (2 • w561525.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [w165343 k₀ hq h, w950729, two_smul, two_smul, w561525.w240570, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem w051455.w920197.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.w920197 Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem w051455.w920197.v246168 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.w920197 Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def w140197 (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (w920138 g k × w920138 g k) :=
  {p | (16 * w019135 g k) • Y.cover.map (w278148 p.1) = 0 ∧
    Y'.cover.map (U (w278148 p.1)) = Y'.cover.map (w278148 p.2)}

private theorem w498780 (h : Y.w920197 Y' U) (h' : Y'.w920197 Y U.symm) :
    Prod.swap ⁻¹' w140197 Y Y' k U = w140197 Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.v246168 hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.v246168 hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem w735740 (v : c.v225906 K n) (dvd : q ∣ k) (t : Y.w124139 e c) (t' : Y'.w124139 e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.w920197 Y' U) (w382262 : ∃ G, Y.w581457 Y' d (Y.v076777 Y' U) G) :
    c.w231021 c' q d (w140197 Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := w988702 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * w019135 g k) • Y.cover.map (w278148 l) = 0 := by
      rw [← map_nsmul, w950729, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show w502884 (q • x) = q • w502884 x from map_nsmul (w089635 g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := w137186 k₀ dvd (h.v246168 z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := w382262
  choose w hw using fun i => w995284 (hG i)
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.w817967 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.w817967, w950729, show w561525.up (0 : w920138 g k) = 0 from rfl,
      w561525.w488219, smul_zero]
  obtain ⟨y, hy, y₀⟩ := w079990 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ w140197 Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (w278148 p.1) (w278148 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.w817967, t'.w817967] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [w585264 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        w585264 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [w585264 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.w817967 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [w585264 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [w585264 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    w585264 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem w309993 (t : Y.w124139 e c) {s : RingAut w340002} {σ : w807688.v050344 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : w920138 g k}
    (h : Y.action σ (Y.cover.map (w278148 l)) = Y.cover.map (w278148 l')) : c.w891620 s l l' := by
  obtain ⟨a, ha⟩ := w107686.1 h
  simp only [t.w817967, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem w838412.w085877 (v : c.v225906 K n) (v' : c'.v225906 K n') (dvd : q ∣ k) (t : Y.w124139 e c)
    (t' : Y'.w124139 e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.w920197 Y' U) (h' : Y'.w920197 Y U.symm)
    (w382262 : ∃ G, Y.w581457 Y' d (Y.v076777 Y' U) G) (w502181 : ∃ G, Y'.w581457 Y d (Y'.v076777 Y U.symm) G) :
    c.w403563 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := w988702 (g := g) k₀
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  refine ⟨w140197 Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, w735740 v dvd t t' h w382262, ?_⟩
  · have z : w278148 (0 : w920138 g k) = 0 := by
      rw [w950729, show w561525.up (0 : w920138 g k) = 0 from rfl, w561525.w488219, smul_zero]
    simp [w140197, z]
  · obtain ⟨l, h₁, h₂⟩ := w465916 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := w465916 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := w239205.T.w944604 e s.1
    let τ : w807688.v050344 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * w019135 g k) • Y.action τ (Y.cover.map (w278148 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := w137186 k₀ dvd z
    obtain ⟨l', hl'⟩ := w137186 k₀ dvd (h.v246168 (hl ▸ z))
    have act := h.action τ (16 * w019135 g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, w309993 t hσ hl.symm,
      w309993 t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [w498780 h h']
    exact w735740 v' dvd t' t h' w502181

end w595962
