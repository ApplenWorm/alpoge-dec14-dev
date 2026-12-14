import P.M49330

namespace w595962

open w242173.K Matrix w807688 MvPolynomial w051455

variable {K : w870640} {e : w340002 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : w051455 g q m C (v050344 (e '' K))} {Y' : w051455 g q m' C' (v050344 (e '' K))} {c : w838412 g k m}
  {c' : w838412 g k m'}

theorem w838412.v926264.symm {S} (h : c.v926264 c' K q d S) : c'.v926264 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, w050415, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := w050415 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem w950729 (l : w920138 g k) :
    w278148 l = ((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w502884 (w561525.up l) := by
  rw [w278148, v422919, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem w068783 {l : w920138 g k} (h : w561525.up l = 0) : w278148 l = 0 := by
  rw [w950729, h, w561525.w488219, smul_zero]

private theorem w699950 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : w920138 g k}
    (h : ∃ t, w561525.up l' = 2 • (w561525.up l + (8 * k * w019135 g k) • t)) :
    Y.cover.map (w278148 l') = 2 • Y.cover.map (w278148 l) := by
  obtain ⟨t, h⟩ := h
  rw [w165343 k₀ hq (x := 2 • w561525.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    w950729, smul_comm 2, show w502884 (2 • w561525.up l) = 2 • w502884 (w561525.up l) from map_nsmul (w089635 g) 2 _]

private theorem w624520 (t : Y.w124139 e c) {σ : w807688.v050344 (e '' K)} {s : RingAut w340002}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : w920138 g k} (h : c.w891620 s l l') :
    Y.action σ (Y.cover.map (w278148 l)) = Y.cover.map (w278148 l') :=
  w107686.2 ((w737193 (w882237 _)).2 fun i j => by
    simp only [t.w817967, hs, ← map_mul, h i j])

private theorem w992701 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : w920138 g k, (∃ t, w561525.up l = q • t) → Y.cover.map (w278148 l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : w019135 g k = q * (16 * q * R.factorial * (u * w100696 g (16 * k))) := by
    rw [w019135]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (w884518.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.w175774.isTheta i).v262091) hQ).w553762 Y.cover.w499241 (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := w561525.v040221 (m := 16 * k * w019135 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : w561525.up b = q • l + (16 * k * w019135 g k) • (-l') := by
    rw [zero_add b, show w561525.up (0 : w920138 g k) = 0 by ext <;> simp [w561525.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (w165343 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v w573381 => ⟨l + (16 * v * w019135 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [w573381]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [w817967, show w502884 (q • l) = q • w502884 l from map_nsmul (w089635 g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, v422919, hM]
  congr 2
  push_cast
  field_simp

theorem w838412.v926264.w465498 {S} (h : c.v926264 c' K q d S) (v : c.v225906 K n)
    (dvd : q * q * (w289046 g q d).factorial ∣ k) (t : Y.w124139 e c) (t' : Y'.w124139 e c') :
    Y.w127666 Y' d ((fun p => (Y.cover.map (w278148 p.1), Y'.cover.map (w278148 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, w050415, ⟨w623496, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [w068783, z₁, z₂]⟩, ?_, fun σ => ?_, w992701 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (w699950 v.ne_zero hq u) (w699950 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := w239205.T.w488465 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := w050415 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (w624520 t hs u).symm (w624520 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := w623496 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => w458396 fun μ => e (G i μ)
  have table (l i) : eval (Y.w817967 (w278148 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.w817967, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← w068783 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := w075864.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := w075864.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (w737193 (x := fun i => eval (Y.w817967 (w278148 p.1)) (Q i))
    (Y'.w882237 (w278148 p.2))).2 fun i j => by
      simp only [table, t'.w817967, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.w817967 a = _ from _root_.funext hκ, w119904 (hQ i), hu, hκ']
  ring

end w595962
