module
public import P.M89225

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace w874962

section w930170

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem w298424 : w698702 w (1 : L) = 0 := by
  simp [w698702]

theorem w241310 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x * y) = w698702 w x + w698702 w y := by
  unfold w698702
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem w978745 {x : L} (hx : x ≠ 0) (n : ℕ) : w698702 w (x ^ n) = n * w698702 w x := by
  induction n with
  | zero => simp [w298424]
  | succ n ih =>
    rw [pow_succ, w241310 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w747972 {x : L} (hx : x ≠ 0) : w698702 w x⁻¹ = -w698702 w x := by
  have h := w241310 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w298424] at h
  omega

theorem w411452 (x : L) : w698702 w (-x) = w698702 w x := by
  unfold w698702
  rw [Valuation.map_neg]

theorem w158571 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    w698702 w (∏ i ∈ s, f i) = ∑ i ∈ s, w698702 w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [w298424]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w241310 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w092171 (n : ℕ) : 0 ≤ w698702 w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold w698702
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem w306749 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (w698702 w x) (w698702 w y) ≤ w698702 w (x + y) := by
  have w573381 := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold w698702
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at w573381
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 w573381
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at w573381
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 w573381
    exact le_trans (min_le_left _ _) (by omega)

theorem w305911 {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ w698702 w x < w698702 w y) :
    x + y ≠ 0 ∧ w698702 w (x + y) = w698702 w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold w698702 at hlt
  have w573381 : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) w573381
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold w698702
    rw [heq]

def w068821 (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * w698702 w x

variable {w}

theorem w068821.mono {m n : ℤ} {x : L} (h : w068821 w m x) (hnm : n ≤ m) : w068821 w n x :=
  h.imp_right fun h => by omega

theorem w068821.add {m : ℤ} {x y : L} (hx : w068821 w m x) (hy : w068821 w m y) :
    w068821 w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := w306749 w hx0 hy0 hxy
  right
  rcases min_choice (w698702 w x) (w698702 w y) with hm | hm <;> rw [hm] at h <;> omega

theorem w068821.v480196 {m : ℤ} {x : L} (hx : w068821 w m x) : w068821 w m (-x) := by
  unfold w068821 at hx ⊢
  rwa [neg_eq_zero, w411452]

theorem w068821.v121055 {m : ℤ} {x y : L} (hx : w068821 w m x) (hy : w068821 w m y) :
    w068821 w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.v480196

theorem w068821.mul {m n : ℤ} {x y : L} (hx : w068821 w m x) (hy : w068821 w n y) :
    w068821 w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [w068821, hx0]
  by_cases hy0 : y = 0
  · simp [w068821, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [w241310 w hx0 hy0]
  omega

theorem w068821.v231634 {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ w698702 w c = 0)
    (hx : w068821 w m x) : w068821 w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [w068821, hx0]
  right
  rw [w241310 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem w018442 (h2 : w698702 w (2 : L) = 0) (h3 : w698702 w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ w698702 w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [w241310 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    w978745 w two_ne_zero, w978745 w three_ne_zero, h2, h3]
  simp

theorem w457840 {c : L} (hc : c ≠ 0 ∧ w698702 w c = 0) : c⁻¹ ≠ 0 ∧ w698702 w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [w747972 w hc.1, hc.2, neg_zero]⟩

end w930170

section w897473

theorem w259046 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    w526547 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [w526547, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem w408175 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem w105150 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      w526547 W (P.xRep 0) + w526547 W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, w526547, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem w502784 {W : WeierstrassCurve L} {T : w316265 W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, w465311 W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [w465311, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem w468909 (W : WeierstrassCurve L) (x : L) :
    w526547 (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (w526547 W x) := by
  simp [w526547, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end w897473

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem w449418 {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    w698702 w (2 : L) = 0 ∧ w698702 w (3 : L) = 0 ∧ w698702 w (p : L) = 0 := by
  have w258551 : w698702 w (6 * p : L) = 0 := by
    unfold w698702
    rw [hw]
    simp
  have w570428 := w092171 (L := L) w 2
  have w074350 := w092171 (L := L) w 3
  have w951349 := w092171 (L := L) w p
  simp only [Nat.cast_ofNat] at w570428 w074350
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    w241310 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, w241310 w two_ne_zero three_ne_zero]
    at w258551
  omega

theorem w285186 (h2 : w698702 w (2 : L) = 0) (h3 : w698702 w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : w068821 w (2 * b) c₄) (hξ : w068821 w b ξ) :
    w068821 w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := w018442 h2 h3 (c := 4) 2 0 (by norm_num)
  have w832179 := w457840 (w018442 h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (w068821.v231634 u4 (((hξ.mul hξ).mul hξ).mono (by omega))).v121055
    (w068821.v231634 w832179 ((h4.mul hξ).mono (by omega)))

theorem w344205 (h2 : w698702 w (2 : L) = 0) (h3 : w698702 w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (w911673 : c₆ ≠ 0) (w535042 : w698702 w c₆ = b) (h4 : w068821 w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ w698702 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (w698702 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → w068821 w b ξ) := by
  have w234541 := w457840 (w018442 h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ w698702 w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 w234541.1) w911673, by
      rw [w241310 w (neg_ne_zero.2 w234541.1) w911673, w411452, w234541.2, w535042, zero_add]⟩
  by_cases hξ : w068821 w b ξ
  · have ht := w285186 h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨w713276, heq⟩ := w305911 w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨w713276, by rw [heq, hc.2], fun _ => hξ⟩
  · have w218222 : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * w698702 w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * w698702 w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨w698702 w ξ, h.symm⟩ hb
    have w474137 : w068821 w (3 * w698702 w ξ - 1) ξ := Or.inr (by omega)
    have u4 := w018442 h2 h3 (c := 4) 2 0 (by norm_num)
    have w832179 := w457840 (w018442 h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ w698702 w (4 * ξ ^ 3) = 3 * w698702 w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ w218222), by
        rw [w241310 w u4.1 (pow_ne_zero _ w218222), u4.2, w978745 w w218222]
        push_cast
        ring⟩
    have hc' : w068821 w (9 * w698702 w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : w068821 w (9 * w698702 w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((w068821.v231634 w832179 (h4.mul w474137).v480196).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨w713276, heq⟩ := w305911 w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨w713276, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem w657665 (h2 : w698702 w (2 : L) = 0) (h3 : w698702 w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ w698702 w (w420111 W)) (w658379 : ¬ (3 : ℤ) ∣ w698702 w W.Δ) :
    W.c₆ ≠ 0 ∧ w698702 w W.Δ = 2 * w698702 w W.c₆ ∧ w068821 w (2 * w698702 w W.c₆) W.c₄ := by
  have w148024 : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ w698702 w W.Δ < 3 * w698702 w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold w420111 at hj'
    rw [div_eq_mul_inv, w241310 w (pow_ne_zero _ h) (inv_ne_zero hΔ), w978745 w h,
      w747972 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show w698702 w W.Δ ≤ 3 * w698702 w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ w658379
  have w354106 := w018442 h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ w698702 w (-1728 * W.Δ) = w698702 w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 w354106.1) hΔ, by
      rw [w241310 w (neg_ne_zero.2 w354106.1) hΔ, w411452, w354106.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ w698702 w (-1728 * W.Δ) < w698702 w (W.c₄ ^ 3) := by
    rcases w148024 with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, w978745 w h0]
      push_cast
      exact h
  obtain ⟨w713276, heq⟩ := w305911 w hx.1 hy
  rw [← hrel] at w713276 heq
  have w911673 : W.c₆ ≠ 0 := fun h => w713276 (by rw [h]; ring)
  rw [w978745 w w911673, hx.2] at heq
  push_cast at heq
  refine ⟨w911673, by omega, ?_⟩
  rcases w148024 with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem w116392 {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : w698702 w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      w698702 w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (w698702 w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, w241310 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    w747972 w (pow_ne_zero _ hΔ), w978745 w hP, w978745 w hΔ, w158571 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end w874962

open w874962 in
theorem w896245 : w874962 := by
  intro hT _ L _ _ W p hΔ hp w729210 hfix w hw hj
  by_contra w658379
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, w683248⟩ := w449418 hp0 hw
  obtain ⟨w911673, hd, h4⟩ := w657665 h2 h3 hΔ hj w658379
  set b := w698702 w W.c₆ with w535042
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have w117693 : ∀ x : L, w526547 W x ≠ 0 ∧ w698702 w (w526547 W x) ≤ b ∧
      (w698702 w (w526547 W x) = b → w068821 w b (x + W.b₂ / 12)) := fun x => by
    rw [w259046]
    exact w344205 h2 h3 hb w911673 w535042.symm h4
  obtain ⟨e, he, w728137⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have w796801 : ∀ {T : w316265 W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : w316265 W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => w502784 fun σ => hfix T σ hT
  choose! w229205 hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : w316265 W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, w526547 W (w229205 (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have w502249 : ∀ T : w316265 W, p • T = 0 →
      w546650 (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have w870431 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have w723195 :
        ∏ k ∈ Finset.Ico 1 p, w526547 (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, w526547 W (w229205 (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (w796801 hT k), w468909]
    rw [w546650, w723195, w870431, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have w775088 : ∀ T : w316265 W, r T ≠ 0 ∧
      w698702 w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (w698702 w (w526547 W (w229205 (k • T))) - b) := by
    intro T
    rw [hr]
    exact w116392 (fun k => w526547 W (w229205 (k • T))) (fun k _ => (w117693 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← w728137, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (w502249 _ (hte v)).symm
  have hsum := congrArg (w698702 w) hL
  rw [w241310 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (w775088 _).1),
    w978745 w hp0, w683248, w158571 w _ _ (fun v _ => (w775088 _).1), w298424,
    Finset.sum_congr rfl fun v _ => (w775088 (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : w316265 W, ∀ k ∈ Finset.Ico 1 p,
      2 * (w698702 w (w526547 W (w229205 (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (w117693 (w229205 (k • T))).2.1
    omega
  have w579418 := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have w619423 : ∀ T : w316265 W, p • T = 0 → T ≠ 0 → w068821 w b (w229205 T + W.b₂ / 12) := by
    intro T hT w404670
    obtain ⟨v, rfl⟩ := he.2 T hT
    have w573381 : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => w404670 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (w579418 v w573381) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (w117693 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have w462405 : p • P = 0 := hPe ▸ hte _
  have w472461 : addOrderOf P = p := addOrderOf_eq_prime w462405 hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => w472461 ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have w322482 : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have w456717 : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases w408175 hP0 w322482 h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply w456717
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have w759487 := w105150 (W.baseChange (AlgebraicClosure L)) hP0 w322482 hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P w462405, hxL _ (w796801 w462405 2), hxL _ (w796801 w462405 3), w468909, w468909,
    hb₂] at w759487
  have w917277 : 2 * (w229205 P - w229205 (2 • P)) ^ 2 *
      (w229205 (3 • P) + w229205 P + 2 * w229205 P + 2 * w229205 (2 • P) + W.b₂ / 2) =
        w526547 W (w229205 P) + w526547 W (w229205 (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using w759487
  have w747348 := w619423 P w462405 hP0
  have w583709 := w619423 _ (w796801 w462405 2) w322482
  have w462446 := w619423 _ (w796801 w462405 3) w456717
  have w780697 := w018442 h2 h3 (c := 2) 1 0 (by norm_num)
  have w991243 := w018442 h2 h3 (c := 3) 0 1 (by norm_num)
  have w620295 := w457840 (w018442 h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := w068821.v231634 w780697 ((((w747348.v121055 w583709).mul (w747348.v121055 w583709)).mul
    ((w462446.add (w068821.v231634 w991243 w747348)).add (w068821.v231634 w780697 w583709))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ w698702 w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 w620295.1) w911673, by
      rw [w241310 w (neg_ne_zero.2 w620295.1) w911673, w411452, w620295.2, zero_add]⟩
  have w237121 := (w285186 h2 h3 h4 w747348).add (w285186 h2 h3 h4 w583709)
  obtain ⟨w713276, heq⟩ := w305911 w hc.1 (w237121.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((w229205 P + W.b₂ / 12 - (w229205 (2 • P) + W.b₂ / 12)) *
      (w229205 P + W.b₂ / 12 - (w229205 (2 • P) + W.b₂ / 12)) *
      (w229205 (3 • P) + W.b₂ / 12 + 3 * (w229205 P + W.b₂ / 12) + 2 * (w229205 (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (w229205 P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (w229205 P + W.b₂ / 12)) +
        (4 * (w229205 (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (w229205 (2 • P) + W.b₂ / 12))) by
    rw [w259046, w259046] at w917277
    linear_combination w917277] at hleft
  rcases hleft with h | h
  · exact w713276 h
  · rw [heq, hc.2] at h
    omega

end w439130.v262029.v131027
