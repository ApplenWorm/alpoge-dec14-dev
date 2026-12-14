module
public import P.M05031

@[expose] public section

namespace w387988

open WeierstrassCurve

open Classical in
private lemma w645082 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* F)
    (α β : F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hα : α ≠ 0) (hαβ : β ^ 2 = α ^ 3)
    (h₄ : W.a₄ = α ^ 2 * σ W.a₄) (h₆ : W.a₆ = α ^ 3 * σ W.a₆) {x y : F}
    (h : W.toAffine.Nonsingular x y) : W.toAffine.Nonsingular (α * σ x) (β * σ y) := by
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hα (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [← hαβ]; ring))
  rw [Affine.nonsingular_iff, Affine.equation_iff] at h ⊢
  rw [h₁, h₂, h₃] at h ⊢
  obtain ⟨he, hn⟩ := h
  have w671154 : σ y ^ 2 = σ x ^ 3 + σ W.a₄ * σ x + σ W.a₆ := by
    have := congrArg σ he
    simp only [map_add, map_mul, map_pow, zero_mul, add_zero] at this
    linear_combination this
  refine ⟨by linear_combination α ^ 3 * w671154 + σ y ^ 2 * hαβ - α * σ x * h₄ - h₆, ?_⟩
  rcases hn with hn | hn
  · left
    intro hc
    apply hn
    have h0 : α ^ 2 * σ (3 * x ^ 2 + W.a₄) = 0 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination -hc - (h₄ : W.toAffine.a₄ = α ^ 2 * σ W.a₄)
    have w918091 : σ (3 * x ^ 2 + W.a₄) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hα)
    have w737427 : 3 * x ^ 2 + W.a₄ = 0 := σ.injective (by rw [w918091, map_zero])
    linear_combination -w737427
  · right
    intro hc
    apply hn
    have h0 : β * σ (2 * y) = 0 := by
      simp only [map_mul, map_ofNat]
      linear_combination hc
    have w918091 : σ (2 * y) = 0 := (mul_eq_zero.mp h0).resolve_left hβ
    have w737427 : 2 * y = 0 := σ.injective (by rw [w918091, map_zero])
    linear_combination w737427

open Classical in
private noncomputable def w988931 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* F)
    (α β : F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hα : α ≠ 0) (hαβ : β ^ 2 = α ^ 3)
    (h₄ : W.a₄ = α ^ 2 * σ W.a₄) (h₆ : W.a₆ = α ^ 3 * σ W.a₆) :
    W.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (α * σ x) (β * σ y) (w645082 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ h)

open Classical in
private lemma w440221 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* F)
    (α β : F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hα : α ≠ 0) (hαβ : β ^ 2 = α ^ 3)
    (h₄ : W.a₄ = α ^ 2 * σ W.a₄) (h₆ : W.a₆ = α ^ 3 * σ W.a₆) (P Q : W.toAffine.Point) :
    w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ (P + Q) =
      w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ P + w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ Q := by
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hα (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [← hαβ]; ring))
  have w647274 : ∀ x y : F, W.toAffine.negY x y = -y := fun x y => by
    simp [Affine.negY, h₁, h₃]
  have w567319 : ∀ x y : F, W.toAffine.negY (α * σ x) (β * σ y) = β * σ (W.toAffine.negY x y) :=
    fun x y => by rw [w647274, w647274, map_neg]; ring
  rcases P with _ | ⟨x₁, y₁, h₁'⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂'⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ (_ + _) =
      Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (fun x => α * σ x) hxy.1) ?_).symm
    rw [w567319, hxy.2]
  · have hxy' : ¬(α * σ x₁ = α * σ x₂ ∧
        β * σ y₁ = W.toAffine.negY (α * σ x₂) (β * σ y₂)) := by
      rintro ⟨hx, hy⟩
      have hx' : x₁ = x₂ := σ.injective (mul_left_cancel₀ hα hx)
      rw [w567319] at hy
      exact hxy ⟨hx', σ.injective (mul_left_cancel₀ hβ hy)⟩
    have w784412 : W.toAffine.slope (α * σ x₁) (α * σ x₂) (β * σ y₁) (β * σ y₂) =
        β / α * σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun hy => hxy ⟨rfl, hy⟩
        obtain rfl := Affine.Y_eq_of_Y_ne h₁'.1 h₂'.1 rfl hy
        have hy' : β * σ y₁ ≠ W.toAffine.negY (α * σ x₁) (β * σ y₁) := by
          rw [w567319]
          exact fun h => hy (σ.injective (mul_left_cancel₀ hβ h))
        rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, w647274, w647274]
        rw [w647274] at hy
        have hd : y₁ - -y₁ ≠ 0 := sub_ne_zero.mpr hy
        have hd' : σ y₁ - -σ y₁ ≠ 0 := by
          rw [← map_neg, ← map_sub]
          exact fun h => hd (σ.injective (by rw [h, map_zero]))
        have hden : β * σ y₁ - -(β * σ y₁) = β * (σ y₁ - -σ y₁) := by ring
        have hnum : 3 * (α * σ x₁) ^ 2 + 2 * W.toAffine.a₂ * (α * σ x₁) + W.toAffine.a₄ -
            W.toAffine.a₁ * (β * σ y₁) = α ^ 2 * σ (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ +
              W.toAffine.a₄ - W.toAffine.a₁ * y₁) := by
          simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
          rw [h₁, h₂]
          simp only [map_zero, zero_mul, mul_zero, sub_zero, add_zero]
          linear_combination (h₄ : W.toAffine.a₄ = α ^ 2 * σ W.a₄)
        rw [hden, hnum, map_div₀, show σ (y₁ - -y₁) = σ y₁ - -σ y₁ by rw [map_sub, map_neg]]
        have hβα : β / α = α ^ 2 / β := by
          rw [div_eq_div_iff hα hβ]
          linear_combination hαβ
        rw [hβα]
        field_simp
      · have hx' : α * σ x₁ ≠ α * σ x₂ :=
          fun h => hx (σ.injective (mul_left_cancel₀ hα h))
        have hd : σ x₁ - σ x₂ ≠ 0 := by
          rw [← map_sub]
          exact fun h => hx (sub_eq_zero.mp (σ.injective (by rw [h, map_zero])))
        rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx, map_div₀, map_sub, map_sub]
        field_simp
    change w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ (_ + _) =
      Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, w784412]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, h₁, h₂, h₃, map_add,
      map_sub, map_mul, map_pow, map_neg, zero_mul, add_zero, sub_zero]
    constructor
    · field_simp
      linear_combination -(σ (W.toAffine.slope x₁ x₂ y₁ y₂)) ^ 2 * hαβ
    · field_simp
      linear_combination (σ (W.toAffine.slope x₁ x₂ y₁ y₂)) ^ 3 * hαβ

open Classical in
theorem w005441 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* F)
    (α β : F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hα : α ≠ 0) (hαβ : β ^ 2 = α ^ 3)
    (h₄ : W.a₄ = α ^ 2 * σ W.a₄) (h₆ : W.a₆ = α ^ 3 * σ W.a₆) :
    ∃ ψ : W.toAffine.Point →+ W.toAffine.Point, ∀ P, P ≠ 0 →
      ψ P ≠ 0 ∧ (ψ P).xRep 0 = α * σ (P.xRep 0) := by
  refine ⟨{ toFun := w988931 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆
            map_zero' := rfl
            map_add' := w440221 W σ α β h₁ h₂ h₃ hα hαβ h₄ h₆ }, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · refine ⟨Affine.Point.some_ne_zero _, ?_⟩
    change (Affine.Point.some _ _ _).xRep 0 = _
    simp [Affine.Point.xRep_some]

open Classical in
theorem w509725 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* F)
    (α : F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hα : α ^ 6 = 1)
    (h₄ : W.a₄ = α ^ 2 * σ W.a₄) (h₆ : W.a₆ = α ^ 3 * σ W.a₆) (p : ℕ) (P P' : W.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • P').xRep 0 = α * σ ((k • P).xRep 0)) :
    w213862 W p P' = σ (w213862 W p P) := by
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, h₁, h₂]
  have w207071 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, h₁, h₃]
  have w788767 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, h₃]
  have hc₄ : W.c₄ = α ^ 2 * σ W.c₄ := by
    rw [WeierstrassCurve.c₄, hb₂, w207071]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero]
    linear_combination -48 * h₄
  have hΔ : σ W.Δ = W.Δ := by
    rw [WeierstrassCurve.Δ, hb₂, w207071, w788767]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg, map_zero]
    linear_combination (64 * (W.a₄ ^ 2 + W.a₄ * α ^ 2 * σ W.a₄ + α ^ 4 * σ W.a₄ ^ 2)) * h₄ +
      432 * (W.a₆ + α ^ 3 * σ W.a₆) * h₆ + (64 * σ W.a₄ ^ 3 + 432 * σ W.a₆ ^ 2) * hα
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P').xRep 0 ^ 2 + W.b₂ * (k • P').xRep 0 + W.b₄) =
      α ^ 2 *
        σ (∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk, hb₂, w207071]
    simp only [map_add, map_mul, map_pow, map_ofNat, zero_mul, add_zero]
    linear_combination 2 * h₄
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • P').xRep 0) =
      (α ^ 3) ^ (Finset.Ico 1 p).card * σ (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • P).xRep 0)) := by
    rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp only [w526547, hb₂, w207071, w788767, map_add, map_mul, map_pow, map_ofNat, zero_mul, add_zero]
    linear_combination 4 * α * σ ((k • P).xRep 0) * h₄ + 4 * h₆
  have w021902 : ((α ^ 3) ^ (Finset.Ico 1 p).card) ^ 2 = 1 := by
    calc ((α ^ 3) ^ (Finset.Ico 1 p).card) ^ 2 = (α ^ 6) ^ (Finset.Ico 1 p).card := by ring
      _ = 1 := by rw [hα, one_pow]
  have key : ∀ (A B D : F) (m : ℕ), ((α ^ 3) ^ m) ^ 2 = 1 →
      (α ^ 2 * A) ^ 3 * (((α ^ 3) ^ m * B) ^ 2 / D ^ (p - 1)) / D =
        A ^ 3 * (B ^ 2 / D ^ (p - 1)) / D := by
    intro A B D m hm
    rw [mul_pow, mul_pow, hm, show (α ^ 2) ^ 3 = α ^ 6 by ring, hα]
    ring
  unfold w213862 w546650
  rw [hsum, w728137]
  conv_lhs => rw [hc₄, mul_left_comm 120 (α ^ 2), ← mul_add, key _ _ _ _ w021902]
  simp only [map_div₀, map_mul, map_pow, map_add, map_ofNat, hΔ]

open Classical in
private lemma w692013 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have w357838 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, w357838, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma w836850 {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have w245098 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, w245098⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at w245098
    exact h0 w245098.symm

open Classical in
theorem w876149 {F : Type} [Field F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : w213862 W p Q = w213862 W p P := by
  have w172296 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (w692013 hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [w836850 hp hQ, w836850 hp hP, w172296]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl w794563
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) w794563
  have hsum : ∀ g : W.toAffine.Point → F,
      ∑ k ∈ Finset.Ico 1 p, g (k • Q) = ∑ k ∈ Finset.Ico 1 p, g (k • P) := by
    intro g
    rw [← Finset.sum_image (f := g) (hinj Q hQ), ← Finset.sum_image (f := g) (hinj P hP), himage]
  have w728137 : ∀ g : W.toAffine.Point → F,
      ∏ k ∈ Finset.Ico 1 p, g (k • Q) = ∏ k ∈ Finset.Ico 1 p, g (k • P) := by
    intro g
    rw [← Finset.prod_image (f := g) (hinj Q hQ), ← Finset.prod_image (f := g) (hinj P hP),
      himage]
  unfold w213862 w546650
  rw [hsum (fun R => 6 * R.xRep 0 ^ 2 + W.b₂ * R.xRep 0 + W.b₄),
    w728137 (fun R => w526547 W (R.xRep 0))]

end w387988
