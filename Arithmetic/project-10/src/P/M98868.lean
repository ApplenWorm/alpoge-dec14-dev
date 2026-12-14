module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w704769 (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem w145991 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0) (w207071 : V.b₄ = 0) (w788767 : V.b₆ = 0) :
    V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [b₄, ha₃] at w207071
  rw [b₆, ha₃] at w788767
  have h₄ : (2 : F) * V.a₄ = 0 := by linear_combination w207071
  have h₆ : (2 : F) ^ 2 * V.a₆ = 0 := by linear_combination w788767
  simpa [h2] using And.intro h₄ h₆

private theorem w045546 {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0)
    (hb₂ : V.b₂ = 0) (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [c₄, hb₂] at hc
  rw [Δ, hb₂] at hΔ
  have w207071 : V.b₄ = 0 := by
    have h : (2 : F) ^ 3 * 3 * V.b₄ = 0 := by linear_combination -hc
    simpa [h2, h3] using h
  have w788767 : V.b₆ = 0 := by
    have h : (3 : F) ^ 3 * V.b₆ ^ 2 = 0 := by linear_combination -hΔ - 8 * V.b₄ ^ 2 * w207071
    simpa [h3] using h
  exact w145991 h2 ha₃ w207071 w788767

private def w505332 (V : WeierstrassCurve (ZMod p)) : Prop :=
  ∃ C : VariableChange (ZMod p), C.u = 1 ∧
    (C • V).a₃ = 0 ∧ (C • V).a₄ = 0 ∧ (C • V).a₆ = 0 ∧ (C • V).b₂ = 0

private theorem w586981 (V : WeierstrassCurve (ZMod 2)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : w505332 V := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 12 * V.b₄ * h2
  rw [hb₂] at hΔ
  have w788767 : V.b₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination -hΔ - (4 * V.b₄ ^ 3 + 13 * V.b₆ ^ 2) * h2
  have ha₁ : V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₂] at hb₂
    linear_combination hb₂ - 2 * V.a₂ * h2
  have ha₃ : V.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₆] at w788767
    linear_combination w788767 - 2 * V.a₆ * h2
  obtain ⟨t, ht⟩ : ∃ t, t = V.a₆ + V.a₄ ^ 2 + V.a₄ ^ 2 * V.a₂ + V.a₄ ^ 3 := ⟨_, rfl⟩
  have w893911 : V.a₄ ^ 2 = V.a₄ := ZMod.pow_card _
  have w261015 : t ^ 2 = t := ZMod.pow_card _
  refine ⟨⟨1, V.a₄, 0, t⟩, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₃, variableChange_a₄, variableChange_a₆, variableChange_b₂,
      inv_one, Units.val_one, one_pow, one_mul]
  · linear_combination ha₃ + V.a₄ * ha₁ + t * h2
  · linear_combination 3 * w893911 + (2 * V.a₄ + V.a₄ * V.a₂) * h2 - t * ha₁
  · linear_combination -w261015 - t * ha₃ - V.a₄ * t * ha₁ - ht
  · linear_combination hb₂ + 6 * V.a₄ * h2

private theorem w438808 (V : WeierstrassCurve (ZMod 3)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : w505332 V := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 8 * V.b₄ * h3
  rw [hb₂] at hΔ
  have w207071 : V.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 <| by
    linear_combination hΔ + (3 * V.b₄ ^ 3 + 9 * V.b₆ ^ 2) * h3
  have hF : V.b₆ ^ 3 = V.b₆ := ZMod.pow_card _
  set C : VariableChange (ZMod 3) := ⟨1, -V.b₆, 0, V.a₃ - V.b₆ * V.a₁⟩ with hC
  have w141669 : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination (V.a₃ - V.b₆ * V.a₁) * h3
  have w611302 : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hb₂ - 4 * V.b₆ * h3
  have w924085 : (C • V).b₄ = 0 := by
    simp only [hC, variableChange_b₄, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination w207071 - V.b₆ * hb₂ + 2 * V.b₆ ^ 2 * h3
  have w596228 : (C • V).b₆ = 0 := by
    simp only [hC, variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hF - 2 * V.b₆ * w207071 + V.b₆ ^ 2 * hb₂ - V.b₆ ^ 3 * h3
  obtain ⟨h₄, h₆⟩ := w145991 (by decide) w141669 w924085 w596228
  exact ⟨C, rfl, w141669, h₄, h₆, w611302⟩

private theorem w782963 (hp : 5 ≤ p) (V : WeierstrassCurve (ZMod p))
    (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : w505332 V := by
  have w713276 {n : ℕ} (h0 : 0 < n) (hn : n < 5) : (n : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).1 h)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast w713276 (n := 2) (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast w713276 (n := 3) (by norm_num) (by norm_num)
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) h3
  set C : VariableChange (ZMod p) :=
    ⟨1, -V.b₂ / 12, 0, -(V.a₃ - V.b₂ / 12 * V.a₁) / 2⟩ with hC
  have w141669 : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have w611302 : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hc' : (C • V).c₄ = 0 := by rw [variableChange_c₄, hc, mul_zero]
  have w870431 : (C • V).Δ = 0 := by rw [variableChange_Δ, hΔ, mul_zero]
  obtain ⟨h₄, h₆⟩ := w045546 h2 h3 w141669 w611302 hc' w870431
  exact ⟨C, rfl, w141669, h₄, h₆, w611302⟩

private theorem w871008 (V : WeierstrassCurve (ZMod p)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : w505332 V := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact w586981 V hc hΔ
  rcases eq_or_ne p 3 with rfl | h3
  · exact w438808 V hc hΔ
  have := (Fact.out : p.Prime).two_le
  exact w782963 (by omega) V hc hΔ

theorem w769958 : w630730 := by
  intro p _ W hΔ hc
  rw [w704769] at hΔ hc
  obtain ⟨C, hu, h₃, h₄, h₆, h₂⟩ := w871008 (W.map PadicInt.toZMod)
    (by rwa [map_c₄]) (by rwa [map_Δ])
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.r
  obtain ⟨s, hs⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.s
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.t
  have w428092 : ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).map PadicInt.toZMod =
      C • W.map PadicInt.toZMod := by
    rw [← map_variableChange]
    congr 1
    ext <;> simp [VariableChange.map, hu, hr, hs, ht]
  refine ⟨_, ⟨r, s, t, rfl⟩, ?_⟩
  simp only [w233671, w704769, ← map_a₃, ← map_a₄, ← map_a₆, ← map_b₂,
    w428092]
  exact ⟨h₃, h₄, h₆, h₂⟩

end w387988.w007212
