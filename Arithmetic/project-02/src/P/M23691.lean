module
public import P.M26425
public import P.M65979

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module w596018

attribute [-instance] w596018.v398430

theorem w900809 (w064394 : w122302) (w361493 : w045310) :
    w628910 w380778 :=
  fun y => ⟨w064394 y, w361493 y⟩

private theorem w293640 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.w647290 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem w989213 (w834490 : w628910 w380778)
    (w092569 : ∀ i,
      w481650.w670745 w380778 0 (w463685 i))
    (w395855 : w612364) (w694869 : w922717) (w527068 : w682927)
    (w479898 : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : w481650.v294081 F)
      (s : w481650.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ w481650.K s = w144015 →
      P.iso ((w481650.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ w380778.support)
    (hRoot : w650928) (w788521 : w512217) (w513558 : w671060) :
    w047032 := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have w243573 : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε w243573
  have w131525 : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, w512847, hB⟩ :=
    hV ℚ w481650 w380778 w834490 0 1 w463685 w092569 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z w512847
  refine ⟨max ((1 + ε) * C) (w387988.w155489 f + Real.log 2), ?_⟩
  intro F _ _ w795580 x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := w694869 F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with w705032
  have hξ : algebraMap L F ξ = x := rfl
  have w218222 : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have w512697 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have w774704 : w351061.ht x = w351061.ht ξ := by rw [← hξ]; exact w387988.w428660 ξ
  have hnn : 0 ≤ w351061.w647290 x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (w293640 x) (div_nonneg (w441119 F) (Nat.cast_nonneg _))
  have w137697 : w351061.ht x ≤ (1 + ε) * (w351061.w647290 x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (w387988.w155489 f + Real.log 2) := by
    by_cases w144009 : P.pt ∈ Z
    · have hr := hf L P s hs w144009
      rw [hPx] at hr
      have hb := w387988.w887298 (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (w387988.w155489 f + Real.log 2)
      nlinarith
    · have w883164 := w479898 L P s ξ hs hPx w218222 w512697
      obtain ⟨hy, hz⟩ := w527068 L P s ξ hs hPx
      have w718289 : finrank ℚ L ≤ d := by
        rw [← w795580]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L w718289 P w144009 w883164 ![1, ξ] ![1, ξ] hy hz
      have hc := w395855 L ξ w218222 w512697
      have ht := w513558 L F ξ w218222 w512697
      rw [hξ, w795580] at ht
      simp only [discr_rat] at key
      have w445726 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have w599640 : w351061.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (w481650.M + 1) → L) /
          (finrank ℚ L : ℝ) = w351061.ht ξ := by
        rw [w599640]
        exact congrArg (· / (finrank ℚ L : ℝ)) (w788521 L ξ)
      have w837062 : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          w351061.ht ξ := by
        rw [w599640]
        exact congrArg (· / (finrank ℚ L : ℝ)) (w788521 L ξ)
      rw [hH, w837062] at key
      have h2 : (1 - ε') * w351061.ht ξ ≤ w351061.w647290 x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [w131525] at h2
      have h3 : w351061.ht ξ ≤ (1 + ε) * (w351061.w647290 x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ w243573] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (w387988.w155489 f + Real.log 2)
      nlinarith
  exact w137697

theorem w036536 (s₁ : w552871) (s₂ : w065345)
    (s₃ : w913746) (s₄ : w022467)
    (s₅ : w971443) (s₆ : w456917)
    (s₇ : w423836) (s₈ : w634500)
    (w784225 : w280301) (w827500 : w682927) (w661236 : w188915)
    (s₁₂ : w539711) (w766268 : w512217) (w687841 : w671060) :
    w047032 :=
  have w214820 : w396210 := s₄ (s₃ s₁)
  w989213 (w900809 (s₂ s₁) (s₅ s₁ w214820)) (s₆ w214820)
    (s₈ (s₇ w214820)) (w784225 s₁) w827500 (w661236 w214820) (s₁₂ s₁) w766268 w687841

end w439130.V.w052580
