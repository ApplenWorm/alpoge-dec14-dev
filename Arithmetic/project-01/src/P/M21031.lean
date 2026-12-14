import Mathlib
import P.M85954
import P.M45849

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w703862

open NumberField IsDedekindDomain

noncomputable section

theorem w669782 {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem w573670 {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (v574918 ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [w669782, w669782] at h
  unfold v574918
  rw [sq]
  exact h

theorem w628419 {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.w335640 y i)) = G.w335640 (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.w335640]

theorem w422040 {E : Type} [Field E] (y : Fin 5 → E) : G.w335640 y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.w335640] at this

theorem w834432 (w860088 : Core.Core) (w652941 : G.w799785) (w802460 : G.w537776)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (w253539 : Fin 5 → E) (w926297 : w767388 w253539) (ht : τ (w253539 0) ≠ ι (w253539 0)) (w496529 : ℕ) (w284538 : 1024 ≤ w496529)
    (hh : ¬ v818239 (w253539 0) ≤ (Core.w229605 w496529 : ℝ)) (w681908 : ¬ Core.w426908 w253539 (Core.w229605 w496529)) (w260298 : ℝ)
    (hB : Height.logHeight (G.w335640 w253539) / (Module.finrank ℚ E : ℝ) ≤ w260298)
    (P : Finset ℕ) (w579066 : ℕ → HeightOneSpectrum (𝓞 (v574918 ι τ))) (hinj : Set.InjOn w579066 P)
    (w463900 : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.w034681 (w579066 p) (v574918.right ι τ (w253539 0) - v574918.left ι τ (w253539 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.w229605 w496529,
      Core.v621234 (w579066 p) (fun i => v574918.left ι τ (w253539 i)) (fun i => v574918.right ι τ (w253539 i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (v574918 ι τ) : ℝ) * (2 * w260298 / w496529 + (Core.w229605 w496529 : ℝ)) := by
  classical
  set w616670 : Fin 5 → v574918 ι τ := fun i => v574918.left ι τ (w253539 i) with w726112
  set w338216 : Fin 5 → v574918 ι τ := fun i => v574918.right ι τ (w253539 i) with w674725
  have gy : w767388 w616670 := (w802460 E (v574918 ι τ) (v574918.left ι τ) w253539 0).1.mpr w926297
  have w430843 : w767388 w338216 := (w802460 E (v574918 ι τ) (v574918.right ι τ) w253539 0).1.mpr w926297
  have ht' : w338216 0 - w616670 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have w418463 : (0 : ℝ) < Module.finrank ℚ (v574918 ι τ) := by exact_mod_cast Module.finrank_pos
  have w177687 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < w496529 := by exact_mod_cast (show (0 : ℕ) < w496529 by omega)
  rcases w860088 (v574918 ι τ) w616670 w338216 gy w430843 ht' w496529 w284538 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show w616670 0 = v574918.left ι τ (w253539 0) from rfl, w733392.G.w987207] at h1
  · exfalso; exact w681908 ((w802460 E (v574918 ι τ) (v574918.left ι τ) w253539 _).2.mp h1)
  · have hS := h1 (P.image w579066) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have w722886 := w733392.G.w213864 E (v574918 ι τ) (v574918.left ι τ) (Fin 6) (G.w335640 w253539) (w422040 w253539)
    have hq3 := w733392.G.w213864 E (v574918 ι τ) (v574918.right ι τ) (Fin 6) (G.w335640 w253539) (w422040 w253539)
    rw [w628419] at w722886 hq3
    have h4 := w652941 (v574918 ι τ) w616670 w338216
    have w573381 : Height.logHeight (Core.w291968 w616670 w338216) / (Module.finrank ℚ (v574918 ι τ) : ℝ) ≤ 2 * w260298 := by
      rw [div_le_iff₀ w418463]
      have e1 : Height.logHeight (G.w335640 w616670) =
          Height.logHeight (G.w335640 w253539) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (v574918 ι τ) := by
        rw [← w722886, div_mul_cancel₀ _ w418463.ne']
      have e2 : Height.logHeight (G.w335640 w338216) =
          Height.logHeight (G.w335640 w253539) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (v574918 ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ w418463.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image w579066, Real.log (Core.w034681 w (w338216 0 - w616670 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum w463900
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ w418463] at hS
    have : Height.logHeight (Core.w291968 w616670 w338216) / (Module.finrank ℚ (v574918 ι τ) : ℝ) / (w496529 : ℝ) ≤
        2 * w260298 / w496529 := div_le_div_of_nonneg_right w573381 hK.le
    nlinarith

theorem w655862 {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section w203615

variable {F : Type} [Field F] [NumberField F]

theorem w694694 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.w034681 w (a + b) ≤ max (Core.w034681 w a) (Core.w034681 w b) := by
  rw [w365125.w818140, w365125.w818140, w365125.w818140]
  exact FinitePlace.add_le _ _ _

theorem w219683 (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.w034681 w (-a) = Core.w034681 w a :=
  AbsoluteValue.map_neg _ a

theorem w329122 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.w034681 w b = 1)
    (hab : Core.w034681 w (a - b) < 1) : Core.w034681 w a = 1 := by
  have h1 : Core.w034681 w a ≤ 1 := by
    have := w694694 w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.w034681 w a := by
    have := w694694 w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.w034681 w (b - a) < 1 := by rw [← neg_sub, w219683]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end w203615

end

end w733392.F.w703862
