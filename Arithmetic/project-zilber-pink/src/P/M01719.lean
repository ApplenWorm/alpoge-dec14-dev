import Mathlib
import P.M28223
import P.M66642
import P.M62824
import P.M56924
import P.M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w891485

noncomputable section

def w580932 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), w825720 W l → w434398 W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : v885827 (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (w842246 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), w842246 l1 = ι l ∧
          Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (w842246 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def w464853 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    v818239 (φ x) = v818239 x

def w406416 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * v818239 l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def w932495 : Prop := w098713 → w588623 → U.w284696 → w580932 → w464853 → w406416 → w759330

def w068842 : Prop := v155653 → w759330 → w222283 → w678746 → w027670

def w075879 : Prop :=
  w098713 → w588623 → U.w284696 → w580932 → w464853 → w406416 → v155653 → w222283 → w678746 → w027670

open IntermediateField in
theorem w704905 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ v818239 x := by
  unfold v818239 NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem w211922 : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem w907897 : w932495 := by
  intro w300592 w942531 w531711 w493687 w950611 w757326 K _ _ W _ N l w068746 w672386 hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, w545927, K1, _, _, w842246, l1, r, w239942, hg, w110546⟩ := w493687 K W N l w068746 hst hN
  have w950397 : v818239 l1 = v818239 l := by
    rw [← w950611 K1 ℂ w842246 l1, w239942, w950611 _ ℂ ι l]
  have hnn : 0 ≤ v818239 l := w704905 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have w795411 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast w110546
  have w751008 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg w751008
  have w744108 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have w911673 := w211922
  have hH : 26 ≤ 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [w744108]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * v818239 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (w139480 (Module.finrank ℚ K) (v818239 l) N : ℝ) := Nat.le_ceil _
  have w767044 : v750528 l1 Λ.N = 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [v750528, w950397, w545927]
  generalize hℓ : w139480 (Module.finrank ℚ K) (v818239 l) N = ℓ at hceil ⊢
  have w376187 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have w006114 : 46000 ≤ ℓ := by exact_mod_cast w376187
  have w850987 : 1000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ ℓ := by
    rw [w767044]; nlinarith
  have w774704 : Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N := by
    have := w757326 (ι l) Λ K1 w842246 l1 r w239942 hg
    rw [w767044]; rw [w545927, w950397] at this
    rw [w744108]; linarith
  obtain ⟨F, hF0, w591794, w612022⟩ := w300592 (ι l) Λ ℓ K1 w842246 l1 r w239942 hg w774704 w850987 w006114
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have w196744 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have w455903 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < w407988 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (w591794 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have w706694 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra w713276
    exact w672386 (w531711 K W l w068746 ι Λ.L1 Λ.w924319 β hβ fun n hn => w713276 ⟨n, hn⟩)
  have w512847 := w942531 (ι l) Λ (w407988 ℓ) (w445784 ℓ) (w272052 ℓ (by omega)) _ w196744 w455903 w612022 w706694
  rw [w545927] at w512847
  exact w512847.trans (v827238 ℓ (by omega))

theorem w418218 : w068842 := fun hS hI hL hB => hS hI hL hB

theorem w016381 : w075879 := fun hA w512847 hU hL hH hR hS w482950 w489823 =>
  w418218 hS (w907897 hA w512847 hU hL hH hR) w482950 w489823

end

end w733392.w556726.w891485
