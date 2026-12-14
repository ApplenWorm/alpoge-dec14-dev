import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G

open NumberField IsDedekindDomain

noncomputable section

def w667953 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * v818239 x

def w811191 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    v818239 (φ x) = v818239 x

def w532585 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem w851098 : w667953 := w373690

theorem w987207 : w811191 := w223337

theorem w213864 : w532585 := w003087

def w335640 {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def w799785 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.w291968 y q) ≤ Height.logHeight (w335640 y) + Height.logHeight (w335640 q)

def w041326 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    v818239 (1 - x) ≤ v818239 x + Real.log 2 ∧ v818239 x⁻¹ = v818239 x

def w059246 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.w034681 w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.w034681 w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.w034681 w x < 1 → Core.w034681 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.w034681 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.w034681 w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.w034681 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.w034681 w x = 1)

def w155063 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ w548667 : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective w548667 ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), w548667 w x = Core.w034681 w x

def w022137 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (w579066 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.w034681 w (φ x) = Core.w034681 w579066 x ^ c

def w897831 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.w034681 w (φ x) = Core.w034681 v x ^ c

def w841307 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.w034681 w (φ x) = Core.w034681 v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (w354588 : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, w354588 (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.w034681 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), w354588 x = (k : WithTop ℤ) →
        Core.w034681 w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def w305123 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def w490844 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ w475315 F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      w475315 F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def w577028 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * w475315 E t ≤ (Module.finrank ℚ F : ℝ) * w475315 F (φ t)

def w655447 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w579066 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.w034681 w (φ x) = Core.w034681 w579066 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.v621234 w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.v621234 w579066 y q T

def w537776 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (w767388 (fun i => φ (y i)) ↔ w767388 y) ∧ (Core.w426908 (fun i => φ (y i)) M ↔ Core.w426908 y M)

def w442744 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    v818239 (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * v818239 t + Real.log 6912

end

end w733392.G
