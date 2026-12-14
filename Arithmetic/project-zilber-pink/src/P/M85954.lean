import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M81519
import P.M44476
import P.M11158
import P.M68368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w337748 {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) : G.w335640 (w219778 l C) = V.w966916 l C := by
  funext i
  fin_cases i <;> rfl

def w200760 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (w646443 W) ≤ 6 * Module.finrank ℚ K

def w328285 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ w646443 W) → (∑ᶠ S ∈ w571884 fr.lam (fr.w915899 N T n), g.eval (w972207 S)) ∈ w646443 W

def w143236 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (w064696 lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.w034681 v (ι lam) ≠ 1 ∨ Core.w034681 v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          w217070 w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.w034681 w a ≤ 1 → Core.w034681 w (s a - a) < 1)

def w175882 : Prop :=
  ∀ (w131897 w742685 : Type) [Field w131897] [Field w742685] [CharZero w131897] [CharZero w742685] [DecidableEq w131897]
    [DecidableEq w742685] (φ : w131897 →+* w742685) (l : w131897)
    (m : (w651222 l).toAffine.Point →+ (w651222 (φ l)).toAffine.Point),
    (∀ (x y : w131897) (h : (w651222 l).toAffine.Nonsingular x y),
        ∃ h' : (w651222 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      v121985 (φ l) (C.map m) = v121985 l C ∧ (∀ i, w219778 (φ l) (C.map m) i = φ (w219778 l C i)) ∧
        w962158 (φ l) (C.map m) = (w962158 l C).map φ ∧ V.w868153 (φ l) (C.map m) = φ (V.w868153 l C)

def w580438 : Prop :=
  ∀ (w131897 w742685 : Type) [Field w131897] [Field w742685] [CharZero w131897] [CharZero w742685] [DecidableEq w131897]
    [DecidableEq w742685] (φ : w131897 →+* w742685) (l : w131897)
    (m : (w651222 l).toAffine.Point →+ (w651222 (φ l)).toAffine.Point),
    (∀ (x y : w131897) (h : (w651222 l).toAffine.Nonsingular x y),
        ∃ h' : (w651222 (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C],
      (v121985 (φ l) (C.map m) = v121985 l C ∧ (∀ i, w219778 (φ l) (C.map m) i = φ (w219778 l C i)) ∧
        w962158 (φ l) (C.map m) = (w962158 l C).map φ ∧ V.w868153 (φ l) (C.map m) = φ (V.w868153 l C)) ∧
      w986635 (φ l) (C.map m) = φ (w986635 l C) ∧ v379739 (φ l) (C.map m) = φ (v379739 l C) ∧
        v405800 (φ l) (C.map m) = φ (v405800 l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def w750224 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ fr : Frame W,
      NumberField (w925012 fr T) ∧ IsGalois ℚ (w925012 fr T) ∧ (∀ x ∈ w646443 W, x ∈ w925012 fr T) ∧
      ∀ fr' ∈ ({fr, fr.w081232, fr.w273695} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ w925012 fr T) (w177507 : (w651222 (⟨fr'.lam, hl⟩ : w925012 fr T)).toAffine.Point),
          addOrderOf w177507 = N ∧ ((w972207 w177507 : w925012 fr T) : AlgebraicClosure K) = w972207 (fr'.v749107 T) ∧
            ((w281531 w177507 : w925012 fr T) : AlgebraicClosure K) = w281531 (fr'.v749107 T)

def w366484 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.w081232, fr.w273695} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (w646443 W)), Core.w034681 v (2 * (N : w646443 W)) = 1 →
        Core.w034681 v fr'.w467429 < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.w868153 fr'.lam (fr'.w915899 N T α) ≠ 0 ∧ ∃ hγ : V.w868153 fr'.lam (fr'.w915899 N T α) ∈ w646443 W,
          Core.w034681 v (⟨V.w868153 fr'.lam (fr'.w915899 N T α), hγ⟩ : w646443 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            v818239 (V.w868153 fr'.lam (fr'.w915899 N T α)) ≤ 2 * v818239 fr'.lam + 20 * Real.log (2 * N)

def w240865 : Prop :=
  w366484 → G.w758811 → G.w772326 → G.w490844 → G.w305123 → G.w155063 → G.w059246 → G.w041326 → w096868

def w213348 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
    w192698 W N T → 5 ≤ N → ∀ (fr : Frame W) (w496529 : ℕ), 1024 ≤ w496529 →
      v818239 fr.lam ≤ (Core.w229605 w496529 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.w229605 w496529 : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.w229605 w496529 < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (w064696 fr.w467429) ∧
            ∀ v : HeightOneSpectrum (𝓞 (w646443 W)), (p : 𝓞 (w646443 W)) ∈ v.asIdeal →
              v.valuation (w646443 W) fr.w467429 = 1 ∧ v.valuation (w646443 W) (1 - fr.w467429) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (w646443 W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ))

def w049841 : Prop := w213348 → w367924 → w750224 → G.w490844 → G.w059246 → w141515

def w109424 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w386165 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
      w192698 W N T → w176945 A B (Module.finrank ℚ K) ^ w456038 < N → ∀ fr : Frame W,
        fr.H ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) * (Core.w229605 (w176945 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def w315636 : Prop := w200760 → G.w577028 → G.w490844 → w096868 → w141515 → w109424

def w155643 : Prop := G.w442744 → w109424 → w361551

end

end w733392.F
