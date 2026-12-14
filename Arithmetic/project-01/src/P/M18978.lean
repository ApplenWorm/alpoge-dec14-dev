import Mathlib
import P.M22590
import P.M98368
import P.M37629
import P.M14070
import P.M28223
import P.M66642
import P.M62824
import P.M56924
import P.M98554
import P.M28823
import P.M96322
import P.M01719
import P.M50973
import P.M60956
import P.M72305
import P.M94408
import P.M52144
import P.M70814
import P.M59705
import P.M29465
import P.M86995
import P.M05613

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G

open WeierstrassCurve.Affine

noncomputable section

def w454910 (σ : ℂ →+* ℂ) (l : ℂ) :
    (w733392.w651222 l).toAffine.Point →+ (w733392.w651222 (σ l)).toAffine.Point :=
  Classical.choose (w733392.C.w082847 ℂ ℂ σ l)

theorem w254377 (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (w454910 σ l) :=
  (Classical.choose_spec (w733392.C.w082847 ℂ ℂ σ l)).1

theorem w950571 (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (w733392.w651222 l).toAffine.Nonsingular x y) :
    ∃ h' : (w733392.w651222 (σ l)).toAffine.Nonsingular (σ x) (σ y),
      w454910 σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (w733392.C.w082847 ℂ ℂ σ l)).2 x y h

def w199170 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (w733392.w651222 l).toAffine.Point) :
    (w733392.w651222 l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) h) (w454910 σ l P)

def w474454 (L : PeriodPair) (l z : ℂ) : (w733392.w651222 l).toAffine.Point :=
  w733392.w556726.U.w582343 L (w733392.v150566 l) (w733392.w651222 l) z

def w498123 (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def w613089 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, w733392.w556726.w825720 W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      w733392.w556726.w069397 L (w733392.v150566 (ι l')) = w733392.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def w778853 (A : ℝ) (B d : ℕ) : ℝ :=
  6 * w733392.w063649 ^ 2 * (2 * w733392.w602400 * (w733392.w176945 A B (6 * d) : ℝ) ^ (w733392.w456038 + 2)) ^ (2 * w733392.w602400)

def w468464 (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ w733392.w456038 + C) ^ 4

def w850929 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L w046264 : PeriodPair),
    w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l → w733392.w556726.w069397 w046264 (w733392.v150566 (σ l)) = w733392.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, w498123 L L' w →
    ∀ w'' : ℂ, w474454 w046264 (σ l) w'' = w454910 σ l (w474454 L l w) →
    ∀ L'' : PeriodPair, w498123 w046264 L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def w847895 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), w528275 N x y → w528275 N (σ x) (σ y)

def w404306 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, w498123 L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def w979360 : Prop := w850929 ∧ w847895 ∧ w404306

def v511044 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (w733392.w651222 (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          w199170 σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        w733392.w434398 (w733392.w651222 l) N

def w843619 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def w535063 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, w498123 L L' w →
      w099071.P.w289135 L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          w199170 σ l (hF l hl) (w474454 L l w) ∈ AddSubgroup.zmultiples (w474454 L l w)

def w435054 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), w733392.w556726.w825720 W l' →
      (w733392.w651222 l').c₄ ^ 3 / (w733392.w651222 l').Δ = algebraMap K (AlgebraicClosure K) W.j

def w517629 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ w974330 ((w733392.w651222 (l : ℂ)).c₄ ^ 3 / (w733392.w651222 (l : ℂ)).Δ) → w613089 (w733392.w651222 l)

def w978434 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), w733392.w556726.w825720 W l → w613089 W → w733392.w434398 W N →
      N ≤ w733392.w556726.w139480 (Module.finrank ℚ K) (w733392.v818239 l) N ^ 90

def w682457 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      w613089 W → w733392.w434398 W N →
        (N : ℝ) ≤ 6 * w733392.w063649 ^ 2 *
          (2 * w733392.w602400 * (w733392.w176945 A B (Module.finrank ℚ K) : ℝ) ^ (w733392.w456038 + 2)) ^ (2 * w733392.w602400)

def w792351 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ w974330 x → w528275 N x y →
        (N : ℝ) ≤ w778853 A B (Module.finrank ℚ F)

def w804690 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ v017302 → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → w478872 τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ w478872 ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def w309991 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        w199170 σ l (hF l hl) (w474454 L l w) ∈ AddSubgroup.zmultiples (w474454 L l w)

def w874325 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ w042989 : IntermediateField ℚ ℂ, FiniteDimensional ℚ w042989 → ∀ (w416359 : ℂ) (b c : ℤ), w416359 ∈ v017302 →
      w416359 ^ 2 + (b : ℂ) * w416359 + (c : ℂ) = 0 → w478872 w416359 ∈ w042989 →
      (∃ r ∈ w042989, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ w042989 : ℝ)) *
            (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 + C) ^ 4

def w172155 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → w974330 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ w468464 A B (Module.finrank ℚ F) C ∧ w528275 N x x

def w290816 : Prop := w792351 → w172155 → w099071.w174256

def w371283 : Prop :=
  w979360 ∧ v511044 ∧ w843619 ∧ w535063 ∧ w435054 ∧ w517629 ∧ w978434 ∧ w682457 ∧ w792351 ∧
    w804690 ∧ w309991 ∧ w874325 ∧ w172155 ∧ w290816

def w257852 : Prop := w099071.C.w400965 → w099071.P.w585370 → w099071.P.w710860 → w099071.J.w314734 → w371283

theorem w313716 (L : PeriodPair) : w498123 L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem w364581 (N : ℕ) (x y : ℂ) (h : w528275 N x y) :
    w528275 N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem w918734 (σ : ℂ →+* ℂ) (l : ℂ) : w454910 σ l 0 = 0 := map_zero _

theorem w847190 (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ w468464 A B d C := by
  unfold w468464
  positivity

end

end w099071.G
