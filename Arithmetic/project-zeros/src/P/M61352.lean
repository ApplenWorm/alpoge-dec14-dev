module

public import P.M39365
public import P.M30832
import P.M28404

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K}

section w209440
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)
theorem w248723.w291032 (v : w617383 p m) :
    w560912.w880964 (X.ζ (.span _ {v663444 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := w804277.w080881 (a := 0) (v := v663444 0 + v.erase 0) (by simp)
  rw [w560912.w880964, X.w727006.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (w804277.w079863 0)), c.sup_eq_top, c.inf_eq_bot, X.w727006.top, X.w727006.bot,
    w360789]
def w248723.v836415 (v : w617383 p m) : w816164 Ω := ⟨_, _, X.w291032 v⟩
def w248723.w284285 (z : ZMod (p ^ (m + 1))) : w816164 Ω := X.v836415 (z • v663444 1)
theorem w248723.w744189 (z : ZMod (p ^ (m + 1))) :
    (X.w284285 z).up = X.ζ (v642264 (v663444 0 + z • v663444 1) (m + 1)) := by
  simp [w248723.w284285, w248723.v836415, v642264, Finsupp.erase_single_ne]
theorem w248723.w152944 (z : ZMod (p ^ (m + 1))) : (X.w284285 z).w807418 = X.ζ (hyp 1 0) := rfl
end w209440

variable {p n : ℕ}
def w755072 (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure v897839 (N : w816164 M) (D : ℕ) (f : WittVector p K → v879065 M) (co : (Fin n →₀ ℕ) → v879065 M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.v780494 p D a * co I = co I * N.v780494 p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.v780494 p D a * f ξ * N.v780494 p D b = 0
  poly : ∀ ξ a (k : ℕ), N.v780494 p D a * f ξ * N.v780494 p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, w755072 ξ I • (co I * N.v780494 p D (a + k))

structure w891323 [Fact p.Prime] (L : ZMod (p ^ n) → w816164 M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (v879065 M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → v879065 M
  w803227 : (Fin n →₀ ℕ) → v879065 M
  w582376 : v897839 (L 0) D (fun ξ => (U ξ).1) co
  w267827 : v897839 (L 0) D (fun ξ => (U ξ)⁻¹.1) w803227
  w067924 : ∀ φ, (∀ z, (L z).w697109 φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (w803227 I)
  w006465 : ∀ T, (∀ z, (L z).w911999 T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (w803227 I) T
  w692588 : ∀ ξ ε, w623087 (w287216 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, w623087 (w287216 (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end w357961.w560388
