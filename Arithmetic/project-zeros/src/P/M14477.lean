module
public import P.M36251
public import P.M77331

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

def w473205 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) : w628217 (w035765 P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.w637387 c

theorem w794391 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (w637941 P)) :
    (Z.w473205 c k a₀).v892529 s = ((k : ℝ≥0) * a₀)⁻¹ • Z.w520393 c (v749107 s) := by
  simp only [w473205, w628217.w407761, Z.w407224]

theorem w744957 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (w637941 P)) (z : R.F) :
    w628217.v748064 s z (Z.w473205 c k a₀) = w628217.v748064 s z (Z.w637387 c) / ((k : ℝ) * a₀) := by
  rw [w473205, w628217.w148742, div_eq_inv_mul]
  push_cast
  ring

theorem w103701 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) :
    w225675 (Z.w473205 c k a₀) = w225675 (Z.w637387 c) / ((k : ℝ) * a₀) := by
  rw [w473205, w889675, div_eq_inv_mul]
  push_cast
  ring

theorem w373592 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.w473205 c k a₀).w106031 := by
  unfold w628217.w106031
  rw [w473205, w628217.w366098]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.w340267 c).1

theorem w099838 (c : w569116 M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.w473205 c k a₀).v201174 = (Z.w637387 c).v201174 / ((k : ℝ) * a₀) := by
  unfold w628217.v201174
  rw [w473205, w628217.w366098, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end w507421

end w883580.Field
