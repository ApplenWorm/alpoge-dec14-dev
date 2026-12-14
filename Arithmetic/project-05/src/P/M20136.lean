module
public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w662309

abbrev w057773 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem w228957 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) :
    w569591 p K r m y = X (w057773 r m y) ^ p ^ m := by
  simp [w569591, w199037, w317477, w049505, w057773]

theorem w669396 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) (N : ℕ) :
    w569591 p K r m y ^ N = monomial (Finsupp.single (w057773 r m y) (p ^ m * N)) 1 := by
  rw [w228957, ← pow_mul, X_pow_eq_monomial]

theorem w001762 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : w667447 r) (N : ℕ) (ω : w667447 r → ℝ) :
    v957260 p ω (Finsupp.single (w057773 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w049505]
  push_cast
  field_simp
  ring

end w662309

open w662309 in
theorem w476849 : w662309 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [w271546, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (w057773 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, w669396, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have w795580 : v957260 p ω (Finsupp.single (w057773 r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [w763942, w001762] at w795580
  show v957260 p ω a ≤ γ - N * ω y
  linarith

end w439130.w000119.w851393
