import P.M47644

noncomputable section
namespace w439130.w906888.w042895
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w682044

theorem w523075 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : w300491 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (w199037 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (w317477 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [w317477, WittVector.coeff_mk]
  rw [w199037, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem v467074 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end w682044

theorem w308051 : w682044 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, w682044.w523075]
  exact pow_ne_zero _ (pow_ne_zero _ (w682044.v467074 ha))

end w439130.w906888.w042895
