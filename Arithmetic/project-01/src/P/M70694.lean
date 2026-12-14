import P.M49028

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w730901

theorem w732962 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (w385978 K n f).toRingHom (w317477 p (fun _ : ι => n) K l) = w317477 p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
  split_ifs with h
  · simp only [w385978, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem v562507 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (w385978 K n f).toRingHom (WittVector.map (C : K →+* v129527 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* v129527 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, w385978]

end w730901

theorem w297168 : w384853 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, w730901.v562507]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, w730901.w732962]

end w439130.w906888.w735106.v105787
