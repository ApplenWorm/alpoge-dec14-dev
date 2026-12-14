import P.M74154

namespace w439130.w906888

open w357961

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev w299655 : v608917 p →+* v608917 p :=
  (WittVector.frobeniusEquiv p (w080701.w702044 p)).symm

variable (p) in
noncomputable def w003181 (n : ℕ) (τ : R →+* v608917 p) : R →+* v608917 p :=
  (((WittVector.frobeniusEquiv p (w080701.w702044 p)).symm : v608917 p →+* v608917 p) ^ (n - 1)).comp τ

theorem w592668 {n : ℕ} {τ : R →+* v608917 p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (w003181 p n τ x) :=
  h.map (w299655 p ^ (n - 1))

private theorem w925220 (k : ℕ) (z : v608917 p) :
    WittVector.frobenius^[k] ((w299655 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (w080701.w702044 p)).apply_symm_apply k z

theorem w183539 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* v608917 p) (q e : ℕ) (x : R) (y : v608917 p)
    (h : (q : v608917 p) ^ e * y = WittVector.frobenius^[n - d] (w003181 p n τ x)) :
    (q : v608917 p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, w003181,
    RingHom.comp_apply, w925220] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end w439130.w906888
