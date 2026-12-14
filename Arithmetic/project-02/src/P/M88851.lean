import P.M21775

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial v896959 w439130.w906888
open w357961.w080701 (w702044)

namespace w154991

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem w342553 (f : v943885 r) :
    Flat.symbol p (m + 1) f.v748800 =
      w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2)) *
              (w317477 p (w651650 (w667447 r) m) (w702044 p) (.inl 1) -
                (v485831 f.1 : WittVector p (w090445 p (m + 1) (w667447 r))) * w317477 p (w651650 (w667447 r) m) (w702044 p) (.inl 0)) -
        w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 0)) ^ f.e * w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [v943885.v748800, v532100, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem w878086 (f : v943885 r) : f.e * f.v668546 0 + f.v668546 1 = f.v668546 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem w485588 (f : v943885 r) (w : WittVector p (w090445 p (m + 1) (w667447 r)))
    (hw : WittVector.truncate (m + 1) (w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          w317477 p (w651650 (w667447 r) m) (w702044 p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (v485831 f.1 : WittVector p (w702044 p)) *
            (WittVector.teichmuller p ((w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              w317477 p (w651650 (w667447 r) m) (w702044 p) (.inl 0)) +
          w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 0)) ^ f.e *
            (w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.v748800 * w) := by
  rw [w342553, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end w154991
end w439130.Flat.One
