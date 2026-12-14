module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w806616 (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z)
      ((w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff 0) = (z l : w080701.w702044 p) := by
  have hu : (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : v973332 (fun _ : ι => n)) := by
    simp only [w317477, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) (z l))

theorem w725912 : w564700 := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  rw [map_pow, map_mul, w199037, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    w806616 p n hn, w806616 p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (w551180 r F x y (Sum.inl 0) : w080701.w702044 p) * (w551180 r F x y (Sum.inl 1) : w080701.w702044 p) =
      ((x * y : ℤ) : w080701.w702044 p) := by
    simp [w551180]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p (x * y)).1 h0)

end w439130.v447140
