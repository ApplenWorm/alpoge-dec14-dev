module

public import P.M26195
public import P.M06485
public import P.M31141
public import P.M17360

@[expose] public section

namespace w387988

variable {p : ℕ} [Fact p.Prime]

theorem w999353 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | w989251 p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have w592256 : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have w557112 : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have w014420 : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply w504939 hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := w017917 (p := p) (-M.trace) M.det
  have key := w164921 G ⟨z, by rw [w592256, w557112]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [w592256, w557112]
      intro h
      apply w014420
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end w387988
