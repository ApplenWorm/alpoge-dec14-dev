module
public import P.M11396

public section

noncomputable section

namespace w439130.w611278.w141474

open v160468

private theorem w958193 {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), w678951 u i = u ^ g := by
  simp [Fin.prod_univ_succ, w678951]

private theorem w798765 {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (w678951 u i) = w678951 (f u) i := by
  unfold w678951
  split_ifs <;> simp

theorem w647183 : w182851 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 w767104 φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have w159613 : ∀ E, φ.onBase (π.w382116.minor E) = π'.w382116.minor E := fun E => by
    rw [π.w414413, π'.w414413, hR]
  have hu : IsUnit (π'.w382116.minor π.base) := w159613 π.base ▸ π.w401934.map φ.onBase
  have w557112 := (hF B' K _ _ _ _ π'.w382116 π'.injective).2.2.2 π.base π'.base
  have w841431 : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.v668546 b * π'.w382116.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.w382116.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (w678951 (π'.w382116.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [w689945.v010477, w689945.v668546, map_mul, w159613, w798765 φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, w689945.v668546] using h
  have := congrArg (fun M => algebraMap B' T' (π'.w382116.minor π'.base) * M.det) w841431
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, w689945.v668546, w958193] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.w382116.minor π.base ^ g * x)) w557112
  refine (((π'.w401934.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end w439130.w611278.w141474
