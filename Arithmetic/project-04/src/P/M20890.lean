module
public import P.M25134
public import P.M62924

@[expose] public section

noncomputable section

namespace w439130.v875870.w605437
open AlgebraicGeometry w439130.V.w052580

variable {k : Type} [Field k] {V : w596018 k}

private theorem w903353 {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.w303648 x ω) : w667230.w303648 (V := w937455 V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem w694552 {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end w439130.v875870.w605437

namespace w439130.v875870
open AlgebraicGeometry w439130.V.w052580 w605437

theorem w061235 : w605437 := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, w340323, hreg⟩ := hω x
  have hu := hD U h x hxU w340323
  have w573381 := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have w515351 : w078076 x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := w903353 hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have w846707 : t ≠ 0 := fun h0 => w573381.1 (by rw [h0, zero_div])
  rw [w694552 a hg0 w846707]
  exact (w461946 x).mul_mem ((w461946 x).mul_mem w515351 hu.2.2) ((w461946 x).pow_mem w573381.2.2 a)

end w439130.v875870
