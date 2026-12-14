module
public import P.M60397
public import P.M82382

@[expose] public section

noncomputable section

open w655421 Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : w309741 t y G) (ht : w903725 k t)
include hG ht

theorem w309741.w757706 (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (w365766 G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.v245173
  have := ht.2
  have h := _root_.w439130.w250134.w757706 hG.w547952
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.v980292, w192430, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    w010648, w010648, w010648] at h
  exact h

theorem w309741.w591574 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.w757706 ht A (G.natDegree - 1)
  rwa [w041335 hG.monic hG.v708298, map_one, mul_one] at this

theorem w309741.w888190 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.w591574 ht, map_mul, mul_div_assoc,
    div_self (hG.w417036.2 ht), mul_one]

end w439130.w250134
