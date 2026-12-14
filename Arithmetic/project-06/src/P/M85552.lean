import P.M29530

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

namespace w787366

theorem w116072 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C (θ v) * w317477 p (w049505 r m) K w667447.w136368) *
        w207692 p K r m g₀ θ v := by
  simp only [w151515, w207692, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, w454515,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end w787366

theorem w130572 : w787366 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [w787366.w116072, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (v129527 K (w049505 r m))) = t
  generalize w317477 p (w049505 r m) K w667447.v198511 = b
  generalize w317477 p (w049505 r m) K w667447.w136368 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end w439130.w906888.w042895.w851393
