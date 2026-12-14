import P.M69582

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w665558 : w214733 := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : w135607 g C.w658876 => w988151 hL hC hk hφ hm (C.ring.mul_mem hφ (w084280 C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using w009999 (φ := φ) (v := fun j : w135607 g C.w658876 => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [w509540, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := w988151 hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← w509540, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (w291280 hC), w229108 hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (v878620 ρ) (hN j)
    simp only [map_mul, map_add, map_sum, w244130, w685284] at e
    rw [hφ']
    exact e

end w439130.w705092.w742786
