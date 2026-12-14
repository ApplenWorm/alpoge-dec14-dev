import P.M08415
import P.M14463
import P.M41683

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w458571 MvPolynomial

namespace w103597

private theorem w801608 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (w474281 p i ξ) = w474281 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, w474281, w474281, w557608.w686955 hS,
    w557608.w686955 hS', map_pow, WittVector.map_coeff]

private theorem w662898 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : w474281 p (a + e) ξ = w474281 p (b + e) η) :
    w474281 p a ξ = w474281 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [w474281, ← Function.iterate_add_apply, add_comm e] using h

end w103597

open w103597 in
theorem w684356 (h : w909264) : w103597 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [w532367, map_prod, w140197, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (w400189 K), e, w421609 hc.zero β.2 _ (hB.nil β _), w300491.map,
    ← w801608 _ (CharP.cast_eq_zero K p) (w400189 K)]
  congr 2
  refine w662898 (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end w439130.w906888.w731238.w853034
