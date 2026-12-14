import P.M99354
import P.M98879
import P.M68267
set_option autoImplicit false

open MvPolynomial Filter Topology w341306
open Matrix hiding vec

namespace w675311.w776185
namespace w453604
variable {N : ℕ} {J : Type} {G : J → w704041 N} {x : E N}

theorem w033404 (x z : E N) : trace (w314679 x * w314679 z) = w530770 z x * w530770 x z / (w530770 x x * w530770 z z) := by
  show ∑ i, ∑ j, x i * star (x j) / w530770 x x * (z j * star (z i) / w530770 z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem v814383 (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : w327731 G x w = 0) {f : w704041 N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem v363833 {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : w327731 G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end w453604

theorem w659071 : w889430 := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (w453604.v814383 h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨w938472.w116433 h, w778853.w137911 h, fun z hz => ⟨fun e => w938472.v532100 hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨w453604.v363833 hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (w453604.v814383 (w := 0) h.2 (_root_.funext fun j => by simp [w327731]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact w938472.w762259 h ha
  · have e : w530770 z x = star (w530770 x z) := by simp [w530770, dotProduct, mul_comm]
    rw [w453604.w033404, e]
    simp [w778853.w137911 h, w778853.w137911 hz]
  · rw [w778853.v563462 (hG j), h.2 j, mul_zero]
  · rw [w778853.w295565 hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end w675311.w776185
