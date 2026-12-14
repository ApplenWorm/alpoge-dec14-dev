module

public import P.M27767
import P.M13728

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w353730 {y x x' : w560912 𝔏} (hy : y.v463997 = 0) (hx : x.v463997 = 0) (hx' : x'.v463997 = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.v885041 x) + t * v.b y (v.v885041 x') - w225675 y * √((w316019 v x' x + w316019 v x x') / 2) ≤
      v.b y (v.v885041 (w281695 x x' t)) := by
  have hvol : ∀ z : w560912 𝔏, v.w907786 (v.v885041 z) = 0 := fun z => (v.w453492 z z).2.1
  have hmem : ∀ z : w560912 𝔏, v.v885041 z ∈ {n ∈ v.B | v.w907786 n = 0} := fun z => ⟨v.w870149 z, hvol z⟩
  have hp0 : v.w907786 (w281695 (v.v885041 x) (v.v885041 x') t) = 0 :=
    (v.w456682.convex _ (hmem x) _ (hmem x') t ht).2
  have w857340 : (1 - t) * v.b y (v.v885041 x) + t * v.b y (v.v885041 x') ≤ v.b y (w281695 (v.v885041 x) (v.v885041 x') t) :=
    v.w144505 y _ _ t ht
  have hlip := w091262 v hy (hvol (w281695 x x' t)) hp0
  have hgx : dist (v.v885041 (w281695 x x' t)) (v.v885041 x) ≤ dist (w281695 x x' t) x := w470221 v _ x
  have hgx' : dist (v.v885041 (w281695 x x' t)) (v.v885041 x') ≤ dist (w281695 x x' t) x' := w470221 v _ x'
  have w846707 : 0 ≤ t := ht.1
  have w038255 : t ≤ 1 := ht.2
  have h1 : dist x (w281695 x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := w773463 x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (w281695 x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := w773463 x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have w896916 : dist (v.v885041 (w281695 x x' t)) (v.v885041 x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (w281695 x x' t) x] at h
    linarith
  have w886000 : dist (v.v885041 (w281695 x x' t)) (v.v885041 x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (w281695 x x' t) x'] at h
    linarith
  have w621878 := w773463 (v.v885041 x) (v.v885041 x') (v.v885041 (w281695 x x' t)) ht
  have w028350 := v959090 v hx hx'
  have he := w992500 v hx' hx
  have w681963 := w992500 v hx hx'
  have w654578 : 0 ≤ t * (1 - t) := mul_nonneg w846707 (sub_nonneg.2 w038255)
  have hA : dist (v.v885041 (w281695 x x' t)) (w281695 (v.v885041 x) (v.v885041 x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.v885041 x) (v.v885041 x') ^ 2) := by
    nlinarith [w621878, mul_le_mul_of_nonneg_left w896916 (sub_nonneg.2 w038255), mul_le_mul_of_nonneg_left w886000 w846707]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.v885041 x) (v.v885041 x') ^ 2) ≤
      t * (1 - t) * (2 * (w316019 v x' x + w316019 v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) w654578
  have hC : t * (1 - t) * (2 * (w316019 v x' x + w316019 v x x')) ≤ (w316019 v x' x + w316019 v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he w681963) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.v885041 (w281695 x x' t)) (w281695 (v.v885041 x) (v.v885041 x') t) ≤
      √((w316019 v x' x + w316019 v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ w225675 y := by unfold w903466.w225675; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, w857340, h3]

theorem w264880 {y x : w560912 𝔏} (hy : y.v463997 = 0) (hx : x.v463997 = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.v885041 x) ≤ v.b y (v.v885041 (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := w353730 v hy w560912.w745794 hx ht'
  have w702938 : w281695 (0 : w560912 𝔏) x (t : ℝ) = t • x := by
    rw [w918220 _ _ ht']
    simp
  have w110546 : w316019 v x 0 = 0 := by
    unfold w316019
    rw [v.w016002, v.w206923]
    simp [w903466.w530770, w903466.w225675]
  have w469865 : w316019 v 0 x = 0 := by
    unfold w316019
    rw [w098929]
    simp [w903466.w530770, w903466.w225675, dist_comm (0 : w560912 𝔏) x]
  have w481218 : v.b y (v.v885041 0) = 0 := by rw [v.w016002, v.w206923]
  rw [w702938, w110546, w469865, w481218] at key
  simpa using key

end w883580
