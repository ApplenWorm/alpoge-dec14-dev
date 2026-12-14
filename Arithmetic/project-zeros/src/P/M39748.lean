module

public import P.M28661

import P.M67763

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w839857

open w903466 v767560

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

section

omit [w903466 X]

private theorem w753389 (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (w525881 x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem w590048 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := w283495 (mid a b) (mid d c) (mid a c); have := w283495 a b (mid a c)
  have := w283495 d c (mid a c); have := w283495 a c a; have := w283495 a c c
  have := w283495 a c b; have := w283495 a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem w025683 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := w590048 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [w039291 b a, w039291 c d]; exact h₀
  have w700477 : mid b d = mid (mid b a) (mid c d) :=
    w590048 (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [w039291 b a, w039291 c d, ← hac] at w700477
  have h := w283495 a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, w753389, h₀, ← hac,
    w753389, ← w700477, w753389] at h
  nlinarith

end

theorem w369543 {V u u' : X} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := w933315 u V (mid u u') V; have hr := w933315 (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (w626702 (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [w867172 h] <;>
    linarith [w753389 u u', w039291 u' u ▸ w753389 u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem w867396 (x y x' y' : X) :
    w530770 x x' + w530770 x y' + (w530770 y x' + w530770 y y') ≤ w530770 (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [w828581 (x ⊞₂ y) x' y', w828581 x' x y, w828581 y' x y, w044525 x x', w044525 y x',
    w044525 (x ⊞₂ y) x', w044525 x y', w044525 y y', w044525 (x ⊞₂ y) y']

section Prod

variable {𝒦 w896557 : Set X} (w209780 : w848504 𝒦) (w258315 : w848504 w896557) (h : ∀ x ∈ 𝒦, ∀ y ∈ w896557, w530770 x y = 0)

include h

theorem w495406 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ w896557) :
    w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 := by
  linarith [w909958 x y, h x hx y hy]

theorem w132182 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [w867396 x y x' y', h x hx y' hy', w044525 y x', h x' hx' y hy,
    v758105 (x ⊞₂ y) (x' ⊞₂ y'), v758105 x x', v758105 y y',
    w495406 h hx hy, w495406 h hx' hy']

include w258315 in
theorem w711330 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [w661912 x y, w661912 x y']
  apply w867172
  rw [h x hx _ (w258315.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include w209780 w258315

theorem w153124 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ w896557, ∀ u ∈ 𝒦, w530770 v u = 0 := fun v w573381 u hu => (w044525 v u).trans (h u hu v w573381)
  have hmid : ∀ v ∈ w896557, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v w573381 =>
    w369543 (by rw [ho v w573381 _ (w209780.box x hx x' hx'), ho v w573381 x hx, ho v w573381 x' hx', add_zero])
  have w117673 : mid x x' ∈ 𝒦 := by rw [w275544]; exact w209780.smul _ _ (w209780.box x hx x' hx')
  have hsum :=
    w025683 (by rw [hmid y hy, hmid y' hy']; exact w711330 w258315 h w117673 hy hy')
    (by rw [w711330 w258315 h hx' hy' hy, dist_comm]) (w711330 w258315 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [w661912 x, w661912 x']; exact w711330 w209780 ho hy hx hx'] at hsum
  linarith [w132182 h hx hx' hy hy', dist_comm x' x ▸ w132182 h hx' hx hy hy']

theorem w237855 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' := by
  simp only [w530770]
  linarith [w153124 w209780 w258315 h hx hx' hy hy', w495406 h hx hy,
    w495406 h hx' hy']

theorem w854166 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [w909958 (x ⊞₂ y) (x' ⊞₂ y'), w495406 h hx hy,
    w495406 h hx' hy', w237855 w209780 w258315 h hx hx' hy hy', w909958 x x', w909958 y y',
    w495406 h (w209780.box x hx x' hx') (w258315.box y hy y' hy'),
    w867396 (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    w530770.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', w044525 y x, w044525 y' x, w044525 y x', w044525 y' x',
    w044525 x' x, w044525 y' y, w867396 x y x x', w867396 x y y y', w867396 x' y' x x',
    w867396 x' y' y y', w206583 x, w206583 y, w206583 x', w206583 y']

end Prod

end w357961.w080701.w839857
