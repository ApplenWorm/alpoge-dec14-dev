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

private theorem w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem w369543 {V u u' : X} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (w626702 w755921 ?_ ?_).symm
  · rw [w867172 h, ← w525881 u u' w755921]
    exact (w933315 u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [w867172 h, ← w038080 u u' w755921]
    exact (w933315 (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [w903466 X] in
theorem w590048 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine w626702 w755921 ?_ ?_
  · have := w232291 a b a c w755921
    rw [dist_self, dist_comm b c] at this
    change dist (w281695 a b (1 / 2)) (w281695 a c (1 / 2)) ≤ _
    linarith
  · have := w232291 a c d c w755921
    rw [dist_self] at this
    change dist (w281695 a c (1 / 2)) (w281695 d c (1 / 2)) ≤ _
    linarith

omit [w903466 X] in
theorem w025683 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := w590048 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have w236842 : mid b d = mid (mid a b) (mid d c) := by
    rw [w039291 a b, w039291 d c] at h₀ ⊢
    exact w590048 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := w283495 a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact w525881 _ _ w755921
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact w525881 _ _ w755921
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← w236842]; exact w525881 _ _ w755921
  rw [e₀, e₁, e₂] at cn
  linarith

theorem w867396 (x y x' y' : X) : w530770 x x' + w530770 x y' + (w530770 y x' + w530770 y y') ≤ w530770 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := w828581 (x' ⊞₂ y') x y
  rw [w044525 _ x, w044525 _ y, w044525 _ (x ⊞₂ y)] at h
  linarith [w828581 x x' y', w828581 y x' y']

section Prod
variable {𝒦 w896557 : Set X} (w209780 : w848504 𝒦) (w258315 : w848504 w896557) (h : ∀ x ∈ 𝒦, ∀ y ∈ w896557, w530770 x y = 0)

include h in
theorem w495406 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ w896557) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 := by
  rw [w909958, h x hx y hy, mul_zero, add_zero]

include h in
theorem w132182 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := w867396 x y x' y'
  rw [h x hx y' hy', w044525 y x', h x' hx' y hy] at this
  rw [v758105, v758105 x, v758105 y, w495406 h hx hy, w495406 h hx' hy']
  linarith

include w258315 h in
theorem w711330 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [w661912 x, w661912 x]
  exact w867172 (by rw [h x hx _ (w258315.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include w209780 w258315 h
theorem w153124 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ w896557, w530770 z (x ⊞₂ x') = w530770 z x + w530770 z x' := fun z hz => by
    rw [w044525 z, w044525 z, w044525 z, h _ (w209780.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [w275544]; exact w209780.smul _ _ (w209780.box x hx x' hx')
  have low := w025683 (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [w369543 (add y hy), w369543 (add y' hy'), w711330 w258315 h mem hy hy'])
    (by rw [w711330 w258315 h hx' hy' hy, dist_comm]) (w711330 w258315 h hx hy hy')
  rw [w867172 (add y hy)] at low
  have up := w132182 h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [w132182 h hx hx' hy hy']

theorem w237855 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' := by
  rw [w530770, w153124 w209780 w258315 h hx hx' hy hy', w495406 h hx hy, w495406 h hx' hy', w530770, w530770]
  ring

theorem w854166 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := w209780.box x hx x' hx'
  have w315725 := w258315.box y hy y' hy'
  have sq : w225675 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = w225675 ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [w495406 h hxx w315725, w909958, w909958 x x', w909958 y y', w495406 h hx hy,
      w495406 h hx' hy', w237855 w209780 w258315 h hx hx' hy hy']
    ring
  refine (w966426 ((sq_eq_sq₀ (w603083 _) (w603083 _)).1 sq).ge ?_).symm
  rw [sq, w237855 w209780 w258315 h hxx hx w315725 hy, w237855 w209780 w258315 h hxx hx' w315725 hy', w495406 h hxx w315725,
    w909958 x x', w909958 y y']
  have h₁ := w828581 x x x'
  have h₂ := w828581 x' x x'
  have h₃ := w828581 y y y'
  have h₄ := w828581 y' y y'
  rw [w206583, w044525 _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [w044525 x x', w044525 y y']

end Prod

end w357961.w080701.w839857
