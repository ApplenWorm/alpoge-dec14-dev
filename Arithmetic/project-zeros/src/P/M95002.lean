module

public import P.M16222
public import P.M27065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227
def w029595 (X : v287062 a) (j : ℕ) (c : v174840 M) (v : v954643 p) : M.F :=
  (w351248 fun s => X.F (w101917 v s)).w467236 j (0 : K) c
structure w514595 (X : v287062 a) (j : ℕ) (c : v174840 M) (η : ℝ) : Prop where
  inv : ∀ g, a.w392085 (w121142 p w383107 g) c.z = c.z ∧ a.w392085 (w121142 p w383107 g) c.z' = c.z'
  w990904 : ∀ x, X.w628572 0 x → w560912.w746031 c.z c.z' x
  w305471 : dist (((w143928.v254319 K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  w040689 : dist (((w143928.v254319 K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w649201 {n n' m m' : M.F} (h : w560912.w880964 n n') (h' : w560912.w880964 m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : w231339 p h j θ ϱ = w231339 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem w992269 (hM : M.v296260 = 1) (X : v287062 a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : w514595 X j (w231339 p X.w224517 j θ ϱ) (dist (X.f 0) ((X.f 0).v311397 ϱ) + 2 / p ^ j) := by
  have hQ : (w143928.v254319 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := w418180 (p := p) X.w224517 j θ ϱ hM hθ
  refine ⟨fun g => ?_, fun x => w476594 X.w224517 j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (w253856 (a.hom (w121142 p w383107 g)) (a.w553964 _ Unit)).2 X.w224517
  have hc := w084261 (p := p) X.w224517 j θ ϱ _ _ h'
  rw [w649201 h' X.w224517 (w168468 X g) (w399272 X g)] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : v287062 a) (j : ℕ) (c : v174840 M)
theorem w038519 : w029595 X j c (e p 0) = (w351248 fun s => X.F (w924615 s)).w467236 j (0 : K) c := by
  rw [w029595, w027984]
theorem w221001 : w225675 X.w725965 = w980156 fun s => X.F (w924615 s) := rfl
theorem w776745 {r : ZMod p} (hr : r ≠ 0) (v : v954643 p) : w029595 X j c (r • v) = w029595 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := w786169 hr
  rw [w029595, w029595, funext (w942491 X hr h₁ h₂ v), ← w291200 (K := K) (p := p),
    w113395 (fun s => X.F (w101917 v s)), h₂, mul_zero]
theorem w866260 : (w029595 X j c (e p 0)).v008408 = X.w725965.v008408 := by
  rw [w038519, w056096]; rfl
theorem w879535 : w225675 (w029595 X j c (e p 0)) = w225675 X.w725965 := by
  rw [w038519, w597825]; rfl
theorem w827572 : (w029595 X j c (e p 0)).v463997 = 0 := by
  have hs : X.w725965.v463997 = 0 := by
    change (w590955 (fun s => X.F (w924615 s)) OnePoint.infty).v463997 = 0
    rw [w944905]
    exact Finset.sum_eq_zero fun s _ => X.w292090 (w888454 s)
  rw [← hs]; simp only [w560912.v463997, w866260]
theorem w755638 (A : ℝ≥0) : dist (w029595 X j c (e p 0)) ((w029595 X j c (e p 0)).v311397 A) =
    dist X.w725965 (X.w725965.v311397 A) := by
  have h₁ := w560912.w387374 A (w029595 X j c (e p 0))
  have h₂ := w560912.w387374 A X.w725965
  rw [w866260] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
theorem w985784 (θ : ℝ) (ϱ : ℕ) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {n n' : N.F}
    (hn : w560912.w880964 n n')
    (hk : ∀ x, w560912.w746031 n n' (w322504.w842033 φ hφ x)) : ∑ s, w530770 (w322504.w842033 φ hφ (X.F (w924615 s))) n ≤
      w530770 (w322504.w842033 φ hφ (w029595 X j (w231339 p X.w224517 j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := w134201 (w231339 p X.w224517 j θ ϱ) φ hφ
  have hc := (w353390 c'.w224517 hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [w038519, w814280 _ j _ _ φ hφ c' hz hz']
  exact w613053 _ j _ hc
namespace w514595
variable {X j c} {η : ℝ} (h : w514595 X j c η)
include h
theorem w046898 (g : w921064 p) {v : v954643 p} (w573381 : v ≠ 0) :
    a.w392085 (w121142 p w383107 g) (w029595 X j c v) = w029595 X j c (g.1 v) := by
  rw [w029595, w029595, w696799.w392085, w814280 _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← w565047]
  exact X.w062493 _ _ (w883458 w573381 s)
theorem v585129 {Z : M.F} (w512847 : X.w628572 0 Z) :
    ∑ s, w530770 (X.F (w924615 s)) Z ≤ w530770 (w029595 X j c (e p 0)) Z := by
  rw [w038519]; exact w613053 _ j _ (h.w990904 Z w512847)
theorem w554839 : w530770 (w029595 X j c (e p 0)) X.V = (p + 1) * w225675 (X.f 0) ^ 2 ∧
    w478944 X.V X.V' (w029595 X j c (e p 0)) := by
  have hk := w378246 (z := fun s => X.F (w924615 s)) j (0 : K) X.w816516
    (w804822 X) (h.w990904 _ (w159319 X)) (h.w990904 _ (w092353 X))
  rw [w038519]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ => w277598 X s, w630224], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem w191559 {y : M.F} (hy : w560912.w746031 c.z c.z' y) :
    w316019 (X.f 0) (X.h 0) y ≤ 2 * η * w225675 y := by
  set q := ((w143928.v254319 K p).Q j)⁻¹
  have hq : w530770 y (q • c.z) + w530770 y (q • c.z') = 0 := by
    rw [w659468, w659468, ← mul_add, (c.w224517.w584887 y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((w366186 y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.w305471 (w603083 y)))
  have d₂ := (le_abs_self _).trans ((w366186 y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.w040689 (w603083 y)))
  change -(w530770 y (X.f 0) + w530770 y (X.h 0)) ≤ 2 * η * w225675 y
  linarith
theorem w403317 : w316019 (X.f 0) (X.h 0) (w029595 X j c (e p 0)) ≤ 2 * η * w225675 X.w725965 := by
  rw [← w879535 X j c]
  exact h.w191559 (by rw [w038519]; exact w628217.w112733 (w351248 fun s => X.F (w924615 s)) j _ c)
theorem w415212 : w530770 (w029595 X j c (e p 0)) (X.f 1) =
    w530770 (w029595 X j c (e p 0)) (X.h 0) + (p + 1) * w225675 (X.f 0) ^ 2 := by
  rw [w333780 X, w478944.w828581 X.w816516 (w694179 X) h.w554839.2, h.w554839.1]
theorem w096994 : w316019 (X.f 1) (X.h 1) (w029595 X j c (e p 0)) =
    w316019 (X.f 0) (X.h 0) (w029595 X j c (e p 0)) := by
  have hV := h.w554839.2
  change -(_ + _) = -(_ + _)
  rw [w333780 X, w524546 X, w478944.w828581 X.w816516 (w694179 X) hV,
    w478944.w828581 ((w661912 _ _).trans X.w816516) (w890224 X).symm hV.symm]
  unfold w478944 at hV
  linarith
theorem w571224 : w316019 (X.f 2) (X.h 2) (w029595 X j c (e p 0)) ≤ 0 := by
  have hn : w560912.w880964 (X.f 2) (X.h 2) := X.w066619 (w689043 2) (by simp)
  have hk := w378246 (z := fun s => X.F (w924615 s)) j (0 : K) hn
    (fun s => (hn.w584887 _).2 (by rw [w943500, w238582, add_zero]))
    (h.w990904 _ (w465020 X 2)) (h.w990904 _ (w132681 X 2))
  rw [w038519]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem v479103 : 0 ≤ η := dist_nonneg.trans h.w305471
theorem w403448 (i : ℕ) (hi : i ≤ 2) :
    w316019 (X.f i) (X.h i) (w029595 X j c (e p 0)) ≤ 2 * η * w225675 X.w725965 := by
  interval_cases i
  · exact h.w403317
  · exact h.w096994.le.trans h.w403317
  · exact h.w571224.trans (mul_nonneg (mul_nonneg zero_le_two h.v479103) (w603083 _))
theorem w537969 :
    |w530770 (w029595 X j c (e p 0)) (X.f 0) + w530770 (w029595 X j c (e p 0)) (X.f 1) -
      (p + 1) * w225675 (X.f 0) ^ 2| ≤ 2 * η * w225675 X.w725965 := by
  have d₀ := h.w403317
  unfold w316019 at d₀
  have hle := X.w224517.w572674 (w029595 X j c (e p 0))
  rw [h.w415212, abs_le]; constructor <;> linarith
end w514595
theorem w113827 (Y : v287062 a) (s : OnePoint (ZMod p)) :
    w628217.v748064 (v343061 p s) (Y.F (w924615 s)) (w351248 fun s => X.F (w924615 s)) =
      w628217.v748064 (0 : K) (Y.f 0) (w351248 fun s => X.F (w924615 s)) := by
  classical
  obtain ⟨g, γ, hγ, w495259⟩ := w484661 (a := a) s
  have hY := w495259 Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [w066559, hγ] at hY
  have w459568 : (w351248 fun t => X.F (w924615 t)).hom (a.hom g) (a.w553964 g Unit) =
      (w351248 fun t => X.F (w924615 t)).w091073 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← w709943, ← w446837]
    exact congrArg w351248 (funext fun t => w495259 X t)
  rw [← hY, w696799.w392085, ← hγ, w949402, ← (w628217.w870212 _
    (w351248 fun t => X.F (w924615 t)) _ _ _).2.2, ← w459568, w628217.w199524, w291200]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w374279 {Y : v287062 a} (hY : X.w628572 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (w924615 s)) (Y.F (w924615 s)) = w225675 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, w495259⟩ := w484661 (a := a) s
  rw [← hγ, ← w495259, ← w495259, w066559, w696799.w392085, w696799.w392085, (w673103 _ _).dist_eq]
  have e := w478944.w933315 ((w661912 _ _).trans X.w224517) (w478944.symm ((X.w224517.w584887 _).1 hY))
    (w216329 X.w224517).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.w224517] at e
  rw [dist_comm, ← e]; rfl
variable {X j c} in
theorem w514595.v910903 {η : ℝ} (h : w514595 X j c η) {Y : v287062 a} (hY : X.w628572 0 (Y.f 0)) :
    Y.v384309 ≤ X.v384309 + 2 * (p + 1) * w530770 (w029595 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * w225675 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * w225675 X.w725965 := by
  have env := ((w025578 fun s => X.F (w924615 s)).v888235 (w025578 fun s => Y.F (w924615 s))).2
  simp only [w628217.w943908, w809576, w568373, w113827, w374279 X hY, w630224, w090020,
    ← w221001] at env
  have g₁ := w628217.w845308 (ξ := w351248 fun s => X.F (w924615 s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [w687287 c (h.w990904 _ hY), ← w038519, w044525] at g₁
  have g₂ := (w628217.w887848 (w351248 fun s => X.F (w924615 s)) (0 : K)
    (((w143928.v254319 K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.w305471 (w603083 _))
  rw [w090020, ← w221001] at g₂
  have g₃ := (le_abs_self _).trans ((w366186 (w029595 X j c (e p 0))
    (Y.f 0 ⊞₂ ((w143928.v254319 K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((w933315 _ _ _ _).trans (by simpa using h.w040689))
      (w603083 _)))
  rw [w879535] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change w225675 Y.w725965 ^ 2 ≤ w225675 X.w725965 ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end w765227
end w357961.w080701
