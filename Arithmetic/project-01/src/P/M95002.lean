module

public import P.M16222
public import P.M27065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem w649201 {n n' m m' : M.F} (h : w560912.w880964 n n') (h' : w560912.w880964 m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    w231339 p h j θ ϱ = w231339 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem w992269 (hM : M.v296260 = 1) (X : v287062 a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    w514595 X j (w231339 p X.w224517 j θ ϱ) (dist (X.f 0) ((X.f 0).v311397 ϱ) + 2 / p ^ j) := by
  have Q : (w143928.v254319 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => w476594 X.w224517 j θ ϱ, ?_, ?_⟩
  · have w224517 := (w253856 (a.hom (w121142 p w383107 g)) (a.w553964 _ Unit)).2 X.w224517
    have h := w084261 (p := p) X.w224517 j θ ϱ _ _ w224517
    rw [w649201 (p := p) w224517 X.w224517 (w168468 X g) (w399272 X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (w418180 X.w224517 j θ ϱ hM hθ).1
  · rw [Q]; exact (w418180 X.w224517 j θ ϱ hM hθ).2

variable (X : v287062 a) (j : ℕ) (c : v174840 M)
theorem w038519 : w029595 X j c (e p 0) = (w351248 fun s => X.F (w924615 s)).w467236 j (0 : K) c := by rw [w029595, w027984]
theorem w221001 : w225675 X.w725965 = w980156 fun s => X.F (w924615 s) := rfl
theorem w776745 {r : ZMod p} (hr : r ≠ 0) (v : v954643 p) : w029595 X j c (r • v) = w029595 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := w786169 hr
  simp only [w029595, w942491 X hr h₁ h₂]
  rw [← w291200 (p := p), w113395 (fun s => X.F (w101917 v s)), h₂, mul_zero]
theorem w866260 : (w029595 X j c (e p 0)).v008408 = X.w725965.v008408 := by rw [w038519, w056096, w725965]
theorem w879535 : w225675 (w029595 X j c (e p 0)) = w225675 X.w725965 := by rw [w038519, w597825, w221001]
theorem w827572 : (w029595 X j c (e p 0)).v463997 = 0 := by
  rw [w560912.v463997, w866260, ← w560912.v463997, w725965, w944905]
  exact Finset.sum_eq_zero fun s _ => X.w292090 (w888454 s)
theorem w755638 (A : ℝ≥0) : dist (w029595 X j c (e p 0)) ((w029595 X j c (e p 0)).v311397 A) =
    dist X.w725965 (X.w725965.v311397 A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, w560912.w387374, w560912.w387374, w866260]
theorem w985784 (θ : ℝ) (ϱ : ℕ) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {n n' : N.F} (hn : w560912.w880964 n n')
    (hk : ∀ x, w560912.w746031 n n' (w322504.w842033 φ hφ x)) : ∑ s, w530770 (w322504.w842033 φ hφ (X.F (w924615 s))) n ≤
      w530770 (w322504.w842033 φ hφ (w029595 X j (w231339 p X.w224517 j θ ϱ) (e p 0))) n := by
  have w224517 := (w253856 φ hφ).2 X.w224517
  obtain ⟨hz, hz'⟩ := w084261 (p := p) X.w224517 j θ ϱ φ hφ w224517
  rw [w038519, w814280 _ _ _ _ φ hφ _ hz hz']
  exact w613053 _ _ _ (w476594 w224517 j θ ϱ (w353390 w224517 hn (hk _) (hk _)).1)

namespace w514595
variable {X j c} {η : ℝ} (h : w514595 X j c η)
include h
theorem w046898 (g : w921064 p) {v : v954643 p} (w573381 : v ≠ 0) :
    a.w392085 (w121142 p w383107 g) (w029595 X j c v) = w029595 X j c (g.1 v) := by
  rw [w029595, w696799.w392085, w814280 _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, w029595]
  congr 2
  funext s
  exact (X.w062493 _ _ (w883458 w573381 s)).trans (congrArg X.F (w565047 g v s))
theorem v585129 {Z : M.F} (w512847 : X.w628572 0 Z) : ∑ s, w530770 (X.F (w924615 s)) Z ≤ w530770 (w029595 X j c (e p 0)) Z := by
  rw [w038519]; exact w613053 _ _ _ (h.w990904 Z w512847)
theorem w554839 : w530770 (w029595 X j c (e p 0)) X.V = (p + 1) * w225675 (X.f 0) ^ 2 ∧ w478944 X.V X.V' (w029595 X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := w378246 j (0 : K) X.w816516 (w804822 X) (h.w990904 _ (w159319 X))
    (h.w990904 _ (w092353 X))
  rw [← w038519] at eq par
  simp only [w277598, w630224] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem w191559 {y : M.F} (hy : w560912.w746031 c.z c.z' y) : w316019 (X.f 0) (X.h 0) y ≤ 2 * η * w225675 y := by
  set δ := ((w143928.v254319 K p).Q j)⁻¹
  have par : w478944 (δ • c.z) (δ • c.z') y := w478944.v391426 ((c.w224517.w584887 y).1 hy) δ
  have h₁ := (w000746 y _ _).trans (mul_le_mul_of_nonneg_left h.w305471 (w603083 y))
  have h₂ := (w000746 y _ _).trans (mul_le_mul_of_nonneg_left h.w040689 (w603083 y))
  rw [w478944] at par
  rw [w316019]; linarith
theorem w403317 : w316019 (X.f 0) (X.h 0) (w029595 X j c (e p 0)) ≤ 2 * η * w225675 X.w725965 := by
  rw [← w879535 X j c]; exact h.w191559 (w628217.w112733 _ _ _ _)
theorem w415212 : w530770 (w029595 X j c (e p 0)) (X.f 1) =
    w530770 (w029595 X j c (e p 0)) (X.h 0) + (p + 1) * w225675 (X.f 0) ^ 2 := by
  rw [w333780, w478944.w828581 X.w816516 (w694179 X) h.w554839.2, h.w554839.1]
theorem w096994 :
    w316019 (X.f 1) (X.h 1) (w029595 X j c (e p 0)) = w316019 (X.f 0) (X.h 0) (w029595 X j c (e p 0)) := by
  have par := h.w554839.2
  rw [w316019, w316019, h.w415212, w524546,
    w478944.w828581 ((w661912 _ _).trans X.w816516) (w890224 X).symm par.symm, ← h.w554839.1]
  rw [w478944] at par
  linarith
theorem w571224 : w316019 (X.f 2) (X.h 2) (w029595 X j c (e p 0)) ≤ 0 := by
  have h₁ := h.v585129 (w465020 X 2)
  have h₂ := h.v585129 (w132681 X 2)
  simp only [w943500, w238582, Finset.sum_const_zero] at h₁ h₂
  rw [w316019]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem v479103 : 0 ≤ η := dist_nonneg.trans h.w305471
theorem w403448 (i : ℕ) (hi : i ≤ 2) : w316019 (X.f i) (X.h i) (w029595 X j c (e p 0)) ≤ 2 * η * w225675 X.w725965 := by
  have := h.v479103
  have := w603083 X.w725965
  interval_cases i
  · exact h.w403317
  · exact h.w096994.trans_le h.w403317
  · exact h.w571224.trans (by positivity)
theorem w537969 : |w530770 (w029595 X j c (e p 0)) (X.f 0) + w530770 (w029595 X j c (e p 0)) (X.f 1) - (p + 1) * w225675 (X.f 0) ^ 2| ≤
    2 * η * w225675 X.w725965 := by
  have h₁ := h.w403317
  have h₂ := X.w224517.w572674 (w029595 X j c (e p 0))
  rw [w316019] at h₁
  rw [h.w415212, abs_le]
  constructor <;> linarith
end w514595

theorem w113827 (Y : v287062 a) (s : OnePoint (ZMod p)) :
    w628217.v748064 (v343061 p s) (Y.F (w924615 s)) (w351248 fun s => X.F (w924615 s)) =
      w628217.v748064 (0 : K) (Y.f 0) (w351248 fun s => X.F (w924615 s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := w484661 (a := a) s
  have w482450 : (w351248 fun s => X.F (w924615 s)).hom (a.hom g) (a.w553964 g Unit) =
      (w351248 fun s => X.F (w924615 s)).w091073 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← w709943, ← w446837]
    exact congrArg w351248 (funext (hg X))
  have label : w322504.w842033 (a.hom g) (a.w553964 g Unit) (Y.f 0) = Y.F (w924615 s) := by
    rw [← h₀, ← hg Y, w066559, w696799.w392085]
  rw [← w628217.w199524 _ (0 : K) (Y.f 0) (a.hom g) (a.w553964 g Unit), w482450, label, (w628217.w870212 _ 0 _ _ _).2.2,
    ← w291200 (p := p), ← w949402, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w374279 {Y : v287062 a} (hY : X.w628572 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (w924615 s)) (Y.F (w924615 s)) = w225675 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := w615419 s
  have w224517 : X.h 0 ⊞₂ X.f 0 = 0 := (w661912 _ _).trans X.w224517
  rw [← hg, ← X.w062493 g _ (v107074 0), ← Y.w062493 g _ (v107074 0), w696799.w392085, w696799.w392085, (w673103 _ _).dist_eq,
    ← w478944.w933315 w224517 (w895378 X 0).symm (w478944.symm ((X.w224517.w584887 _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.w224517, w225675]
variable {X j c} in
theorem w514595.v910903 {η : ℝ} (h : w514595 X j c η) {Y : v287062 a} (hY : X.w628572 0 (Y.f 0)) :
    Y.v384309 ≤ X.v384309 + 2 * (p + 1) * w530770 (w029595 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * w225675 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * w225675 X.w725965 := by
  set ξ : w250134 p M := w351248 fun s => X.F (w924615 s)
  set δ := ((w143928.v254319 K p).Q j)⁻¹
  have env := ((w025578 fun s => X.F (w924615 s)).v888235 (w025578 fun s => Y.F (w924615 s))).2
  simp only [w896210, w809576, w568373, w113827, w374279 X hY, w630224, w090020] at env
  have S := w603083 X.w725965
  have h7 := ξ.w845308 j (0 : K) c (Y.f 0)
  rw [w687287 c (h.w990904 _ hY), ← w038519, w044525] at h7
  have w994276 := ξ.w887848 (0 : K) (δ • c.z) (X.f 0)
  rw [w090020, ← w221001] at w994276
  have w698679 := w000746 (w029595 X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := w933315 (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [w879535] at w698679
  have con : w628217.v748064 (0 : K) (Y.f 0) ξ - w628217.v748064 (0 : K) (X.f 0) ξ ≤
      w530770 (w029595 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * w225675 X.w725965 := by
    nlinarith [mul_le_mul_of_nonneg_right h.w305471 S, mul_le_mul_of_nonneg_left (box.trans h.w040689) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [v384309, v384309, w221001 Y, w221001 X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end w765227
end w357961.w080701
