module
public import P.M89237
public import P.M49599

namespace w357961.w534253.w357961.w075803
export _root_.w357961.w075803 (w881442)
end w357961.w534253.w357961.w075803
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803.w284437
open _root_.w357961 _root_.w357961.w075803
open w903466 w357961.w080701
open _root_.w357961.w080701
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w785841 (x y z : M.F) : w881442 p x y z = v568159 p (w447294 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (w447294 K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [w447294, Fin.exists_fin_succ, eq_comm]
  unfold w881442 v568159
  convert (w771558 p _ _ _ _ fun v w573381 => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
  have e := fun i => w692289.extend_apply (f := w447294 K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases w573381 with rfl | rfl | rfl
  · simpa [w447294] using e 0
  · simpa [w447294] using e 1
  · simpa [w447294] using e 2

theorem w841019 (hM : M.v296260 = 1) (x y z : M.F) (s : OnePoint K) :
    w903466.w225675 (v568159 p (w447294 K) ![x, y, z] s) = w903466.w225675 (w881442 p x y z) := by
  rw [w785841]
  exact w333759 hM p w692289 _ s _

theorem w696301 (W : w058570 K) (g : w354531) (x y z : W.M.F) : g • w881442 p x y z = w881442 p (g • x) (g • y) (g • z) := by
  rw [w785841, w785841, w579752 p W g w692289]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem w871778 : w881442 p (0 : M.F) 0 0 = 0 := by
  unfold w881442
  simp only [ite_self]
  exact w686456 p _ _

theorem w092069 {n n' x y z : M.F} (hn : w560912.w880964 n n') (hx : w560912.w746031 n n' x) (hy : w560912.w746031 n n' y)
    (hz : w560912.w746031 n n' z) (a b c : ℝ≥0) :
    w881442 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = w881442 p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold w881442
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have w351979 := w406516 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at w351979
  rw [← w351979]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem w849279 {n n' : M.F} (h : w560912.w880964 n n') : w560912.w746031 n n' 0 := h.w083920.2 (w858241 n n')

theorem w277008 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : w560912.w880964 x₁ y₁) (o₂ : w560912.w880964 x₂ y₂) (w165681 : w560912.w880964 x₃ y₃)
    (w176717 : w560912.w746031 x₂ y₂ x₁) (w797429 : w560912.w746031 x₃ y₃ x₁) (w816443 : w560912.w746031 x₃ y₃ x₂) :
    w881442 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : w560912.w746031 x₃ y₃ (x₁ ⊞₂ x₂) :=
    w165681.w083920.2 (w478944.box w165681 (w165681.w083920.1 w797429) (w165681.w083920.1 w816443))
  have s₃ := w092069 p w165681 w797429 w816443 k₃ 1 1 0
  have s₂ := w092069 p o₂ w176717 (w849279 o₂) w176717 0 1 1
  have s₁ := w092069 p o₁ (w849279 o₁) (w849279 o₁) (w849279 o₁) 1 0 1
  simp only [one_smul, w903466.v720974, w360789, w305512, w871778, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem w682657 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : w560912.w880964 x₁ y₁) (o₂ : w560912.w880964 x₂ y₂) (w165681 : w560912.w880964 x₃ y₃)
    (w176717 : w560912.w746031 x₂ y₂ x₁) (w797429 : w560912.w746031 x₃ y₃ x₁) (w816443 : w560912.w746031 x₃ y₃ x₂)
    (i₁₂ : w903466.w530770 x₁ x₂ = 0) (w061828 : w903466.w530770 x₃ x₁ = 0) (w634231 : w903466.w530770 x₃ x₂ = 0) :
    w903466.w225675 (w881442 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (w903466.w225675 x₁ ^ 2 + w903466.w225675 x₂ ^ 2 + w903466.w225675 x₃ ^ 2) := by
  rw [w277008 p o₁ o₂ w165681 w176717 w797429 w816443]
  have e : w903466.w530770 x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [w478944.w772878 w165681 ((w165681.w083920.1 w797429).smul 2) ((w165681.w083920.1 w816443).smul 2),
      w659468, w659468, w061828, w634231]
    simp
  rw [w909958, w909958, w044525 _ ((2 : ℝ≥0) • x₃), w126598 2 x₃, e, w335579, i₁₂,
    w889675, w889675, w889675]
  push_cast
  ring

end w357961.w534253.w357961.w075803.w284437
