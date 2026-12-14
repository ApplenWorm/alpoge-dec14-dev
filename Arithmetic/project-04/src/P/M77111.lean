module

public import P.M84051
public import P.M49599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w284437
open w903466 w357961.w080701
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w785841 (x y z : M.F) : w881442 p x y z = v568159 p (w447294 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (w447294 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, w447294]
  rw [w881442, v568159, nodes]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ w573381)
  rw [w692289.extend_apply]
  fin_cases i <;> simp [w447294]

theorem w841019 (hM : M.v296260 = 1) (x y z : M.F) (s : OnePoint K) :
    w903466.w225675 (v568159 p (w447294 K) ![x, y, z] s) = w903466.w225675 (w881442 p x y z) := by
  rw [w785841, w333759 hM p w692289 _ s]

theorem w696301 (W : w058570 K) (g : w354531) (x y z : W.M.F) : g • w881442 p x y z = w881442 p (g • x) (g • y) (g • z) := by
  rw [w785841, w785841, w579752 p W g w692289]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem w871778 : w881442 p (0 : M.F) 0 0 = 0 := by
  simp only [w881442, ite_self, w686456]

theorem w092069 {n n' x y z : M.F} (hn : w560912.w880964 n n') (hx : w560912.w746031 n n' x) (hy : w560912.w746031 n n' y)
    (hz : w560912.w746031 n n' z) (a b c : ℝ≥0) :
    w881442 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = w881442 p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := w406516 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [w881442, w881442]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem w277008 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : w560912.w880964 x₁ y₁) (o₂ : w560912.w880964 x₂ y₂) (w165681 : w560912.w880964 x₃ y₃)
    (w176717 : w560912.w746031 x₂ y₂ x₁) (w797429 : w560912.w746031 x₃ y₃ x₁) (w816443 : w560912.w746031 x₃ y₃ x₂) :
    w881442 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, w560912.w880964 n n' → w560912.w746031 n n' 0 := fun h => h.w083920.2 (w858241 _ _)
  have e₁ := w092069 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := w092069 p o₂ w176717 (zero o₂) w176717 0 1 1
  have e₃ := w092069 p w165681 w797429 w816443 (w165681.w867545 w797429 w816443) 1 1 0
  simp only [one_smul, w903466.v720974, w360789, w305512, w871778, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem w682657 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : w560912.w880964 x₁ y₁) (o₂ : w560912.w880964 x₂ y₂) (w165681 : w560912.w880964 x₃ y₃)
    (w176717 : w560912.w746031 x₂ y₂ x₁) (w797429 : w560912.w746031 x₃ y₃ x₁) (w816443 : w560912.w746031 x₃ y₃ x₂)
    (i₁₂ : w903466.w530770 x₁ x₂ = 0) (w061828 : w903466.w530770 x₃ x₁ = 0) (w634231 : w903466.w530770 x₃ x₂ = 0) :
    w903466.w225675 (w881442 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (w903466.w225675 x₁ ^ 2 + w903466.w225675 x₂ ^ 2 + w903466.w225675 x₃ ^ 2) := by
  rw [w277008 p o₁ o₂ w165681 w176717 w797429 w816443, ← w658576, ← w658576, w889675, mul_pow, w909958, w909958,
    w903466.w044525 _ x₃, w165681.w772878 w797429 w816443, i₁₂, w061828, w634231]
  push_cast
  ring

end w357961.w075803.w284437
