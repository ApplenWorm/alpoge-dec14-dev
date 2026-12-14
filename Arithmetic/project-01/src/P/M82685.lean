import P.M56622

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.T
open w901613.K
open E291425 (w687479)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (v954643 K N)}

theorem w376713 {σ : K →+* w687479} (C : w478944 σ m) {G : Fin 3 → v514832 w687479 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : w687479, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, w087246, w105579⟩ := E291425.v560693 _ m (fun i => (C.hom.1 i).map σ) fun y a => C.w458269 y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← w105579, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := w711479 C 0 0
  obtain ⟨t, ht⟩ := (v838904.w857491 w687479 1 (n + m)).v870094 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (w087246 i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem w660878 (s : K →+* L) (μ) : map s (w544947 K N m μ) = w544947 L N m μ := by unfold w544947; split_ifs <;> simp
abbrev w529675 (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def w727134 (c : w529675 m → L) (i : Fin 3) : v514832 L 1 := ∑ μ, c (i, μ) • w544947 L 1 m μ
theorem w258290 (c : w529675 m → L) (i) : (w727134 c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (w622490 μ)
theorem w469324 (s : K →+* L) (c : w529675 m → K) (i) : map s (w727134 c i) = w727134 (s ∘ c) i := by
  simp [w727134, smul_eq_C_mul, w660878]

end w901613.T
