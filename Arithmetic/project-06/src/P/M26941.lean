import P.M57689
import P.M64282

noncomputable section
namespace w439130.w777336
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333 w029703

namespace w651577
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem w913639 {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem v551462 (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : w534333.w625251 E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := w633867 (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (w439130.w056610.w637777.w211533
    (w257610 (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (w010690.w337037 P y)
  · exact w913639 (hT g _) hA (hE g _) Module.finrank_pos (w010690.w564298 F)
      (w913014 _)

theorem w419554 (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : w670783 (fun g => w300917 E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    w670783 (w300917 E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 w911673 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 w911673 F x hx hxb).imp (w439130.w056610.w637777.w211533 (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (w010690.w564298 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end w651577

theorem w259453 : w777336.w651577 := by
  intro hT
  have hB : ∀ a β, 1 ≤ w160121 a β := fun a β => by unfold w160121; exact w524158 _ (by norm_num)
  have mono : Monotone w502590 := fun a b hab => by
    unfold w502590
    exact w007911.w124848 _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold w762330 w579327 w074428
  dsimp only
  exact ⟨w771921 (S := fun g => size (depth g)) (C := fun g => size (v655071 g + 1)) (N := fun g => w381047 g)
      (T := fun g d => w160121 (g + 1 + d) (w554587 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    w651577.v551462 (S := fun g => size (depth g)) (C := fun g => size (v655071 g + 1)) (N := fun g => w381047 g)
      (T := fun g d => w160121 (g + 1 + d) (w554587 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    w651577.w419554 mono fun g => (hT g 0).2.2.2⟩

end w439130.w777336
