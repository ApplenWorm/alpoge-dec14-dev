import P.M15463

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w520994

theorem w244230 {x y : ℂ} (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    ‖w339964 x - w339964 y‖ * (‖1 - x ^ 2‖ * ‖1 - y ^ 2‖) = 2 * (‖x - y‖ * ‖x + y‖) := by
  have h : (w339964 x - w339964 y) * ((1 - x ^ 2) * (1 - y ^ 2)) = 2 * ((x - y) * (x + y)) := by
    unfold w339964
    field_simp
    ring
  simpa using congrArg norm h

theorem w906538 {d : ℕ} (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
  simpa using (congrArg norm (w395032.w708379 w)).symm

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem w540953 (hn : 0 < n) (he : Even n) (ht : t ≠ 0)
    (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, ‖w339964 (z i) - w339964 (z j)‖) * ‖1 - z i ^ 2‖ ^ n * (4 * ‖t‖) * ‖z i‖ *
      ‖1 + z i‖ ^ 2 = ‖1 - z i ^ 2‖ * (2 ^ (n + 1) * ‖t‖ ^ 2) * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun j _ =>
    w244230 (w996252 ht hz i) (w996252 ht hz j)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have h1 := w654909 hz
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 := w574333 hn he ht hz i
  have h3 := w768081 hz i
  rw [← h1]
  linear_combination (‖1 - z i ^ 2‖ * ‖z i‖ * ‖1 + z i‖ ^ 2) * h +
    (‖1 - z i ^ 2‖ * 2 ^ n * (‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)) * h2 +
    (‖1 - z i ^ 2‖ * 2 ^ n * (2 * ‖t‖)) * h3

theorem w776872 (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) :
    ‖t‖ * 4 ^ (2 * n + 1) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w339964 (z i) - w339964 (z j)‖ ^ 2 =
      (2 ^ (n + 1)) ^ (n + 1) * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => w540953 hn he ht hz i
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    w917531 hn hz, w947398 hz, w654909 hz] at h
  have h0 : 4 * ‖t‖ ^ (2 * n + 3) ≠ 0 := by positivity
  rw [w906538 fun i => w339964 (z i)]
  apply mul_left_cancel₀ h0
  linear_combination h

end w520994

end w439130.w705092.w564828
