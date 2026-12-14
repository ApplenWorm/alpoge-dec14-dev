import P.M42110
import P.M78070
import P.M90615
import P.M62478

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119

namespace w619467

private lemma w904643 (k : ℕ) : 32 * (k + 1) ^ 2 ≤ w949398 k := by
  unfold w949398
  have h : 0 < w066321 k := by unfold w066321; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k) := Nat.mul_le_mul_left _ (by omega)

private lemma w111933 {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ w949398 k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := w904643 k
  nlinarith

end w619467

open w619467 in
theorem w549591 : w619467 := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w161319 _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    w098952 (v692232.w697493 q) (w697623 q t) (w341637 q t) d q t hd hq
  have hcard : Fintype.card (w000119.w667447 (w265872 q t)) = w265872 q t ^ 2 + 10 := by simp; ring
  change Fintype.card (w000119.w667447 (w265872 q t)) ≤ w131092 d q t at h2
  change d + 1 ≤ w131092 d q t at h4
  change w697623 q t + 1 ≤ w131092 d q t at h5
  have ha : w244532 d q t ≤ w949398 (w131092 d q t) := w111933 (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ w265872 q t ^ 2 + 10 → c * d ≤ w244532 d q t := fun c hc => by
    unfold w244532; nlinarith
  refine v569708 w316249 w781435 w851393.w835963 w080047 (v692232.w697493 q) (w697623 q t) (w341637 q t) d q t
    _ _ hd hq (v692232.w568179 q _) ?_
  change w763284 d (w000119.w667447 (w265872 q t)) (Fin 5) (w697623 q t + 1) (d + 1) (w131092 d q t)
    (B (w244532 d q t) (w949398 (w131092 d q t)))
    ((B (w244532 d q t) (w949398 (w131092 d q t)) + 1) * w949398 (w131092 d q t))
  exact w054233.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold w244532; omega) (Nat.succ_pos _)
      (by unfold w244532; omega) (by unfold w244532; nlinarith) ha)

end w439130.v262029.w451509.w139836.w042895
