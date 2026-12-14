module
public import P.M17602
public import P.M19347

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w903466

variable {L : Type*} [w694147 L]

theorem w616284 (g : w560912 L → w560912 L) (hg : Isometry g) (w046396 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F w387038 : w560912 L} {o w737203 : ℝ} (w339905 : w560912.w880964 F w387038) (hy : w560912.w746031 F w387038 y)
    (hu : w560912.w746031 F w387038 u) (w295084 : g F = F) (w726112 : w530770 y F = 0) (huF : w530770 u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (w003997 : w530770 y u ≤ w530770 u (g y) + w737203) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * w737203 + 2 * o * (w225675 ((y ⊞₂ u) ⊞₂ F) + w225675 u) := by
  obtain ⟨p, hp⟩ : ∃ p : w560912 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have w254702 : ∀ x, w225675 (g x) = w225675 x := fun x => by
    unfold w225675
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, w661912 y u, w339905.w184614 hu hy, w661912 u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, w339905.w184614 hy hu]
  have w127114 : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, w046396]
  have w799519 : w530770 F (y ⊞₂ u) = 0 := by
    rw [w339905.w772878 hy hu, w044525 F y, w044525 F u, w726112, huF]; ring
  have hp2 : w225675 p ^ 2 = w225675 y ^ 2 + w225675 u ^ 2 + w225675 F ^ 2 + 2 * w530770 y u := by
    rw [hp, w909958 (y ⊞₂ u) F, w044525 (y ⊞₂ u) F, w799519, w909958 y u]; ring
  have hA : w530770 (y ⊞₂ F) p = w225675 y ^ 2 + w225675 F ^ 2 + w530770 y u := by
    rw [e1, w539883.w319931, w909958, w044525 (y ⊞₂ F) u, w339905.w828581 hy hu, w726112, huF,
      w044525 u y]; ring
  have hB : w530770 (g p) (g (y ⊞₂ F)) = w530770 (y ⊞₂ F) p := by rw [w044525, w723331 hg h0]
  have hC : w530770 (g p) (g (y ⊞₂ F)) - w530770 (g p) (y ⊞₂ F) ≤ w225675 p * o := by
    have h := w000746 (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [w254702] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (w603083 _))
  have hD : w530770 (g p) (y ⊞₂ F) + w530770 (g p) u ≤ w530770 (g p) p := by
    have h := w828581 (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : w530770 u (g y) + w530770 u (g (u ⊞₂ F)) ≤ w530770 u (g p) := by
    rw [w127114]; exact w828581 _ _ _
  have hF : w530770 u (u ⊞₂ F) - w530770 u (g (u ⊞₂ F)) ≤ w225675 u * o := by
    have h := w000746 u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (w603083 _))
  have hG : w530770 u (u ⊞₂ F) = w225675 u ^ 2 := by rw [w539883.w319931, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * w225675 p ^ 2 - 2 * w530770 (g p) p := by
    rw [v758105, w254702, w044525]; ring
  have hcu : w530770 (g p) u = w530770 u (g p) := w044525 _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, w003997]

theorem w114844 (g : w560912 L → w560912 L) (hg : Isometry g) (w046396 : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F w387038 a w841399 C w760416 w068942 w941262 w580499 : w560912 L} {w665457 κ H υ : ℝ} (w339905 : w560912.w880964 F w387038)
    (hy : w560912.w746031 F w387038 y) (hu : w560912.w746031 F w387038 u) (w295084 : g F = F)
    (w018205 : w560912.w880964 w941262 w580499) (w403242 : w560912.w746031 w941262 w580499 ((y ⊞₂ u) ⊞₂ F)) (w590433 : w560912.w746031 w941262 w580499 w841399)
    (w780940 : dist (g a ⊞₂ w941262) (w841399 ⊞₂ w941262) ≤ w665457) (hC : w841399 ⊞₂ C = w760416 ⊞₂ F) (w737560 : w560912.w746031 F w387038 w760416)
    (w202913 : w560912.w880964 w760416 w068942) (h1 : 0 ≤ w530770 F a) (h2 : 0 ≤ w530770 y C) (h3 : 0 ≤ w530770 u C) (h4 : 0 ≤ w530770 u w068942)
    (h5 : 0 ≤ w530770 F w068942) (w726112 : w530770 y F ≤ 0) (huF : w530770 u F ≤ 0) (hκ : w225675 F ^ 2 - κ ≤ w530770 F C) (hH : -H ≤ w530770 y w068942) (w202142 : υ ≤ w530770 u a) :
    w530770 y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * w225675 a +
      w665457 * w225675 ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : w560912 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at w403242 ⊢
  have w254702 : ∀ x, w225675 (g x) = w225675 x := fun x => by
    unfold w225675
    rw [← hg.dist_eq x 0, h0]
  have hpk : w560912.w746031 F w387038 p := by rw [hp]; exact w339905.w867545 (w339905.w867545 hy hu) w339905.w472739
  have s1 : w530770 a y + w530770 a u ≤ w530770 a p := by
    have h := w828581 a y u
    have h' := w828581 a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ w530770 a F := by rw [w044525]; exact h1
    linarith
  have s2 : w530770 a p = w530770 (g a) (g p) := (w723331 hg h0 a p).symm
  have w624511 : w530770 (g a) (g p) - w530770 (g a) p ≤ dist p (g p) * w225675 a := by
    have h := w000746 (g a) (g p) p
    rw [w254702, dist_comm] at h
    linarith [mul_comm (w225675 a) (dist p (g p))]
  have w886459 : w530770 p (g a) ≤ w530770 p w841399 + w665457 * w225675 p := by
    have h := w828581 p (g a) w941262
    have h' := w000746 p (g a ⊞₂ w941262) (w841399 ⊞₂ w941262)
    have h'' := w018205.w828581 w590433 w403242
    have w110434 := mul_le_mul_of_nonneg_left w780940 (w603083 p)
    linarith [mul_comm (w225675 p) w665457]
  have w407511 : w530770 p w841399 + w530770 p C ≤ w530770 p w760416 + w530770 p F := by
    have h := w828581 p w841399 C
    rw [hC, w339905.w828581 w737560 hpk] at h
    exact h
  have w215507 := w202913.w572674 p
  have w550863 : w530770 p F ≤ w225675 F ^ 2 := by
    have h : w530770 F p = w225675 F ^ 2 + w530770 F (y ⊞₂ u) := by
      rw [hp, w661912 (y ⊞₂ u) F, w539883.w319931]
    rw [w339905.w772878 hy hu, w044525 F y, w044525 F u] at h
    rw [w044525]; linarith
  have w228407 : w225675 F ^ 2 - κ ≤ w530770 p C := by
    have h := w828581 C (y ⊞₂ u) F
    have h' := w828581 C y u
    rw [← hp] at h
    linarith [w044525 C y, w044525 C u, w044525 C F, w044525 C p]
  have w092168 : -H ≤ w530770 p w068942 := by
    have h := w828581 w068942 (y ⊞₂ u) F
    have h' := w828581 w068942 y u
    rw [← hp] at h
    linarith [w044525 w068942 y, w044525 w068942 u, w044525 w068942 F, w044525 w068942 p]
  have c1 : w530770 a y = w530770 y a := w044525 _ _
  have c2 : w530770 a u = w530770 u a := w044525 _ _
  have w915672 : w530770 (g a) p = w530770 p (g a) := w044525 _ _
  linarith

end w883580.Field.w993584
