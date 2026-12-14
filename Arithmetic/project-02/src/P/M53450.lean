module
public import P.M16532

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {σ : v088177} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.w380327 → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace v088177

private theorem w757172 {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem w450533 {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact w757172 h0 h)

theorem w561856 (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (w573381 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : w856334 d q) :
    aevalAeval X₀ Y₀ (σ.w626054 N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [w626054, w270250, ← hu, ← w573381, hq.w113752]

theorem w808348 (h0 : aevalAeval X₀ Y₀ (G σ.w827718) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (w573381 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.w673880 G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.w095456 + 2) *
          aevalAeval X₀ Y₀ (σ.w673880 G N c) ^ σ.w095456) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.w095456 ^ 2 * (aevalAeval X₀ Y₀ (σ.w779542 G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.w827718)) ^ (σ.w095456 - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), w856334 (k * σ.w095456 ^ 2) q' → σ.v601116 G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.w095456 + 2) *
      aevalAeval X₀ Y₀ (σ.w673880 G N c) ^ σ.w095456) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.w095456 ^ 2 * (aevalAeval X₀ Y₀ (σ.w779542 G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.w827718)) ^ (σ.w095456 - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.w095456 + 2) * aevalAeval X₀ Y₀ (σ.w673880 G N c) ^ σ.w095456),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := w450533 h0 hT
  simp only [map_mul, map_pow] at h
  rw [w561856 hu w573381 hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.w498112 {x : σ.w420227 → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (w197318 x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (w872776 x (σ.s c 0)) = aevalAeval X₀ Y₀ (w872776 x (σ.s c 1)))
    (w573381 : v * aevalAeval X₀ Y₀ (w872776 x (σ.s c 0)) = aevalAeval X₀ Y₀ (w872776 x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (w872776 x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.w673880 (w399135 x) (w872776 x) c))) :
    aevalAeval u v (w399135 x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (w399135 x c))) ∧
      aevalAeval u v (w136368 x c (σ.s c 0)) * aevalAeval u v (w062203 x c) =
        aevalAeval u v (derivative (w399135 x c)) ^ (4 * σ.w095456 + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (w872776 x s) = aevalAeval u v (w136368 x c s) * κ ^ σ.wt s := by
  have hq := (w614655 x c).v367928
  have heq : aevalAeval u v (w399135 x c) = 0 := by
    have h1 := w757172 h0 (h.eqn c)
    rw [w561856 hu w573381 (w614655 x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [w673880, w561856 hu w573381 hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := w450533 (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := w808348 (G := w399135 x) (N := w872776 x) h0 hu w573381 hd hp
    have ht := fun s => hκ (σ.wt s) (w872776 x s) (w136368 x c s) (w315895 x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.w778034 c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end v088177

end w439130.w250134
