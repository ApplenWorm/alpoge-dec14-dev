import P.M92273
import P.M35996

noncomputable section

namespace w439130.w611278.w960669.w375718

open MvPolynomial Matrix w439130.w611278 w439130.w611278.w960669 w595962 w277889 w242173.K w439130.V.w618655
open scoped Nat

variable {g M s D : ℕ}

section w057328
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : w767388 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.v707039 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : w767388 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.v904578 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem w690557 (h : w767388 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.v049081 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem w869321 (h : w767388 G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ w438239 g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have w646646 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.w397981 b)
  have hσ := (w559222 g).trans (mul_le' h hg0 hg0)
  have hMg := w690557 h w646646 hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.v435866 (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := w690557 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := w690557 h (mul_le' h hMg hMg) hg0
  have hb : w438239 g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.v435866 hg0)
  have hd := mul_le' h (h.v435866 hg0) (w690557 h (mul_le' h w646646 h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem w865291 (h : w767388 G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (w008383 g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have w646646 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.w397981 b)
  have hσ := (w559222 g).trans (mul_le' h hg0 hg0)
  have hMg := w690557 h w646646 hg0
  have w432643 := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.v435866 (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := w690557 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have w890298 : w438239 g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.v435866 hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have w291209 := mul_le' h (h.v435866 hg0) (w690557 h (mul_le' h w646646 h12) hg0)
  have ha := mul_le' h (w690557 h (mul_le' h w432643 w432643) hs0) (w690557 h (mul_le' h (mul_le' h hs0
    (w690557 h w432643 hg0)) hg0) hD0)
  have hf : w008383 g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h w890298 hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.w089393 hD0))) hσ) (w690557 h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := w690557 h (mul_le' h (w690557 h hg1 hD0) (mul_le' h (w690557 h w291209 hD0)
      (mul_le' h (h.w089393 hD0) (w690557 h (mul_le' h (w690557 h (add_le' h (mul_le' h w646646 hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end w057328

theorem w698775 : Fintype.card (Fin g → w246527 g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem w063832 : Fintype.card ((Fin s → w935068 g M × w935068 g M) ×
    (Fin D → Fin s × (Fin g → w246527 g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (w246527 g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem w043924 (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → w246527 g M) :
    (M : ℂ) ^ g * w536392 M τ E = (of fun i k => (M : ℂ) * v049955 τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * v049955 τ (E i) k) = (M : ℂ) • of fun i k => v049955 τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem w290918 {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    w301791 M (w536392 (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := w869321 hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ w976298 E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (w698775.trans (h1.trans (hG.2 _)))
  · have h := w787938.det (H := {ξ | w421579 (v348260 M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * v049955 (v348260 M ξ) (E i) k) fun i k => w984455 (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, w043924]
  · rw [Nat.cast_pow, w043924]
    refine (w004440 _ fun i k => w575038 (K := 4 * (g + 1)!) (by positivity) w976298 _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem w057355 (hH : w915145) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    w301791 M (fun τ => w205698 (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := w865291 hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω w711513 w976298 q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (w063832.trans (h1.trans (hG.2 _)))
  · have h := w787938.v227210 (H := {ξ | w421579 (v348260 M ξ)}) (s := Finset.univ) fun j _ => w245652 q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, w702625 hH hξ]
  · rw [Nat.cast_pow, w702625 hH w711513, norm_prod]
    calc ∏ j, ‖w791924 q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact w738554 hM (by positivity) (by exact_mod_cast w976298) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end w439130.w611278.w960669.w375718

namespace w439130.w611278.w960669

open w439130.w611278.w960669.w375718

theorem w489328 : w375718 := fun hH _ _ hG _ _ hM =>
  ⟨w290918 hG hM, fun _ _ => w057355 hH hG hM⟩

end w439130.w611278.w960669
