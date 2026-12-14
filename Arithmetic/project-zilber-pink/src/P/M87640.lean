import P.M93528
import P.M86607
import P.M22567
import P.M02416
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074)
variable {n l : ℕ} {H : w555103 n l} {Λ : v574918 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ w457498 t : w427199 n F}
variable (E : w193074 p ε K F)
theorem w059557 : w380013.w082373 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.w226299
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.w630540.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => w073250 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : w207723 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  have w747542 := w443908 E γ
  obtain ⟨r1, r2, w080042⟩ := w629621 w561207 h
  obtain ⟨w, m, hw, m1, w066881, w894543, ⟨s, s1, w', s2, w624511⟩, g, w586492, ν, hν, ⟨k, w456038, r⟩, y, w223984, y2, w501625⟩ := w665999 E γ
    (w892324 E γ (u c2 (by omega)) (w073250 E (Nat.coprime_of_lt_prime E.w630540.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (v168626 E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, w731638⟩ := w629621 w513058 w586492
  obtain ⟨w475049, w303567, w824431⟩ := w629621 w561207 w456038
  have w321930 := w962140 (w082909 (H := H) ν E.v) w303567
  have r' : ϱ⁻¹ = k⁻¹ * H.w857491 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ w962140 (w823280 E.ι g2) w321930)
  obtain ⟨t, t1, t2, k₀, w823203, w748634, z, w617143, w020316, w209388⟩ := o097893 E w321930 (w := w) (by
    rwa [r', r, Matrix.map_mul, w873598, mul_assoc, v745273 (w823280 E.ι w731638)] at hw) γ hν w456038 rfl m1 w066881 w894543 (fun i f => f.2) (by omega)
  replace w823203 := w359530 inf_le_left w823203
  obtain ⟨w087246, w105579, w358612⟩ := w629621 w513058 (mul_mem w823203 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := w147120 (E.σ : K →+* K) w513058.two (w785121 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), w775528 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem w087246 (v678372 E γ hν (mul_mem (mul_mem g1 a) w586492) (by
      have := b.w391106 (w271482 w747542 w456038) (w271482 w747542 w475049)
      rw [mul_one, w303567, r', r] at this
      simpa only [w284523, Matrix.map_mul, mul_assoc, v745273 w303567, w303567, mul_one] using this))) (mul_mem w823203 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem w586492 (w515524 le_top (mul_mem w823203 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ w080042).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ w321930).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← w501625, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 w321930, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨w886459, w407511, w215507⟩ := w629621 w561207 (w907598 E γ s1)
  have w550863 : v174850 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem w087246 w223984) (sg (mul_mem (w359530 inf_le_left w748634) s1)), ?_⟩, w436783 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (w084739.1 b), w815408 E γ h h1 (a _ (.inl rfl)) bs ?_ y2 w501625 pl rfl, s.map E.ι,
    ⟨w515524 le_top (w907598 E γ s1), fun j f => (w550863.ex w561207 (w907598 E γ s1) j).imp fun i e => w550863.v345744 f e.1⟩, _,
    mul_mem (mul_mem (w907598 E γ w087246) (w359530 inf_le_left w617143)) (w907598 E γ s1), w084739.2 ?_, ?_⟩
  · rw [← w994034 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.w857491 w624511, v745273 (w573136 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, v745273 (w823280 E.ι w731638), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (w271482 w747542 w475049) (w436783.2 fun i j => ?_)) (w271482 w747542 (w907598 E γ (mul_mem w823203 s1)))
    rw [w555103.w857491, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.w630540.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((w145921 E.w630540.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem w087246 w223984) (sg (mul_mem w823203 s1))
  · have := w020316.w391106 (w271482 w747542 (w907598 E γ w087246)) (w271482 w747542 (w907598 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, w823280 E.ι w358612] at this
  · convert w142278 w550863 w407511 w209388 w624511 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at w105579
    simp only [mul_assoc, v745273 (w823280 E.ι w731638), v745273 (w823280 E.ι w105579)]
end w581521.w476069.w413174
