import P.M47644
import P.M10020
import P.M35917
import P.M08771

noncomputable section
namespace w439130.w906888.w042895
open MvPolynomial

theorem w592411 : w375800 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [w597723, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end w439130.w906888.w042895

end

noncomputable section
namespace w439130.w906888.w042895
open NumberField w439130.v896959

variable {F : Type} [Field F] [NumberField F]

private theorem w430759 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem w560976 {u v : ℝ} (w573381 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) w573381 (zero_le_one.trans (le_max_left _ _)))

private theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  unfold w168457
  rw [← Real.log_mul (w430759 _).ne' (w430759 _).ne']
  refine Real.log_le_log (w430759 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (w560976 (house_nonneg _))

private theorem w170482 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem w936728 (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835 v023688 w168457
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((w170482 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem w732037 : w246908 := fun _ _ _ x y => ⟨w137327 x y, w936728 x⟩

end w439130.w906888.w042895

end

noncomputable section
namespace w439130.w906888.w042895
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w682044

theorem w523075 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : w300491 p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (w199037 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (w317477 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [w317477, WittVector.coeff_mk]
  rw [w199037, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem v467074 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end w682044

theorem w308051 : w682044 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, w682044.w523075]
  exact pow_ne_zero _ (pow_ne_zero _ (w682044.v467074 ha))

end w439130.w906888.w042895

end

noncomputable section
namespace w439130.w906888.w042895
open MvPolynomial NumberField w439130.v896959 w439130.w000119

theorem w618993 : w272142 := by
  intro F _ _ q j G B hq hG hsq w254759 hB w639332
  have w273139 : w051846 j G = w381272 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, w428092, -⟩ := w687051 (𝓞 F) (j : 𝓞 F) G
  have w227713 : Squarefree (map (algebraMap (𝓞 F) F) (w051846 j G)) := by
    rw [w273139, w428092, map_natCast]
    exact w642953 w687051 F _ _ hsq
  exact w367093 w232617 w875930 w278890 F q (w051846 j G) B hq
      (hhom q hG) w227713 w254759 hB w639332

end w439130.w906888.w042895

end

noncomputable section
namespace w439130.w906888.w042895
open MvPolynomial w439130.w000119

namespace w541874

theorem w551248 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end w541874

open w541874 in
theorem w948340 : w541874 := by
  intro F _ _ p _ σ q G w965044 u w hq hG hrel hg hΔ
  have w000881 : w009707 (map σ G) 0 1 = σ (eval ![0, 1] G) := w551248 σ G
  have w428092 : u.map σ * w193011 (map σ G) + w.map σ * Polynomial.derivative
      (w193011 (map σ G)) =
      Polynomial.C (σ w965044) := by
    rw [w608369.w507568, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := w080047 p q (map σ G) hq (hG.map σ) (w000881 ▸ hg) (σ w965044) (u.map σ)
      (w.map σ) hΔ w428092
  exact ⟨θ, hinj, by rw [hfac, w000881]; rfl⟩

end w439130.w906888.w042895

end
