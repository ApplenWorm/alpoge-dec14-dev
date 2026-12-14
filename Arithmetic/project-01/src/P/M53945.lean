import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401.L

open Finset

theorem w150598 : w655437 → w710748 → w394847 := by
  classical
  intro alg step c K m ι A μ _ _ _ S κ ρ L H w478944 F pt P hs hb hm hκ w575353 r1
  induction m generalizing ι μ S L H w478944 F pt P with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨b, -, P', h1, h2⟩ := alg.2.1 _ _ P (P.image pt) (fun a b => pt a = b)
      (fun a ha => ⟨_, mem_image_of_mem _ ha, rfl⟩) hP
    have h3 := (K.out hs.1).2.2.2.2.2 H (P.image pt) hs.2.1 (forall_mem_image.2 fun a ha =>
      ⟨fun i => (hs.2.2 a ha).1 i (by simp [card_eq_zero.1 hm]), (hs.2.2 a ha).2⟩)
    exact ⟨P', ⟨h1.1, h1.2.trans (by gcongr; simpa using h3)⟩, Submodule.span ℝ {fun l => F l b},
      (finrank_span_le_card _).trans (by simp), fun a ha => ⟨_, Submodule.mem_span_singleton_self _,
        fun l => by simp [h2 a ha]; positivity⟩⟩
  | succ m ih =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨L', H', w439577, F', w189535, P', h1, h2, h3, h4, h5⟩ := step c K ι A μ S κ ρ L H w478944 F pt P hs hb
      (card_pos.1 (by omega)) hκ w575353 r1 hP
    obtain ⟨P'', w911673, V, h7, w376869⟩ := ih _ _ _ L' H' w439577 F' w189535 P' h2 h3 (by omega)
      (hκ.trans Nat.lt_two_pow_self)
    rw [show w731930 (m + c) (2 ^ S) = w731930 (m + 1 + c) S from (alg.2.2 (m + c) 1 S 0).1.trans
      (by rw [add_right_comm])] at w911673 w376869
    have w004267 : (w731930 2 S : ℝ) ≤ w731930 (m + 1 + c) S := by
      exact_mod_cast (alg.2.2 _ _ S S).2.1 (K.two.trans (Nat.le_add_left _ _)) le_rfl
    have w754179 : (1 : ℝ) ≤ w731930 2 S := by exact_mod_cast Nat.one_le_two_pow
    generalize (w731930 (m + 1 + c) S : ℝ) = X at *
    have w206190 : 0 < X := by linarith
    refine ⟨P'', ⟨w911673.1.trans h1.1, h1.2.trans ((mul_le_mul (div_le_div_of_nonneg_right w004267 (by positivity))
      w911673.2 (by positivity) (by positivity)).trans_eq (by field_simp; ring))⟩, LinearMap.range (∑ i : Fin (κ + 1),
        LinearMap.funLeft ℝ ℝ (Prod.mk i) ∘ₗ V.subtype ∘ₗ LinearMap.proj (φ := fun _ => V) i),
      (LinearMap.finrank_range_le _).trans ?_, fun a ha => ?_⟩
    · rw [Module.finrank_pi_fintype, sum_const, card_fin, pow_succ']
      exact Nat.mul_le_mul_left _ h7
    obtain ⟨b, w747348, w583709⟩ := h5 a (w911673.1 ha)
    obtain ⟨v, w573381, h12⟩ := w376869 a ha
    refine ⟨_, ⟨fun i => b i • ⟨v, w573381⟩, rfl⟩, fun l => (abs_sub_le _ _ _).trans ((add_le_add (w583709 l)
      (?_ : _ ≤ X * ((2 * X) ^ m * ρ ^ (κ + 1)))).trans ?_)⟩
    · simp only [LinearMap.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans ((sum_mul _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right (w747348.trans w004267) (by positivity))))
      change |_ - b i * v (i, l)| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h12 _) (abs_nonneg _)
    · have h13 := mul_le_mul_of_nonneg_right (w004267.trans (le_mul_of_one_le_right w206190.le
        (one_le_pow₀ (n := m) (by linarith : 1 ≤ 2 * X)))) (pow_pos w575353 (κ + 1)).le
      rw [pow_succ (2 * X)]
      generalize (2 * X) ^ m = Y at *
      generalize ρ ^ (κ + 1) = r at *
      linarith

end w920401.L
