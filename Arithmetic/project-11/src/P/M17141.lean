import P.M62208
import P.M28886
import P.M73501

section

noncomputable section
namespace w403962.w179356.v298554.w781464
open w439130 w439130.V w439130.V.w704960 MvPolynomial w439130.V.w704960.w018697

theorem v719382 {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem w594040 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : w613172 B 1 ξ)
    (a : Fin d) :
    w768802 B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [v719382] at hd

theorem w689459 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : w613172 B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : w768802 B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, v719382] at hd
  exact hd

theorem w650585 {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have w573381 : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end w403962.w179356.v298554.w781464

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 _root_.NumberField MvPolynomial w439130.V.w704960.w018697
  w179356.v298554.w781464

theorem w753309 : w781464 := by
  intro w683356 radical w050328 strict B d m F Φ _ _ τ z R e v a ξ w600512 hDL hinj hint w062432 he w573381 w167078
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at w573381
  have w524668 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← w524668]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos w600512
  have w808111 : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨w558785, w851052, hw, -⟩ := w683356 F
  apply w290609.v730844.w403689
  intro w
  obtain ⟨hn, w107972, -, -⟩ := hw w
  obtain ⟨p, w683248⟩ : ∃ p, w558785 w = p := ⟨_, rfl⟩
  rw [w683248] at w107972
  have := Fact.mk p.2
  have w729679 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using w290609.v730844.w296730 (F := F) w107972
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (w050328 B hB0).2 F w.1 hw1
    have w573277 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ w851052 w := w107972
    have hΛ : ∀ i, w.1 (w578634 (v716576 z) (w117464 z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ w851052 w * w.1 (aeval (v716576 z) (ξ i)) := by
      intro i
      rw [he, w573381]
      have h := w167078 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact w179356.w018697.w055098.w915017 w.1 w573277 e v (ξ i) zero_le_one h
    have hs := w781464.w594040 hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact w290609.v730844.w794822 (hint a) w)
    rw [one_mul, w179356.w018697.w055098.w123898, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := w179356.w018697.w055098.w589636 B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (w729679 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have w527694 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have w237598 : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using w290609.v730844.w741433 (F := F) w107972 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have w264725 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← w524668]
    obtain ⟨hn', w616323, -, -⟩ := hw w'
    have hq' : w558785 w' = p := by
      by_contra w713276
      have := Fact.mk (w558785 w').2
      have h1 := w616323 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => w713276 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at w616323
    have w143865 : w851052 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ w851052 w' := w616323
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have w454381 : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => w237598 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk w844260 =>
      w454381 k (Nat.dvd_factorial hk w844260)
    have w857782 : w733139 w'.1 B 1 := by
      have hT := (w050328 B hB0).2 F w'.1 hw1
      rwa [w454381 _ (Nat.factorial_dvd_factorial w808111)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ w851052 w' with w629838
    have w437587 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (w578634 (v716576 z) (w117464 z β) (ξ i)) ≤
        Λ * w'.1 (aeval (v716576 z) (ξ i)) := by
      intro i
      rw [he, w573381]
      have h := w167078 i p p.2
      refine w179356.w018697.w055098.w915017 w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := w781464.w689459 hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ w857782 hinj
          w437587.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, w179356.w018697.w055098.w414053, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := w179356.w018697.w055098.w361611 z hint i
        rwa [he] at h
      have h := w290609.v730844.w794822 hc w'
      rw [w616323] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) w143865).1 h
    have w862710 : ∀ i, w'.1 (w117464 z β i) ≤ 1 := by
      intro i
      rw [w573381]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have w731994 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := w167078 j p p.2
        rw [hj, w179356.w018697.w055098.w123898, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (w781464.w650585 (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast w731994)
    have w094685 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) w143865
    have hlt := strict F w'.1 d Λ z β hw1 w094685
        (fun k hk w453312 => hunit k hk ((w453312.trans w600512).trans w808111))
      (fun b => w290609.v730844.w794822 (hint b) w') w862710 hdiff a
    have w385574 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := w616323 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [w629838]
      simpa using h
    rw [map_mul, w385574]
    exact (inv_mul_lt_iff₀ w437587).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R w062432 p.2 w527694 w264725 w hwp
  rw [← w524668] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (w729679 _)).trans hle

end w403962.w179356.v298554
