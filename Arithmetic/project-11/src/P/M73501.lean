import P.M88220
import P.M41329
import P.M28886

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
namespace w055098
open _root_.NumberField MvPolynomial w439130.V.w618655

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem w697640 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w846426 {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    w578634 (fun i => (e i : F)) (fun i => (v i : F)) f = ((w578634 e v f : ℚ) : F) := by
  simp only [w578634, w697640, Rat.cast_sum, Rat.cast_mul]

theorem w915017 (w : AbsoluteValue F ℝ) {p n : ℕ}
    (w107972 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (w578634 e v f) ≤ padicNorm p (aeval e f) * c) :
    w (w578634 (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [w846426, w697640, w107972, w107972, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem w123898 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : w578634 y u
    (X a) = u a := by
  classical
  simp [w578634, pderiv_X, Pi.single_apply]

theorem w414053 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    w578634 y u (X a - X b) = u a - u b := by
  rw [← w123898 y u a, ← w123898 y u b]
  simp only [w578634, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem w017618 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    w578634 y u (C 1 + X i) = u i := by
  rw [← w123898 y u i]
  simp only [w578634, map_add, pderiv_C, zero_add]

theorem w586498 (w727006 : w450958) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (w727006 σ σ g g' P P).1 h hP

theorem w721313 (w727006 : w450958) {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w727006 σ σ 0 0 0 0).2.2.1 i

theorem w302706 (w727006 : w450958) {σ : Type} (i j : σ) : v992012 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (w727006 σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (w721313 w727006 i)
      ((w727006 σ σ 1 1 (X j) 0).2.2.2.2.1 (w721313 w727006 j))

theorem w506055 (w727006 : w450958) {σ : Type} (i : σ) : v992012 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (w727006 σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((w727006 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (w721313 w727006 i)

theorem v818318 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.w188650 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.v073861 h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.v904578 h2 h2) (by norm_num)⟩

theorem w589636 (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (w589636 B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem w361611 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (w018697.v716576 z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [w018697.v716576, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end w403962.w179356.w018697.w055098

namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open _root_.NumberField MvPolynomial w439130.V.w618655
    w403962.w179356.w018697.w055098

theorem w431920 : w018697.w055098 := by
  intro w727006 w683356 radical w050328 strict G G' hG speed g d m F _ _ τ z R e v a w375690 hinj hint
      w062432 he w573381 w167078
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at w573381
  have w524668 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← w524668]
  obtain ⟨w896707, w808111⟩ := v818318 hG g
  have w503436 : g + 2 + 2 ≤ G (g + 2) := hG.1.w188650 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨w558785, w851052, hw, -⟩ := w683356 F
  apply w290609.v730844.w403689
  intro w
  obtain ⟨hn, w107972, -, -⟩ := hw w
  obtain ⟨p, w683248⟩ : ∃ p, w558785 w = p := ⟨_, rfl⟩
  rw [w683248] at w107972
  have := Fact.mk p.2
  have w729679 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using w290609.v730844.w296730 (F := F) w107972 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (w050328 _ hB0).2 F w.1 hw1
    have w573277 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ w851052 w := w107972
    have hΛ : ∀ f, v992012 (G (g + 2)) f →
        w.1 (w578634 (w018697.v716576 z) (w018697.w117464 z β) f) ≤ ((1 : ℚ) : ℝ) ^ w851052 w * w.1
            (aeval (w018697.v716576 z) f) := by
      intro f hf
      rw [he, w573381]
      have h := w167078 f (w586498 w727006 w896707 hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact w915017 w.1 w573277 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (w586498 w727006 (by omega) (w721313 w727006 a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    w290609.v730844.w794822 (hint a) w)
    rw [one_mul, w123898, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (w589636 (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial w808111)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (w729679 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have w527694 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have w237598 : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using w290609.v730844.w741433 (F := F) w107972 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have w264725 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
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
    have w454381 : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => w237598 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk w844260 =>
      w454381 k (Nat.dvd_factorial hk w844260)
    have w857782 : w018697.w733139 w'.1 (G (g + 2)) 1 := by
      have hT := (w050328 _ hB0).2 F w'.1 hw1
      rwa [w454381 _ (Nat.factorial_dvd_factorial w896707)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ w851052 w' with w629838
    have w437587 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, v992012 (G (g + 2)) f →
        w'.1 (w578634 (w018697.v716576 z) (w018697.w117464 z β) f) ≤ Λ * w'.1 (aeval (w018697.v716576 z) f) := by
      intro f hf
      rw [he, w573381]
      have h := w167078 f (w586498 w727006 w896707 hf) p p.2
      refine w915017 w'.1 hv' e v f (by positivity) (h.trans ?_)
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
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (w586498 w727006 (by omega) (w302706 w727006 a₁ b₁)) w857782 hinj w437587.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, w414053, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := w361611 z hint i
        rwa [he] at h
      have h := w290609.v730844.w794822 hc w'
      rw [w616323] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) w143865).1 h
    have w862710 : ∀ i, w'.1 (w018697.w117464 z β i) ≤ 1 := by
      intro i
      rw [w573381]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have w731994 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := w167078 (X i) (w586498 w727006 (by omega) (w721313 w727006 i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [w123898, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have w310858 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := w167078 (C 1 + X i)
              (w586498 w727006 (by omega) (w506055 w727006 i)) p p.2
          have w000881 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [w000881, if_pos (Or.inr w310858), w310858, w017618] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast w731994)
    have w094685 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) w143865
    have hlt := strict F w'.1 d Λ z β hw1 w094685 (fun k hk w453312 => hunit k hk (by omega))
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

end w403962.w179356.w018697
