import P.M47429

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V.v817492 w439130.V.w618655 w351061
open Fintype (card)

namespace w615395

theorem w468602 {σ F : Type} [CommRing F] (w : σ → F) (t : F) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ (aeval w).toRingHom t = aeval (fun o => o.elim t w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem w126999 {σ : Type} (Q : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none Q) = Polynomial.derivative (optionEquivLeft ℤ σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rcases o with _ | s
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul] <;> ring
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem w211382 {σ F : Type} [CommRing F] {w : σ → F} {t : F} {Q : MvPolynomial (Option σ) ℤ}
    (h : ∀ k, aeval w ((optionEquivLeft ℤ σ Q).coeff k) = 0) : aeval (fun o => o.elim t w) (pderiv none Q) = 0 := by
  rw [← w468602, w126999, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  have h0 : (optionEquivLeft ℤ σ Q).map (aeval w).toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact h k
  rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero]

theorem w785180 {σ ν : Type} (l : ν) :
    Function.Injective (fun o : Option σ => o.elim (Sum.inr l) Sum.inl : Option σ → σ ⊕ ν) := by
  intro o o' h
  rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all

theorem w494874 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) {i j : ν} (h : i ≠ j) :
    pderiv (Sum.inr j) (v211985 R i) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars ?_
  intro hj
  unfold v211985 at hj
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ (R i) hj)
  rcases o with _ | s
  · simp at ho; exact h ho
  · simp at ho

theorem w741308 {σ F : Type} {r : ℕ} (x : σ ⊕ Fin r → F) (l : Fin r) :
    x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
  funext o
  rcases o with _ | s <;> rfl

section Point
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
  {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F}

theorem w822129 (htan : v732650 (v211985 R) x V) (l : Fin r) :
    (optionEquivLeft ℤ σ (R l)).eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr l)) = 0 := by
  rw [w468602, ← w741308, ← aeval_rename]
  exact htan.1 l

theorem v706051 (htan : v732650 (v211985 R) x V) (l : Fin r) :
    ∃ k, aeval (x ∘ Sum.inl) ((optionEquivLeft ℤ σ (R l)).coeff k) ≠ 0 := by
  by_contra w264725
  push Not at w264725
  apply htan.2.1
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  rw [Matrix.of_apply]
  by_cases hj : l = j
  · subst hj
    rw [show pderiv (Sum.inr l) (v211985 R l) =
        rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
        pderiv_rename (w785180 l) none (R l), aeval_rename, w741308]
    exact w211382 w264725
  · rw [w494874 R hj, map_zero]

end Point

theorem w509291 (w482950 : w450958) {σ : Type} {r g g' : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    (hg : g ≤ g') (h : ∀ l, v992012 g (R l)) (l : Fin r) : v992012 g' (v211985 R l) := by
  obtain ⟨hmono, -⟩ := w482950 (Option σ) (σ ⊕ Fin r) g g' (R l) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w482950 (Option σ) (σ ⊕ Fin r) g' g' (R l) 0
  exact w994600 (hmono hg (h l)) _

theorem w932011 (w482950 : w450958) {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (h : v992012 g P) :
    w596923 g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w306891, -⟩ := w482950 σ σ g g 0 0
  exact w306891 P h

theorem v159485 {a β E N K1 K2 d r : ℕ} (hE : 1 ≤ E) (w745764 : E ^ 2 + 2 * E + 3 ≤ 11 ^ 161)
    (hN : N ≤ 2 ^ ((a + β + 2) * a)) (hK1 : K1 ≤ 2 ^ (((a + β + 2) * E + 1) * E))
    (hK2 : 1 + r * K2 ≤ 2 ^ (β + (a + β + 2) * E + 1)) (hd : d ≤ 2 ^ a) :
    N * K1 * (1 + r * K2) * d ≤ w252182 a β := by
  have h1 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (β + 1) * ((a + 2) * (a + E ^ 2 + E) + E + 1 + a) := by
    calc _ ≤ (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a +
          ((a * β + β) * (a + E ^ 2 + E) + β * (E + a)) := Nat.le_add_right _ _
      _ = _ := by ring
  have w536068 : a + E ^ 2 + E ≤ (a + 11) * (E ^ 2 + E + 1) := by
    calc _ ≤ (a + E ^ 2 + E) + (a * E ^ 2 + a * E + 10 * E ^ 2 + 10 * E + 11) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2b : E + 1 + a ≤ (a + 11) ^ 2 * (E + 2) := by
    calc _ ≤ (E + 1 + a) + (a ^ 2 * E + 2 * a ^ 2 + 22 * a * E + 43 * a + 120 * E + 241) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2 : (a + 2) * (a + E ^ 2 + E) + E + 1 + a ≤ (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) := by
    have w957186 : (a + 2) * (a + E ^ 2 + E) ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) :=
      Nat.mul_le_mul (by omega) w536068
    calc _ ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) + (a + 11) ^ 2 * (E + 2) := by
          linarith [w957186, h2b]
      _ = _ := by ring
  have h3 : (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 163 := by
    calc (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 2 * 11 ^ 161 := Nat.mul_le_mul_left _ w745764
      _ ≤ (a + 11) ^ 2 * (a + 11) ^ 161 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 11) ^ 163 := by rw [← pow_add]
  have w354342 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (a + 11) ^ 163 * (β + 1) :=
    h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans (mul_comm _ _).le)
  unfold w252182
  calc N * K1 * (1 + r * K2) * d ≤ 2 ^ ((a + β + 2) * a) * 2 ^ (((a + β + 2) * E + 1) * E) *
        2 ^ (β + (a + β + 2) * E + 1) * 2 ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hK1) hK2) hd
    _ = 2 ^ ((a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.pow_le_pow_right two_pos w354342

end w615395

open w615395 in
theorem w668971 : w615395 := by
  intro w204204 w482950 w875129 hQ w674493 hR F σ _ _ _ _ a β r R x V hP w661122 w202979 _ _
  obtain ⟨hda, hr, hRb, -, htan⟩ := hP
  have w424931 : v155653 0 (w522146 0) (w522146 0)^[9] := ⟨(w204204 0).1, fun _ => le_rfl⟩
  have w144602 : ∀ b, (w522146 0)^[9] b ≤ (b + 2) ^ (11 ^ 18) := fun b => by
    have := (w204204 0).2.1 9 b
    rwa [zero_add, zero_add, show 2 * 9 = 18 from rfl] at this
  have w465117 := hQ _ _ _ w424931
  have w082438 := w674493 _ _ _ w424931
  have w051453 := hR _ _ _ w424931
  obtain ⟨E, w400209, w745764, w075897⟩ : ∃ E, 1 ≤ E ∧ E ^ 2 + 2 * E + 3 ≤ 11 ^ 161 ∧ ∀ b, (w522146 0)^[9] b ≤ (b + 2) ^ E :=
    ⟨11 ^ 18, Nat.one_le_pow _ _ (by norm_num), by norm_num, w144602⟩
  generalize (w522146 0)^[9] = G at w465117 w082438 w051453 w075897
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ F = d := ⟨_, rfl⟩
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  rw [hd] at hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w372449 : (0 : ℝ) < d := by linarith
  have w994962 : (d : ℝ) ≠ 0 := w372449.ne'
  have w774704 : ∀ y : F, ht y = logHeight₁ y / d := fun y => by rw [← hd]; unfold ht; rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ s, logHeight₁ (x (Sum.inl s)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  obtain ⟨T, hT⟩ : ∃ T, ∑ l, logHeight₁ (x l) = T := ⟨_, rfl⟩
  have e : ∀ (K U : ℝ), K * (1 + U / d) * d = K * (d + U) := fun K U => by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ w994962]
  have w432456 : ∀ j, logHeight₁ (x (.inr j)) ≤ (G (2 ^ β) : ℝ) * d * (1 + S) := by
    intro j
    have h := w051453 (2 ^ β) F σ (x ∘ Sum.inl) (x (.inr j)) (optionEquivLeft ℤ σ (R j))
      (w932011 w482950 (hRb j)) (v706051 htan j) (w822129 htan j)
    simp only [w774704, Function.comp_apply] at h
    rw [← Finset.sum_div, hS, div_le_iff₀ w372449, e] at h
    have w736210 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg w736210 hS0) (sub_nonneg.2 hdR)]
  have w438916 : T ≤ S + r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
    have h2 : ∑ j : Fin r, logHeight₁ (x (.inr j)) ≤ r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
      calc _ ≤ ∑ _j : Fin r, ((G (2 ^ β) : ℝ) * d * (1 + S)) := Finset.sum_le_sum fun j _ => w432456 j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hT, Fintype.sum_sum_type, hS]
    linarith
  have hg : card σ + r ≤ a + 2 ^ β := by omega
  have w876209 := w082438 (a + 2 ^ β) σ (Fin r) F (v211985 R) x V
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hg) (w509291 w482950 (Nat.le_add_left _ _) hRb) htan
  have w083319 : ∀ I : σ → σ ⊕ Fin r, logHeight₁ (w015344 x V I) ≤
      (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) := by
    intro I
    have h := w465117 (G (a + 2 ^ β)) F (σ ⊕ Fin r) x (w015344 x V I) (w876209.2.2 I)
    simp only [w774704] at h
    rw [← Finset.sum_div, hT, div_le_iff₀ w372449, e] at h
    have hK : (0 : ℝ) ≤ G (G (a + 2 ^ β)) := Nat.cast_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have w736210 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdR hS0, mul_nonneg (mul_nonneg hr0 w736210) (mul_nonneg w372449.le (by linarith : (0:ℝ) ≤ 1 + S))]
  have hsum : w449595 (w015344 x V) (fun I s => x (I s)) w661122 w202979 ≤
      (((card σ + r) ^ card σ : ℕ) : ℝ) * ((G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S))) := by
    calc _ ≤ ∑ I : σ → σ ⊕ Fin r, logHeight₁ (w015344 x V I) := w875129 F (σ → σ ⊕ Fin r) σ _ _ w661122 w202979
      _ ≤ ∑ _I : σ → σ ⊕ Fin r, (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) :=
          Finset.sum_le_sum fun I _ => w083319 I
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  have hpa : a < 2 ^ a := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hm : 2 ^ (a + β + 2) = 2 ^ a * 2 ^ β * 4 := by rw [pow_add, pow_add]; norm_num
  have hg2 : a + 2 ^ β + 2 ≤ 2 ^ (a + β + 2) := by rw [hm]; nlinarith
  have w681542 : 1 ≤ (a + β + 2) * E := by nlinarith
  have w048693 : G (a + 2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
    (w075897 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hg2 E)
  have w558977 : 2 ≤ 2 ^ ((a + β + 2) * E) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) w681542
  have hK1 : G (G (a + 2 ^ β)) ≤ 2 ^ (((a + β + 2) * E + 1) * E) := by
    refine (w075897 _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ E
    rw [pow_succ]
    omega
  have hK2 : 1 + r * G (2 ^ β) ≤ 2 ^ (β + (a + β + 2) * E + 1) := by
    have h1 : G (2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
      (w075897 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) E)
    have h2 : r * G (2 ^ β) ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.mul_le_mul hr h1
    have h3 : 1 ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, pow_add]
    generalize r * G (2 ^ β) = u at h2 ⊢
    generalize 2 ^ β * 2 ^ ((a + β + 2) * E) = v at h2 h3 ⊢
    omega
  have hN : (card σ + r) ^ card σ ≤ 2 ^ ((a + β + 2) * a) := by
    rw [pow_mul]
    calc (card σ + r) ^ card σ ≤ (2 ^ (a + β + 2)) ^ card σ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ (a + β + 2)) ^ a := Nat.pow_le_pow_right (by positivity) (by omega)
  have w484462 : d ≤ 2 ^ a := by omega
  have hC := v159485 w400209 w745764 hN hK1 hK2 w484462
  have w784561 : (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) ≤
      (w252182 a β : ℝ) := by exact_mod_cast hC
  have w463900 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using h2)
  rw [hS]
  calc w449595 (w015344 x V) (fun I s => x (I s)) w661122 w202979 ≤ _ := hsum
    _ = (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) * (1 + S) := by
        push_cast; ring
    _ ≤ (w252182 a β : ℝ) * (1 + S) := mul_le_mul_of_nonneg_right w784561 (by linarith)
    _ ≤ Real.log |(discr F : ℝ)| + (w252182 a β : ℝ) * (1 + S) := by linarith

end w439130.V.w121505
