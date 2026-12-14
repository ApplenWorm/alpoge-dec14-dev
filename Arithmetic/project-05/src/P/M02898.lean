import P.M82585

noncomputable section

namespace w439130.v861911.v006515

open NumberField Height MvPolynomial Module

namespace w823169

variable {F : Type} [Field F]

theorem w522428 (hM : w484190) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ w111896 q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem w793304 {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem w841637 (hM : w484190) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : w111896 q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, w522428 hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem w596077 {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem w065565 (hM : w484190) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : w111896 q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, w522428 hM k D⟩ : w111896 q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, w522428 hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem w033226 {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ w032286 q m ∧ 2 ≤ w032286 q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold w032286
  omega

theorem v159485 {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (w032286 q m + 1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ w929594 q m * (c + d) := by
  set N := w032286 q m + 1
  have hN : 3 ≤ N := by have := (w033226 hq hm).2; omega
  have w462571 : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ w929594 q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ w929594 q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have w004267 : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul w004267 hsq
      _ = w929594 q m := by
        unfold w929594
        rw [← pow_add]
        congr 1
        omega
  have w463900 : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have w043364 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have w860464 : ((R - 1 : ℕ) : ℝ) ≤ w929594 q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ w929594 q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right w860464 hc, mul_le_mul_of_nonneg_left w463900 hd,
    mul_le_mul_of_nonneg_left h2' hd]

end w823169

open w823169 in
theorem w817821 : w823169 := by
  intro hN hM w951566 w880721 w376952 w736958 w546358 q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ w913095 f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + w929594 q m * (w913095 f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨w681542, -⟩ := w033226 hq hm
  set E := w032286 q m
  set R := (w111896 q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : w111896 q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel w681542] using h1.mul (hf b.2)
  obtain ⟨w996693, w557112⟩ := w880721 F q E _ e he (w951566 hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : w111896 q E => (e (w996693 μ)).coeff ν
  let w : w111896 q E → F := fun μ => eval x (e (w996693 μ))
  let A : Fin q × w111896 q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, w522428 hM p.1 E⟩ p.2
  have w759487 : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (w376952 F q E _ e w996693 he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, w065565 hM k E, Matrix.single_one_vecMul]
    rfl
  have w745081 : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ w557112, w759487, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * w913095 f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : w111896 q E × w111896 q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × w111896 q E => ((⟨Finsupp.single p.1 E, w522428 hM p.1 E⟩ :
        w111896 q E), p.2)) (fun p : w111896 q E × w111896 q E => M.adjugate p.1 p.2)
    have h2 := w736958 F (w111896 q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => w596077 f (w996693 μ).1.1 (w996693 μ).2 ν.1) w557112
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : w111896 q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : w111896 q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ w996693 :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (w841637 hM hx) (w793304 f hz hx)] at h1
    linarith [w546358 F q (E - m) x]
  have hconst := v159485 hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub w681542] at hw
  nlinarith

end w439130.v861911.v006515
