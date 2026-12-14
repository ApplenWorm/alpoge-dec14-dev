module
public import P.M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959

namespace w357452
variable {F : Type} [Field F] [NumberField F]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)

theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold w168457
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem w223511 (x : 𝓞 F) : w168457 (-x) = w168457 x := by
  unfold w168457 house
  push_cast
  rw [map_neg, norm_neg]

theorem w337652 (n : ℤ) : w168457 (n : 𝓞 F) = v023688 n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold w168457 v023688
  rw [h, house_intCast, Int.cast_abs]

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by
  have h := w337652 (F := F) 1
  push_cast at h
  rw [h]
  simp [v023688]

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by
  have h := w337652 (F := F) 0
  push_cast at h
  rw [h]
  simp [v023688]

theorem w200685 (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero => simp [w915336]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [w137327 (x ^ n) x]

theorem w796135 (n : ℤ) : 0 ≤ v023688 n := Real.log_nonneg (le_max_left _ _)

section w042895
variable {R : Type} [CommRing R] {r : ℕ}

abbrev w182947 (r : ℕ) : Fin 2 → w667447 r := ![w667447.w136368, w667447.v198511]

theorem w326216 : Function.Injective (w182947 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem w435202 (G : MvPolynomial (Fin 2) R) : w011551 R r G = rename (w182947 r) G := by
  unfold w011551
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem w472997 (G : MvPolynomial (Fin 2) R) (c : w667447 r →₀ ℕ) :
    (w011551 R r G).coeff c = 0 ∨ ∃ u, (w011551 R r G).coeff c = G.coeff u := by
  rw [w435202]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (w182947 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ w326216 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem w084727 (G : MvPolynomial (Fin 2) R) (c : w667447 r →₀ ℕ) (x : w667447 r)
    (hx : x ∉ Set.range (w182947 r)) (hc : c x ≠ 0) : (w011551 R r G).coeff c = 0 := by
  rw [w435202]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem w371271 : (w667447.v537254 : w667447 r) ∉ Set.range (w182947 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem w789833 : (w667447.w433116 : w667447 r) ∉ Set.range (w182947 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem w185956 {ι : Type} (s : Finset ι) (f : ι → w667447 r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (w667447 r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end w042895

theorem w202963 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, w168457 (G.coeff c) ≤ o) (c : w667447 r →₀ ℕ) : w168457 ((w011551 (𝓞 F) r G).coeff c) ≤ o := by
  rcases w472997 G c with h | ⟨u, h⟩
  · rw [h, w214858]
    exact ho
  · rw [h]
    exact hG u

theorem w595124 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, w168457 (G.coeff c) ≤ o) (α : 𝓞 F) (m : w667447 r →₀ ℕ) (x : w667447 r)
    (hx : x ∉ Set.range (w182947 r)) (hm : m x ≠ 0) (c : w667447 r →₀ ℕ) :
    w168457 ((C α * w011551 (𝓞 F) r G - monomial m 1).coeff c) ≤ w168457 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [w084727 G m x hx hm, mul_zero, zero_sub, w223511, w915336]
    linarith [w779849 α]
  · rw [sub_zero]
    linarith [w137327 α ((w011551 (𝓞 F) r G).coeff c), w202963 G ho hG c]

end w357452

open w357452 in
theorem w494981 : w357452 := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : v023688 s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [w796135 s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [v748800, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X w667447.v537254), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (w595124 G ho hG _ _ w667447.v537254 w371271 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := w200685 (s₀ : 𝓞 F) r
      rw [w337652] at this
      linarith
  · simp only [v748800, Matrix.cons_val_one]
    rw [w737894, w185956, ← pow_one (X w667447.w433116), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (w595124 G ho hG _ _ w667447.w433116 w789833 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [w337652]
      linarith
  · simp only [v748800, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X w667447.zeta), ← pow_one (X w667447.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : w667447 r →₀ ℕ => m w667447.zeta) h2
      simp at this
    · rw [sub_zero, w915336]
      linarith
    · rw [zero_sub, w223511, w337652]
      linarith
    · rw [sub_zero, w214858]
      linarith
  · simp only [v748800, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [w314870, w185956, ← pow_one (X w667447.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, w223511, w915336, w214858] <;> linarith
  · simp only [v748800, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have w081924 (p q : MvPolynomial (w667447 r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X w667447.w073645), ← pow_one (X w667447.w136368), ← pow_one (X w667447.w214677),
      ← pow_one (X w667447.v198511), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, w081924, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 w911673 h7
    · have := congrArg (fun m : w667447 r →₀ ℕ => m w667447.w073645) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : w667447 r →₀ ℕ => m w667447.w073645) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : w667447 r →₀ ℕ => m w667447.w073645) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, w915336]
      linarith
    · have := congrArg (fun m : w667447 r →₀ ℕ => m w667447.w214677) (h5.trans w911673.symm)
      simp at this
    · rw [zero_add, sub_zero, w915336]
      linarith
    · rw [add_zero, zero_sub, w223511, w337652]
      linarith
    · rw [add_zero, sub_zero, w214858]
      linarith

end w439130.w000119
