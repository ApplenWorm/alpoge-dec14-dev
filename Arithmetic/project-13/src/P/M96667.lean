import P.M47644
import P.M08771

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w042895
open w357961 MvPolynomial NumberField w439130.v896959
open w439130.w000119.w357452 (w137327 w223511 w915336 w214858 w200685)
open w357961.w560388.w574028 (ex)

namespace w481252

section Degree
variable {R : Type} [CommRing R]

abbrev w182947 (r : ℕ) : Fin 2 → w966525 r := ![.inl 0, .inl 1]

theorem w938579 (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (w966525 r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem w230066 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem w453464 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (w597723 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (w182947 r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := w000119.w790259.w533942 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have w807921 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [w597723, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (w182947 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (w966525 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [w597723, Matrix.cons_val_one]
    have hC : (C n₀ * rename (w182947 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (w966525 r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((w938579 r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [w597723, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (w230066 _ _).trans (by omega)
    · exact (w230066 _ _).trans (by omega)
  · simp only [w597723, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (w966525 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (w966525 r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (w938579 r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [w597723, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (w230066 _ _).trans (by omega)
    · exact (w230066 _ _).trans (by omega)

end Degree

section w504285
variable {R : Type} [CommRing R] {r : ℕ}

theorem w326216 : Function.Injective (w182947 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem w891954 (G : MvPolynomial (Fin 2) R) (c : w966525 r →₀ ℕ) :
    (rename (w182947 r) G).coeff c = 0 ∨ ∃ u, (rename (w182947 r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (w182947 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ w326216 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem w027966 (G : MvPolynomial (Fin 2) R) (c : w966525 r →₀ ℕ)
    (x : w966525 r)
    (hx : x ∉ Set.range (w182947 r)) (hc : c x ≠ 0) :
        (rename (w182947 r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem w610116 {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : w966525 r) ∉ Set.range (w182947 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem w267263 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem w384305 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end w504285

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem w595124 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, w168457 (G.coeff c) ≤ o) (α : 𝓞 F) (m : w966525 r →₀ ℕ) (x : w966525 r)
    (hx : x ∉ Set.range (w182947 r)) (hm : m x ≠ 0) (c : w966525 r →₀ ℕ) :
    w168457 ((C α * rename (w182947 r) G - monomial m 1).coeff c) ≤ w168457 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [w027966 G m x hx hm, mul_zero, zero_sub, w223511, w915336]
    linarith [w779849 α]
  · rw [sub_zero]
    refine (w137327 _ _).trans (add_le_add le_rfl ?_)
    rcases w891954 G c with h | ⟨u, h⟩
    · rw [h, w214858]
      exact ho
    · rw [h]
      exact hG u

theorem w770263 (m₁ m₂ c : w966525 r →₀ ℕ) :
    w168457 ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (w966525 r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [w915336, w214858, w223511]

theorem w238050 {m₁ m₂ : w966525 r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : w966525 r →₀ ℕ) :
    w168457 ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (w966525 r) (𝓞 F)).coeff c) ≤
             w168457 k := by
  have hk := w779849 k
  have w081924 (p p' : MvPolynomial (w966525 r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, w081924, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [w915336, w214858, w223511]

theorem w426618 {x y z w : w966525 r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : w966525 r →₀ ℕ) :
    w168457 ((X x * X y + X z * X w - C k : MvPolynomial (w966525 r) (𝓞 F)).coeff c) ≤ w168457 k := by
  simp only [w267263, monomial_mul_monomial, one_mul]
  refine w238050 (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end w481252

open w481252 in
theorem w410792 : w481252 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨w453464 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : w168457 s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [w779849 s₀]
  have hsr : w168457 (s₀ ^ r) ≤ o := (w200685 s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [w597723, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : w966525 r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (w595124 G ho hG' _ _ (Sum.inl 3)
        (w610116 (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [w597723, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [w384305, ← pow_one (X (Sum.inl 6 : w966525 r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (w595124 G ho hG' _ _ (Sum.inl 6)
        (w610116 (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [w597723, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (w426618 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [w597723, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [w384305, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        w267263]
    exact (w770263 _ _ c).trans (by linarith)
  · simp only [w597723, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (w426618 (by simp) (by simp) M c).trans ?_
    linarith

end w439130.w906888.w042895
