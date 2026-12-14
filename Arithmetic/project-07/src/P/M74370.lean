module
public import P.M12132

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w420291 (a b : ZMod p) :
    ∑ u : Fin 2 → ZMod p, ZMod.stdAddChar (u 1 * a + u 0 * b) =
      if a = 0 ∧ b = 0 then ((p : ℂ) ^ 2) else 0 := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod p)).symm, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    AddChar.map_add_eq_mul]
  have hψ := ZMod.isPrimitive_stdAddChar p
  have key : ∀ x : ZMod p, ∑ y : ZMod p, ZMod.stdAddChar (y * a) * ZMod.stdAddChar (x * b) =
      (∑ y : ZMod p, ZMod.stdAddChar (y * a)) * ZMod.stdAddChar (x * b) := fun x => by
    rw [Finset.sum_mul]
  simp only [key, ← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]

private lemma w044369 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w246524 (w246524 φ) X = φ X := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold w246524
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val']
  simp only [Finset.mul_sum, Finset.sum_mul]
  have w424931 : ∀ w u : Fin 2 → ZMod p, (p : ℂ)⁻¹ * ((p : ℂ)⁻¹ *
      (φ !![X 0 0, w 0; X 1 0, w 1] * ZMod.stdAddChar (w 0 * u 1 - w 1 * u 0)) *
        ZMod.stdAddChar (u 0 * X 1 1 - u 1 * X 0 1)) =
      ((p : ℂ) ^ 2)⁻¹ * φ !![X 0 0, w 0; X 1 0, w 1] *
        ZMod.stdAddChar (u 1 * (w 0 - X 0 1) + u 0 * (X 1 1 - w 1)) := by
    intro w u
    rw [show u 1 * (w 0 - X 0 1) + u 0 * (X 1 1 - w 1) =
      (w 0 * u 1 - w 1 * u 0) + (u 0 * X 1 1 - u 1 * X 0 1) by ring, AddChar.map_add_eq_mul]
    ring
  simp only [w424931]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, w420291]
  rw [Fintype.sum_eq_single ![X 0 1, X 1 1]]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, and_self, ite_true]
    rw [← Matrix.eta_fin_two X]
    field_simp
  · intro w hw
    have hc : ¬(w 0 - X 0 1 = 0 ∧ X 1 1 - w 1 = 0) := by
      rintro ⟨h1, h2⟩
      refine hw (funext fun i => ?_)
      fin_cases i
      · simpa using sub_eq_zero.1 h1
      · simpa using (sub_eq_zero.1 h2).symm
    simp [hc]

private lemma w641888 {φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hφ : ∀ X, φ (-X) = φ X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : w246524 φ (-Y) = w246524 φ Y := by
  unfold w246524
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Fin 2 → ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : !![(-Y) 0 0, (-u) 0; (-Y) 1 0, (-u) 1] = -!![Y 0 0, u 0; Y 1 0, u 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Equiv.neg_apply]
  rw [hm, hφ]
  congr 2
  simp only [Pi.neg_apply, Matrix.neg_apply]
  ring

private lemma w019225 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (φ : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (fun Y => ∑ i, c i * φ i Y) X = ∑ i, c i * w246524 (φ i) X := by
  simp only [w246524, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

omit [Fact p.Prime] in
private lemma w205822 (w513829 : w207341) {τ₁ : ℍ} (h0 : w949631 τ₁ ≠ 0)
    (h1 : w949631 τ₁ ≠ 1728) {a b : Fin 2 → ZMod p} (hab : w709496 0 p a τ₁ = w709496 0 p b τ₁) :
    w102959 p a τ₁ = w102959 p b τ₁ := by
  have hj := w513829 τ₁
  have hΔ : w062041 τ₁ ≠ 0 := by
    intro hd
    rw [w383786, hd, div_zero] at hj
    exact h0 hj.symm
  have h4 : w235363 τ₁ ≠ 0 := by
    intro hc
    rw [w383786, hc, zero_pow three_ne_zero, zero_div] at hj
    exact h0 hj.symm
  have w911673 : w325411 τ₁ ≠ 0 := by
    intro hc
    have w954857 : w235363 τ₁ ^ 3 ≠ 0 := pow_ne_zero _ h4
    have : w383786 τ₁ = 1728 := by
      rw [w383786, w062041, hc, zero_pow two_ne_zero, sub_zero]
      field_simp
    exact h1 (hj ▸ this)
  simp only [w709496] at hab
  rw [div_left_inj' hΔ] at hab
  exact mul_left_cancel₀ (mul_ne_zero h4 w911673) hab

private lemma w970512 (hS : w786731) (w513829 : w207341) {τ₁ : ℍ}
    (h0 : w949631 τ₁ ≠ 0) (h1 : w949631 τ₁ ≠ 1728) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      w709496 0 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) τ₁ = w709496 0 p u τ₁) :
    (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 := by
  have pm : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u = u ∨
        (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u = -u := by
    intro u hu
    by_contra w713276
    rw [not_or] at w713276
    exact (hS p _ u (w860992 h hu) hu w713276.1 w713276.2).1 τ₁
      (w205822 w513829 h0 h1 (hh u hu))
  set M := (h : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  have e1 := pm ![1, 0] (by intro h; simpa using congrFun h 0)
  have e2 := pm ![0, 1] (by intro h; simpa using congrFun h 1)
  have w694113 := pm ![1, 1] (by intro h; simpa using congrFun h 0)
  have w754179 : M 1 0 = 0 := by
    rcases e1 with e | e <;> simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun e 1
  have w254759 : M 0 1 = 0 := by
    rcases e2 with e | e <;> simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun e 0
  rcases w694113 with e | e
  · have a := congrFun e 0
    have b := congrFun e 1
    simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, w754179, w254759] at a b
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, w754179, w254759]
  · have a := congrFun e 0
    have b := congrFun e 1
    simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, w754179, w254759] at a b
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, w754179, w254759]

private lemma w531589 {σ ι : Type*} [Fintype ι] [DecidableEq (σ → ℂ)]
    (P : ι → σ → ℂ) (i₀ : ι) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (P i) g = if P i = P i₀ then 1 else 0 := by
  let s : ∀ i, P i ≠ P i₀ → σ := fun i hi => Classical.choose (Function.ne_iff.1 hi)
  have hs : ∀ i (hi : P i ≠ P i₀), P i (s i hi) ≠ P i₀ (s i hi) := fun i hi =>
    Classical.choose_spec (Function.ne_iff.1 hi)
  refine ⟨∏ i, if hi : P i = P i₀ then 1 else
    MvPolynomial.C (P i₀ (s i hi) - P i (s i hi))⁻¹ *
      (MvPolynomial.X (s i hi) - MvPolynomial.C (P i (s i hi))), fun j => ?_⟩
  rw [map_prod]
  split_ifs with hj
  · refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · simp
    · have : P i₀ (s i hi) - P i (s i hi) ≠ 0 := sub_ne_zero.2 (hs i hi).symm
      simp [hj, this]
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

private lemma w637532 (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (Y₀ Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ)
    (P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ)
    (hP : P = fun (h : GL (Fin 2) (ZMod p)) (w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
      w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ w136914.2.1) τ) :
    ∑ m ∈ g.support, g.coeff m * w597505 (MvPolynomial.monomial m 1) Y₀ 0 Y τ =
      ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        MvPolynomial.eval (P h) g else 0 := by
  subst hP
  unfold w597505
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  · simp

theorem w017363 (hW : w341627) (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341)
    {τ₁ : ℍ} (h0 : w949631 τ₁ ≠ 0) (h1 : w949631 τ₁ ≠ 1728) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (w573381 : ∀ X, v (-X) = v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, w935269 (F i)) ∧
      ∀ X, ∑ i, a i * F i X τ₁ = v X := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ,
      P = fun (h : GL (Fin 2) (ZMod p)) (w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
        w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ w136914.2.1) τ₁ :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := w531589 P 1
  have hsep : ∀ h, P h = P 1 →
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 := by
    intro h hh
    refine w970512 hS w513829 h0 h1 h fun u hu => ?_
    have := congrFun hh (0, ⟨u, hu⟩)
    simp only [hP, Units.val_one, Matrix.adjugate_one, Matrix.one_mulVec] at this
    exact this
  obtain ⟨w, hw⟩ : ∃ w, w = w246524 v := ⟨_, rfl⟩
  have hwe : ∀ Y, w (-Y) = w Y := hw ▸ w641888 w573381
  set N : ℂ := ((Finset.univ.filter fun h => P h = P 1).card : ℂ) with hN
  have w595136 : N ≠ 0 := by
    rw [hN, Nat.cast_ne_zero]
    exact Finset.card_ne_zero.2 ⟨1, by simp⟩
  have key : ∀ Y, ∑ Y₀, w Y₀ / N * ∑ m ∈ g.support,
      g.coeff m * w597505 (MvPolynomial.monomial m 1) Y₀ 0 Y τ₁ = w Y := by
    intro Y
    simp only [w637532 g _ Y τ₁ P hP, hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ h : GL (Fin 2) (ZMod p), ∑ Y₀, w Y₀ / N *
        (if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then (if P h = P 1 then (1 : ℂ) else 0)
          else 0) = if P h = P 1 then w Y / N else 0 := by
      intro h
      by_cases hh : P h = P 1
      · simp only [hh, ite_true]
        rcases hsep h hh with e | e
        · simp [e]
        · have : ∀ Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p), (Y = Y₀ * -1) ↔ (Y₀ = -Y) := fun Y₀ => by
            rw [mul_neg_one]; exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
          simp only [e, this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true, hwe]
      · simp [hh]
    simp only [inner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hN]
    field_simp
  let ι := Matrix (Fin 2) (Fin 2) (ZMod p) × g.support
  let F' : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ := fun i =>
    w154874 (MvPolynomial.monomial i.2.1 1) i.1 0
  let a' : ι → ℂ := fun i => w i.1 / N * g.coeff i.2.1
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, F' ∘ e.symm, a' ∘ e.symm, fun i =>
    w868824 hW hE hG _ _ _, fun X => ?_⟩
  rw [show ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X τ₁ = ∑ i, a' i * F' i X τ₁ from
    Equiv.sum_comp e.symm (fun i => a' i * F' i X τ₁)]
  have hF : ∀ i, F' i X τ₁ = w246524 (fun Y =>
      w597505 (MvPolynomial.monomial i.2.1 1) i.1 0 Y τ₁) X := fun i => rfl
  simp only [hF]
  rw [← w019225, ← w044369 v X, ← hw]
  congr 1
  funext Y
  rw [← key Y, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Y₀ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort g.support]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [a']
  ring

end w387988
