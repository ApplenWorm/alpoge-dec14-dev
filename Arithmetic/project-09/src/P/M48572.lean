import P.M55803
import P.M22394

noncomputable section

namespace w439130.w824234.w700125

open MvPolynomial V.w052580 V.w618655 w906534

section Bounds

variable (hB : w450958)
include hB

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (hB σ σ g g' P P).1 h hP

theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hB σ τ g g P P
  exact h hP f

theorem w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g P P
  exact h hP i

theorem w439607 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g 0 0
  exact h R hR

theorem w313189 {σ : Type} (i : σ) (k : ℕ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 (2 ^ k * g) ((pderiv i)^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    exact w954167 hB ih i

end Bounds

theorem w667719 {n : ℕ} (a : ℂ) (t : Fin n → ℂ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o => o.elim a t) G = ((optionEquivLeft ℤ (Fin n) G).map (aeval t).toRingHom).eval a := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w285803 {n : ℕ} (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) (pderiv none G) = Polynomial.derivative (optionEquivLeft ℤ (Fin n) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some, mul_comm]

theorem w191546 {n : ℕ} (k : ℕ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) ((pderiv none)^[k] G) = Polynomial.derivative^[k] (optionEquivLeft ℤ (Fin n) G) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w285803, ih]

theorem w668848 (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (fun l : Fin (T.length + 1) => x ((i :: T).get l)) =
      (fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length := by
  funext l
  cases l using Fin.cases <;> simp

theorem w533155 (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (v189870 (x i) (v918387 T x) ∘ Fin.val) ∘ (_root_.finSuccEquiv T.length).symm =
      fun o => o.elim (x i) fun l => x (T.get l) := by
  funext o
  cases o with
  | none => simp [v189870]
  | some j =>
    simp only [Function.comp_apply, finSuccEquiv_symm_some, Fin.val_succ, Option.elim_some]
    show v918387 T x j = _
    simp [v918387]

theorem w400622 {p : Polynomial ℂ} {a : ℂ} (hp : p ≠ 0) (ha : p.eval a = 0) :
    ∃ k, k + 1 ≤ p.natDegree ∧ (Polynomial.derivative^[k] p).eval a = 0 ∧
      (Polynomial.derivative^[k + 1] p).eval a ≠ 0 := by
  open Polynomial in
  have hm0 : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).2 ha
  refine ⟨p.rootMultiplicity a - 1, ?_, isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  · rw [Nat.sub_add_cancel hm0, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' p)
  · rw [Nat.sub_add_cancel hm0, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)

theorem w794808 (s : ℕ) {T : List ℕ} (x : ℕ → ℂ) (h : ¬ T.Nodup) : w371575 (s * s + s + 1) T x := by
  rw [List.nodup_iff_injective_get] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, hab, w713276⟩ := h
  simp only [List.get_eq_getElem] at hab
  refine ⟨X a - X b, fun h0 => w713276 (X_injective (sub_eq_zero.1 h0)), ⟨?_, ?_⟩, by simp [hab]⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · show w681076 (X a - X b) ≤ _
    have h1 := w603815 (X a : MvPolynomial (Fin T.length) ℤ) (-X b)
    rw [w981166, ← sub_eq_add_neg, X, X, w608056, w608056] at h1
    exact h1.trans ((Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 1 (s * s + s))).trans' le_rfl)

end w439130.w824234.w700125
