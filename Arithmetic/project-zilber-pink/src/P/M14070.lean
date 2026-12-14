import Mathlib
import P.M22590
import P.M37629

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

open Polynomial

noncomputable section

instance w595736 : IsAlgClosed w340002 :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def w211169 (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def w297251 {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def v739701 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def w370804 : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * w211169 k (Ψ j)

def w533548 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ w528275 N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial w340002)),
        LinearIndependent w340002 b → Φ = ∑ j, C (C (b j)) * w211169 w340002 (Ψ j) →
          ∀ x y : ℂ, w528275 N x y ↔ ∀ j, evalEval x y (w211169 w340002 (Ψ j)) = 0

def w534748 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial w340002)),
    ∀ x y : ℂ, w528275 N x y ↔ ∀ j, evalEval x y (w211169 w340002 (Ψ j)) = 0

def w668849 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), w528275 N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def w790561 : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (w297251 t) x → IsAlgebraic (w297251 t) y →
      (minpoly (w297251 t) x).natDegree ≤ m → (minpoly (w297251 t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : w340002), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) w340002,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def w053420 : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (w297251 t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def w414025 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def w244819 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def w400965 : Prop := w414025 ∧ w244819

def w408847 : Prop := v739701 ∧ w370804 ∧ w533548 ∧ w668849 ∧ w790561 ∧ w400965

theorem w662735 (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (w211169 k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold w211169
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem w472758 (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * w211169 k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * w211169 k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, w662735,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem w350807 (w513829 : w099071.J.w108132) (hD : w370804) (hC : w533548) : w534748 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := w513829 N hN
  obtain ⟨q, b, Ψ, hb, w554030⟩ := hD w340002 Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb w554030⟩

theorem w970675 (h : w668849) (N : ℕ) (x y : ℂ) (hxy : w528275 N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem w557536 (h : w790561) : w053420 := by
  intro r t ht m x hx w795580
  have halg : IsAlgebraic (w297251 t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (w297251 t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg w795580 w795580 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : w340002)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end w099071.C
