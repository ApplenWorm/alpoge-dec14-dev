module
public import P.M08839
public import P.M36251

@[expose] public section

noncomputable section

open scoped NNReal

namespace w883580.Field.v690086.w993584.w155113

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.w993584

variable {P : Nat.Primes} {M : w322504.{0} (w637941 P)} (j : ℕ)

theorem w361703 {ξ : w628217 (w035765 P) M} (hξ : ξ.w106031) :
    ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ).w106031 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w198013 (K := w637941 P) (p := (P : ℕ)) j hξ

theorem v892529 (ξ : w628217 (w035765 P) M) (s : OnePoint (w637941 P)) :
    ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ).v892529 s = ξ.v892529 ((w035765 P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w776245 (K := w637941 P) (p := (P : ℕ)) j ξ s

theorem w362796 (ξ : w628217 (w035765 P) M) : w225675 ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ) = w225675 ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w972352 (K := w637941 P) (p := (P : ℕ)) j ξ

theorem w466530 (ξ : w628217 (w035765 P) M) (y : M.F) :
    w530770 ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ) (w628217.w220534 (w035765 P) y) = w530770 ξ (w628217.w220534 (w035765 P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w952095 (K := w637941 P) (p := (P : ℕ)) j ξ y

theorem w821795 (ξ : w628217 (w035765 P) M) (s : OnePoint (w637941 P)) (z : M.F) (r : ℝ≥0) :
    w628217.v748064 s (r • z) ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * w628217.v748064 ((w035765 P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := w614616 (K := w637941 P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [w471485] at h
  exact h

theorem w972818 : (w035765 P).up j ((0 : w637941 P) : OnePoint (w637941 P)) = ((0 : w637941 P) : OnePoint (w637941 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := w149437 (K := w637941 P) (p := (P : ℕ)) j (0 : w637941 P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem w830120 (a : w637941 P) :
    (w035765 P).up j (a : OnePoint (w637941 P)) = ((a ^ ((P : ℕ) ^ j) : w637941 P) : OnePoint (w637941 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w149437 (K := w637941 P) (p := (P : ℕ)) j a

theorem v769256 : (w035765 P).up j (OnePoint.infty : OnePoint (w637941 P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w671948 (K := w637941 P) (p := (P : ℕ)) j

theorem w620601 {ξ : w628217 (w035765 P) M} (hξ : ξ.w106031) :
    ((w628217.v254319 (Λ := w035765 P) (M := M))^[j] ξ).v201174 = (P : ℝ) ^ j * ξ.v201174 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := w101167 (K := w637941 P) (p := (P : ℕ)) j hξ
  rw [w471485] at h
  exact h

end w883580.Field.v690086.w993584.w155113
