import P.M80082

noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial
open w357961.w080701 (w702044)

namespace w672365

variable (p : ℕ) [hp : Fact p.Prime]

def w434239 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem w292703 {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem w581112 {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem w243481 : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [w292703] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem w089257 : C (p : ℤ) * w434239 p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (w243481 p)
  simpa [w434239] using h

theorem w977662 : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (w434239 p) := by
  apply mul_left_cancel₀ (w581112 p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (w089257 p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination w243481 p - h

theorem w667798 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (w581112 p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [w292703] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem w389592 (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (w581112 p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [w292703] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem w044534 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (w434239 p) := by
  rw [WittVector.add_coeff, w977662]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have w573381 : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [w573381]
  rfl

theorem v541640 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, w667798]
  simp [WittVector.peval]

theorem w921505 (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, w389592 p hp2]
  simp [WittVector.peval]

theorem w206552 {S : Type} [CommRing S] [Algebra (w702044 p) S] (a b : S) :
    aeval ![a, b] (v978183 p) = aeval ![a, b] (w434239 p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (w702044 p) →ₐ[w702044 p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, w044534] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, v978183] at h ⊢
  exact h.symm

theorem w570009 : v978183 p = map (algebraMap ℤ (w702044 p)) (w434239 p) := by
  have h := w206552 (p := p) (S := MvPolynomial (Fin 2) (w702044 p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (w702044 p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := w702044 p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem w979969 : (w434239 p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← w089257] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end w672365

theorem w531320 : w672365 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, w672365.w921505 hp2 x⟩⟩
  · rw [w672365.w570009]
    exact (w672365.w979969 p).map _
  · rw [w672365.w044534, w672365.w206552]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (w702044 p) S), ← map_natCast (algebraMap (ZMod p) (w702044 p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [w672365.v541640, hS]
    ring

end w439130.Flat.v033979
