module
public import P.M53251
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem w839749 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem w419542 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := w839749 (p := p) (R := R) (n : ℤ)
  simpa using h

theorem w579035 {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem w598999 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem w200732 (i : Fin 2) (f : w669257 p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem w570907 {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, w839749]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem w187332 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * w861641 p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, w570907, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [w861641, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem w057602 (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (w116538 p Ψ) = X 0 ^ (p - 1) * pderiv 0 (w454857 p Ψ) ^ p - w454857 p Ψ ^ (p - 1) * pderiv 0 (w454857 p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have w512847 : pderiv 0 (w861641 p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (w187332 (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      w579035, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [w116538, w454857, w598999, w512847, map_sub, map_mul, map_pow, map_X, w570907]

theorem w938715 (b : ℕ) (u v : w669257 p) :
    w908460 p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [w908460, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem w690772 {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (w439130.v447140.wt a b) Ψ d) :
    (w454857 p Ψ).IsWeightedHomogeneous (w439130.v447140.wt a b) d := by
  intro m hm
  rw [w454857, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem w035239 {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (w439130.v447140.wt a b) Ψ δ) :
    (a : w669257 p) * X 0 ^ p * pderiv 0 (w454857 p Ψ) ^ p + (b : w669257 p) * X 1 ^ p * pderiv 1 (w454857 p Ψ) ^ p =
      (δ : w669257 p) * w454857 p Ψ ^ p := by
  have h := (w690772 (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w439130.v447140.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, w419542] at h2
  linear_combination h2

theorem w632209 : w618295 := by
  intro p _ a b δ Ψ
  have hc := w057602 (p := p) Ψ
  have w462571 : w454857 p Ψ ^ p = w454857 p Ψ ^ (p - 1) * w454857 p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : w669257 p, pderiv 0 (C (b : w646443 p) * X 1 ^ p * f) = C (b : w646443 p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, w200732, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : w669257 p, pderiv 0 (C (a : w646443 p) * X 0 ^ p * f) = C (a : w646443 p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, w200732, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [w603970, w938715, w200732, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : w669257 p := C (algebraMap (ZMod p) (w646443 p) l) with hl
    set m' : w669257 p := C (algebraMap (ZMod p) (w646443 p) m) with hm
    have hD : w988498 p a b l m Ψ = Polynomial.C (l' * pderiv 0 (w454857 p Ψ) ^ p + m' * pderiv 1 (w454857 p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : w646443 p) * X 1 ^ p * w116538 p Ψ) -
          m' * (C (a : w646443 p) * X 0 ^ p * w116538 p Ψ)) := by
      simp only [w988498, w603970, w989800, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (w454857 p Ψ) ^ p + m' * pderiv 1 (w454857 p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, w200732, hl, hm, pderiv_C, smul_zero, add_zero]
    have w573381 : pderiv 0 (l' * (C (b : w646443 p) * X 1 ^ p * w116538 p Ψ) - m' * (C (a : w646443 p) * X 0 ^ p * w116538 p Ψ)) =
        l' * (C (b : w646443 p) * X 1 ^ p * pderiv 0 (w116538 p Ψ)) - m' * (C (a : w646443 p) * X 0 ^ p * pderiv 0 (w116538 p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, w200732, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : w646443 p) * X 0 ^ p * pderiv 0 (w454857 p Ψ) ^ p + C (b : w646443 p) * X 1 ^ p * pderiv 1 (w454857 p Ψ) ^ p =
        C (δ : w646443 p) * w454857 p Ψ ^ p := by
      simpa only [map_natCast] using w035239 (p := p) hΨ
    refine ⟨-(l' * (C (b : w646443 p) * X 1 ^ p) * pderiv 0 (w454857 p Ψ)) +
      m' * (C (a : w646443 p) * X 0 ^ p) * pderiv 0 (w454857 p Ψ) - m' * X 0 ^ (p - 1) * C (δ : w646443 p) * w454857 p Ψ, ?_⟩
    rw [hD, w938715, hu, w573381, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : w646443 p) * w462571

end

end w439130.v447140.w851393
