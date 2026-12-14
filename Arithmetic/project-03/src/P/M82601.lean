module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

local instance (priority := 2000) w281766 (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem w306758 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem w740995 {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem w816202 {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem w816442 {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem w639331 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem w624285 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * w861641 p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [w861641, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (w639331 p Φ m)]

theorem w505240 (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (w646443 p)) g) = aeval (fun i => (X (w321856 i 0) : v129527 (w646443 p) w184290)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem w773473 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem w099239 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem w203582 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (w317477 p w184290 K i).coeff 0 = X (w321856 i 0) ∧ (w317477 p w184290 K i).coeff 1 = X (w321856 i 1) := by
  constructor <;> simp [w317477, w321856, w184290]

theorem w732962 (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : v129527 K w184290 →+* v129527 L w184290) (w317477 p w184290 K i) = w317477 p w184290 L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem w230889 (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (w582686 p Φ).coeff 1 = lo p (pderiv 0 (w454857 p Φ)) ^ p * X (w321856 0 1) +
      lo p (pderiv 1 (w454857 p Φ)) ^ p * X (w321856 1 1) + lo p (w116538 p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (w646443 p)) : v129527 ℤ w184290 →+* v129527 (w646443 p) w184290)
      (w317477 p w184290 ℤ i)) = w317477 p w184290 (w646443 p) := by
    funext i
    exact w732962 p _ i
  rw [show w582686 p Φ = aeval (w317477 p w184290 (w646443 p)) Φ from rfl, ← huni, ← w306758 (WittVector.map (map (Int.castRingHom (w646443 p)) : v129527 ℤ w184290 →+* v129527 (w646443 p) w184290))
    (w317477 p w184290 ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (w317477 p w184290 ℤ) Φ).coeff 0 = aeval (fun i => (X (w321856 i 0) : v129527 ℤ w184290)) Φ := by
    rw [← w773473 p, w306758]
    simp only [w773473, (w203582 p _).1]
  have hg1 : (aeval (w317477 p w184290 ℤ) Φ).coeff 0 ^ p + (p : v129527 ℤ w184290) * (aeval (w317477 p w184290 ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (w321856 i 0) : v129527 ℤ w184290) ^ p) + (p : v129527 ℤ w184290) • fun i => X (w321856 i 1)) Φ := by
    rw [← w099239 p, w306758]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [w099239, (w203582 p _).1, (w203582 p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := w740995 (fun i => (X (w321856 i 0) : v129527 ℤ w184290) ^ p) (fun i => X (w321856 i 1))
    (p : v129527 ℤ w184290) Φ
  have w354342 := w816202 p (fun i => (X (w321856 i 0) : v129527 ℤ w184290)) Φ
  have hc := congrArg (aeval (fun i => (X (w321856 i 0) : v129527 ℤ w184290))) (w624285 p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : v129527 ℤ w184290) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (w317477 p w184290 ℤ) Φ).coeff 1 = aeval (fun i => (X (w321856 i 0) : v129527 ℤ w184290)) (w861641 p Φ) +
      (X (w321856 0 1) * aeval (fun i => (X (w321856 i 0) : v129527 ℤ w184290) ^ p) (pderiv 0 Φ) +
        X (w321856 1 1) * aeval (fun i => (X (w321856 i 0) : v129527 ℤ w184290) ^ p) (pderiv 1 Φ)) + (p : v129527 ℤ w184290) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - w354342 - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, w306758,
    map_X, map_pow]
  rw [w116538, w505240, w454857, pderiv_map, pderiv_map, w505240, w505240, w816442 p,
    w816442 p]
  ring

theorem w179235 (w675157 : w474073) : w138148 := by
  intro p _ Φ
  exact w230889 p Φ

end w439130.v447140.w851393
