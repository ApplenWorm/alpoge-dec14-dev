module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem w839749 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem w419542 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := w839749 (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem w324784 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (w454857 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [w454857, coeff_map, h0]

private theorem w460279 {w : Fin 2 → ℕ} {φ : w669257 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem w877764 {w : Fin 2 → ℕ} {φ : w669257 p} {δ : ℕ} (c : w646443 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem w224781 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (w697402 p l m Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) w := by
  have h0 := w460279 (w324784 (p := p) hΦ) 0
  have h1 := w460279 (w324784 (p := p) hΦ) 1
  have e0 : w439130.v447140.wt a b 0 = a := rfl
  have e1 : w439130.v447140.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (w877764 _ h0).add (w877764 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : w697402 p 0 m Φ = C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Φ) := by simp [w697402]
      rw [this]
      exact w877764 _ h1
    · refine ⟨δ - a, ?_⟩
      have : w697402 p l 0 Φ = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Φ) := by simp [w697402]
      rw [this]
      exact w877764 _ h0

private theorem w995517 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    w697402 p l m Φ ^ p = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Φ) ^ p +
      C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Φ) ^ p := by
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (algebraMap (w646443 p) (w669257 p)).injective p
  rw [w697402, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (w646443 p)),
    ← map_pow (algebraMap (ZMod p) (w646443 p)), ZMod.pow_card, ZMod.pow_card]

private theorem w403090 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) :
    (a : w669257 p) * X 0 ^ p * pderiv 0 (w454857 p Φ) ^ p + (b : w669257 p) * X 1 ^ p * pderiv 1 (w454857 p Φ) ^ p =
      (δ : w669257 p) * w454857 p Φ ^ p := by
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (algebraMap (w646443 p) (w669257 p)).injective p
  have h := (w324784 (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w439130.v447140.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, w419542] at h2
  linear_combination h2

private theorem w230363 (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    w988498 p a b l m Φ = Polynomial.C (w697402 p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
        C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ)) := by
  rw [w995517, w988498, w603970, w989800]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem w526183 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (w697402 p l m Φ ^ p) * w988498 p a b l' m' Φ = Polynomial.C (w697402 p l' m' Φ ^ p) * w988498 p a b l m Φ +
      Polynomial.C (w454857 p Φ ^ p * (w116538 p Φ * (C (algebraMap (ZMod p) (w646443 p) l') * C (algebraMap (ZMod p) (w646443 p) m) -
        C (algebraMap (ZMod p) (w646443 p) l) * C (algebraMap (ZMod p) (w646443 p) m')) * (δ : w669257 p))) := by
  have E := w403090 (p := p) hΦ
  have hR : w697402 p l m Φ ^ p * (C (algebraMap (ZMod p) (w646443 p) l') * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
        C (algebraMap (ZMod p) (w646443 p) m') * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ)) =
      w697402 p l' m' Φ ^ p * (C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
        C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ)) +
      w454857 p Φ ^ p * (w116538 p Φ * (C (algebraMap (ZMod p) (w646443 p) l') * C (algebraMap (ZMod p) (w646443 p) m) -
        C (algebraMap (ZMod p) (w646443 p) l) * C (algebraMap (ZMod p) (w646443 p) m')) * (δ : w669257 p)) := by
    rw [w995517, w995517]
    simp only [map_natCast]
    linear_combination (w116538 p Φ * (C (algebraMap (ZMod p) (w646443 p) l') * C (algebraMap (ZMod p) (w646443 p) m) -
        C (algebraMap (ZMod p) (w646443 p) l) * C (algebraMap (ZMod p) (w646443 p) m'))) * E
  rw [w230363 a b l m, w230363 a b l' m']
  have hC := congrArg (Polynomial.C : w669257 p → w101355 p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem w225681 {a b r w' : ℕ} {h u u' t : w669257 p} {om w506945 Q : w101355 p}
    (hu' : u'.IsWeightedHomogeneous (w439130.v447140.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * w506945 = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : w166059 p a b h om r Q) : w166059 p a b h w506945 r Q := by
  haveI : DecompositionMonoid (w669257 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (w669257 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (w669257 p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, w800729, hdvd, w034466⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : w669257 p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → w669257 p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : w669257 p) :=
    ⟨_, fun _ _ => rfl⟩
  have w354342 : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * w506945 ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * w506945 + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * w506945 + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * w506945) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : w101355 p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * w506945) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : w101355 p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * w506945 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left w800729, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : w669257 p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have w694113 : (j.choose i : w669257 p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, w694113, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [w034466, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have w033666 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [w033666]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * w506945 ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [w354342 j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * w506945 ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem w047187 : w716917 := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ w881007 hab' hQ
  obtain ⟨w', hw'⟩ := w224781 (p := p) hD.iso hab'
  exact w225681 (hw'.pow p) w881007.pow_left (w526183 hD.iso l m l' m') hQ

end w439130.v447140.w851393
