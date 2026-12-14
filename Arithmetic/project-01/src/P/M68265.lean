module
public import P.M64792

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w824930

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def w059383 (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem w015074 (p r : MvPolynomial κ ℚ) :
    w059383 φ v (p + r) = w059383 φ v p + w059383 φ v r := by
  simp only [w059383, map_add, add_mul, Finset.sum_add_distrib]

theorem w403396 (p r : MvPolynomial κ ℚ) :
    w059383 φ v (p - r) = w059383 φ v p - w059383 φ v r := by
  simp only [w059383, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem w345168 (p r : MvPolynomial κ ℚ) :
    w059383 φ v (p * r) = φ p * w059383 φ v r + φ r * w059383 φ v p := by
  simp only [w059383, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w176453 (c : ℚ) : w059383 φ v (C c) = 0 := by
  simp [w059383]

theorem w889541 : w059383 φ v 1 = 0 := by
  simp [w059383]

theorem w098978 [DecidableEq κ] (k : κ) : w059383 φ v (X k) = v k := by
  rw [w059383, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem w743352 (p : MvPolynomial κ ℚ) (n : ℕ) :
    w059383 φ v (p ^ n) = n * φ p ^ (n - 1) * w059383 φ v p := by
  induction n with
  | zero => simp [w889541]
  | succ n ih =>
    rw [pow_succ, w345168, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem w056372 {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, w059383 φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : w059383 φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [w059383]
  | add x y _ _ hx hy => rw [w015074, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, w345168, hx, (hφ x).2 (hsq hxm)]
    ring

theorem w460086 [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    w059383 φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [w176453]
  | add p r hp hr =>
    simp only [map_add, w015074, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, w345168, w098978, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem w881120 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem w013582 (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, w059383 φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    w059383 φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * w059383 φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, w015074, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      w345168, w743352, hρ, map_mul, map_pow, map_natCast]
    ring

theorem w409677 {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have w795580 : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have w713276 : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => w795580 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt w795580
      exact ih _ hlt G.derivative w713276 h0 rfl
    · exact ⟨G, hx, h0⟩

end w439130.w611278.w960669.w824930
