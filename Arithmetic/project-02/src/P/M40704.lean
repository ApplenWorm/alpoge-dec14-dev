module

public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w473662

variable (p : ℕ) [Fact p.Prime]

theorem w003515 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have w660186 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' w660186]
  ring

theorem w335555 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ, WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i => MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using w003515 p

theorem w629162 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (w335555 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem w533175 {σ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K} (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end w473662

open w473662 in
theorem w039448 : w473662 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := w533175 (w724118 p dep) (fun v : v973332 dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, w724118] at h ⊢
  have hf : (fun v : v973332 dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => w629162 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end w439130.w000119.w851393
