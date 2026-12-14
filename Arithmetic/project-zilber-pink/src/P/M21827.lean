module
public import Mathlib

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w846084
open MvPolynomial

variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}

variable (f e) in
def up : (σ →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (f v)).comp (AddMonoidHom.mulLeft (e v))

theorem w146618 (v : σ) (k : ℕ) :
    up f e (Finsupp.single v k) = Finsupp.single (f v) (e v * k) := by
  rw [up, Finsupp.liftAddHom_apply_single]
  rfl

theorem w299049 (hf : Function.Injective f) (a : σ →₀ ℕ) (v : σ) : up f e a (f v) = e v * a v := by
  classical
  have key : (Finsupp.applyAddHom (f v)).comp (up f e) =
      (AddMonoidHom.mulLeft (e v)).comp (Finsupp.applyAddHom v) :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      by_cases h : u = v
      · subst h
        simp [w146618]
      · simp [w146618, Finsupp.single_apply, h, hf.ne h]
  exact DFunLike.congr_fun key a

theorem w058870 (a : σ →₀ ℕ) {w : τ} (hw : w ∉ Set.range f) : up f e a w = 0 := by
  classical
  have key : (Finsupp.applyAddHom w).comp (up f e) = 0 :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      simp [w146618, Finsupp.single_apply]
      exact fun h => (hw ⟨u, h⟩).elim
  exact DFunLike.congr_fun key a

theorem w581928 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) :
    Function.Injective (up f e) := by
  intro a b h
  ext v
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v))
  rw [← w299049 hf, ← w299049 hf, h]

theorem w538312 [Finite σ] (hf : Function.Injective f) {b : τ →₀ ℕ}
    (h0 : ∀ w ∉ Set.range f, b w = 0) (hd : ∀ v, e v ∣ b (f v)) : ∃ a, up f e a = b := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun v => b (f v) / e v, Finsupp.ext fun w => ?_⟩
  by_cases hw : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hw
    rw [w299049 hf, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.mul_div_cancel' (hd v)
  · rw [w058870 _ hw, h0 w hw]

theorem w720822 {w : σ → ℝ} {w' : τ → ℝ} (h : ∀ v, e v * w' (f v) = w v) (a : σ →₀ ℕ) :
    Finsupp.weight w' (up f e a) = Finsupp.weight w a := by
  have key : (Finsupp.weight w').comp (up f e) = Finsupp.weight w :=
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_nat <| by
      simpa [w146618, Finsupp.weight_single, nsmul_eq_mul] using h u
  exact DFunLike.congr_fun key a

variable {K : Type} [CommRing K]

theorem w821100 {A : Type} [CommRing A] [Algebra K A]
    {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ A} (hφ : ∀ v, φ (X v) = X (f v) ^ e v)
    (a : σ →₀ ℕ) : φ (monomial a 1) = monomial (up f e a) 1 := by
  refine a.induction (by simp) fun u k a _ _ ih => ?_
  rw [monomial_single_add, map_mul, map_pow, hφ, ih, map_add, w146618, monomial_single_add,
    pow_mul]

theorem w120083 {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) (a : σ →₀ ℕ) (c : K) :
    φ (monomial a c) = monomial (up f e a) c := by
  rw [← mul_one c, ← C_mul_monomial, map_mul, algHom_C, algebraMap_eq, w821100 hφ,
    C_mul_monomial]

theorem w182281 {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {Q : MvPolynomial σ K} {b : τ →₀ ℕ}
    (hb : b ∈ (φ Q).support) : ∃ a ∈ Q.support, up f e a = b := by
  classical
  by_contra! w713276
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  refine hb (Finset.sum_eq_zero fun a ha => ?_)
  rw [w120083 hφ, coeff_monomial, if_neg (w713276 a ha)]

theorem w767608 {φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ : ∀ v, φ (X v) = X (f v) ^ e v) {R : MvPolynomial τ K}
    (hR : ∀ b ∈ R.support, ∃ a, up f e a = b) :
    ∃ Q, φ Q = R ∧ ∀ a ∈ Q.support, up f e a ∈ R.support := by
  classical
  choose! g hg using hR
  refine ⟨∑ b ∈ R.support, monomial (g b) (R.coeff b), ?_, fun a ha => ?_⟩
  · refine (map_sum φ _ _).trans ((Finset.sum_congr rfl fun b hb => ?_).trans R.as_sum.symm)
    rw [w120083 hφ, hg b hb]
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hab)
    rwa [hg b hb]

end w357961.w560388.w846893.w846084
