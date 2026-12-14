import Mathlib

set_option autoImplicit false
noncomputable section
namespace w341306.w438664
open MvPolynomial
variable {k E σ : Type} [Field k] [Field E] [Algebra k E]

theorem v105279 (A : Subalgebra k E) (P : MvPolynomial σ E) (h : ∀ α, P.coeff α ∈ A) :
    ∃ G : MvPolynomial σ A, map (A.val : A →+* E) G = P := by
  refine ⟨∑ α ∈ P.support, monomial α ⟨P.coeff α, h α⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun α _ => map_monomial _ _ _

def v163401 (A : Subalgebra k E) (D : Derivation k E E) (h : ∀ a ∈ A, D a ∈ A) : Derivation k A A where
  toFun a := ⟨D a, h a a.2⟩
  map_add' a b := Subtype.ext (map_add D (a : E) b)
  map_smul' c a := Subtype.ext (D.map_smul c (a : E))
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz (a : E) b)

theorem w053094 (A : Subalgebra k E) (D : Derivation k E E) (h : ∀ a ∈ A, D a ∈ A) (a : A) :
    (v163401 A D h a : E) = D a := rfl

theorem w052614 (P : MvPolynomial σ E) : (Set.range fun α => P.coeff α).Finite := by
  refine ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset ?_
  rintro _ ⟨α, rfl⟩
  by_cases h : P.coeff α = 0
  · exact Or.inl h
  · exact Or.inr ⟨α, mem_support_iff.2 h, rfl⟩

theorem v164489 [Fintype σ] {A L K : Type} [CommRing A] [Field L] [Field K] (φ : A →+* L) (ψ : L →+* K) (e : A) (N : ℕ)
    (G : MvPolynomial σ A) (H : σ → σ → MvPolynomial σ A) (he : φ e ≠ 0)
    (h : ∀ i, C (e * e) * X i ^ N = ∑ j, H i j * pderiv j G) (x : σ → K)
    (hx : ∀ j, eval₂ ψ x (pderiv j (C (φ e)⁻¹ * map φ G)) = 0) : x = 0 := by
  funext i
  have h0 : ψ (φ e) ≠ 0 := (map_ne_zero ψ).2 he
  have h1 : ∀ j, eval₂Hom (ψ.comp φ) x (pderiv j G) = 0 := fun j => by
    have := hx j
    rw [pderiv_C_mul, eval₂_mul, eval₂_C, pderiv_map, eval₂_map, map_inv₀] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero h0)
  have h2 := congrArg (eval₂Hom (ψ.comp φ) x) (h i)
  simp only [map_sum, map_mul, map_pow, h1, mul_zero, Finset.sum_const_zero, eval₂Hom_C, eval₂Hom_X',
    RingHom.comp_apply] at h2
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero h0 h0))

theorem w667821 [Fintype σ] (A : Subalgebra k E) (e : A) (w : E) (N d : ℕ) (F : MvPolynomial σ E)
    (H : σ → σ → MvPolynomial σ E) (hw : w ≠ 0) (hd : F.IsHomogeneous d)
    (h : ∀ i, C w * X i ^ N = ∑ j, H i j * pderiv j F) (hF : ∀ α, (e : E) * F.coeff α ∈ A)
    (hH : ∀ i j α, (e : E) * (C w⁻¹ * H i j).coeff α ∈ A) :
    ∃ (G : MvPolynomial σ A) (H' : σ → σ → MvPolynomial σ A), G.IsHomogeneous d ∧
      (∀ α, ((G.coeff α : A) : E) = e * F.coeff α) ∧ ∀ i, C (e * e) * X i ^ N = ∑ j, H' i j * pderiv j G := by
  obtain ⟨G, hG⟩ := v105279 A (C (e : E) * F) fun α => by rw [coeff_C_mul]; exact hF α
  choose H' w837062 using fun i j => v105279 A (C (e : E) * (C w⁻¹ * H i j)) fun α => by rw [coeff_C_mul]; exact hH i j α
  have c : ∀ α, ((G.coeff α : A) : E) = e * F.coeff α := fun α => by
    rw [← coeff_C_mul, ← hG, coeff_map]; rfl
  refine ⟨G, H', fun α hα => hd fun h0 => hα (Subtype.ext ?_), c, fun i => ?_⟩
  · rw [c, h0, mul_zero]; rfl
  · apply map_injective (A.val : A →+* E) Subtype.val_injective
    have w247127 : (C w⁻¹ * C w : MvPolynomial σ E) = 1 := by rw [← C_mul, inv_mul_cancel₀ hw, C_1]
    have e1 : (A.val : A →+* E) e = (e : E) := rfl
    simp only [map_sum, map_mul, map_pow, map_C, map_X, ← pderiv_map, hG, w837062, pderiv_C_mul, e1]
    calc C (e : E) * C (e : E) * X i ^ N = C (e : E) * C (e : E) * C w⁻¹ * (C w * X i ^ N) := by
          linear_combination (-(C (e : E) * C (e : E) * X i ^ N)) * w247127
      _ = _ := by
          rw [h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

theorem w083519 (A : Subalgebra k E) (h : A.FG) : ∃ (q : ℕ) (y : Fin (q + 1) → A), y 0 = 1 ∧
    Algebra.adjoin k (Set.range y) = ⊤ := by
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 h
  refine ⟨s.card, Fin.cons 1 fun i => (s.equivFin.symm i : A), rfl, top_unique (hs.ge.trans (Algebra.adjoin_mono ?_))⟩
  intro a ha
  exact ⟨(s.equivFin ⟨a, ha⟩).succ, by simp⟩

theorem bound {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (w253539 : y 0 = 1) (v : Fin p → ℝ) (g : ℝ)
    (w573381 : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → ∀ b, v b ≤ B b * R ^ a b)
    (hg : ∀ S : ℝ, (∀ b, v b ≤ S) → g ≤ p.factorial * S ^ (2 * p)) :
    g ≤ (p.factorial * (∑ b, |B b|) ^ (2 * p)) * ∑ i, ‖y i ^ ((∑ b, a b) * p)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have w588463 : 1 ≤ ‖y i‖ := by simpa [w253539] using hi 0
  have w858269 : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (hg ((∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b) fun b => (w573381 _ w588463 hi b).trans ?_).trans ?_
  · refine mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ w588463 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) w858269
  · rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i => ‖y i ^ ((∑ b, a b) * p)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))) (by positivity)
    rw [norm_pow, ← pow_mul, ← pow_mul]
    congr 1
    ring

theorem v080867 (A' A : Subalgebra k E) (le : A' ≤ A) {L : Type} [Field L] [Algebra k L] (φ : A →ₐ[k] L) (e x : A') (z : A)
    (he : φ.comp (Subalgebra.inclusion le) e ≠ 0) (h : (x : E) = e * z) :
    φ z = (φ.comp (Subalgebra.inclusion le) e)⁻¹ * φ.comp (Subalgebra.inclusion le) x := by
  have : Subalgebra.inclusion le x = Subalgebra.inclusion le e * z := Subtype.ext h
  rw [eq_inv_mul_iff_mul_eq₀ he, AlgHom.comp_apply, AlgHom.comp_apply, this, map_mul]

theorem v791575 (A' A : Subalgebra k E) (le : A' ≤ A) {L : Type} [Field L] [Algebra k L] (φ : A →ₐ[k] L) (e : A')
    (e0 : (e : E) ≠ 0) (hi : (e : E)⁻¹ ∈ A) : φ.comp (Subalgebra.inclusion le) e ≠ 0 := by
  have : Subalgebra.inclusion le e * ⟨_, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ e0)
  exact left_ne_zero_of_mul_eq_one (((map_mul φ _ _).symm.trans (congrArg φ this)).trans (map_one φ))

theorem v915263 [Algebra k ℂ] {d : ℕ} (hd : 0 < d) : (d : E) ≠ 0 := by
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact Nat.cast_ne_zero.2 hd.ne'

theorem field (D : Derivation k E E) (e f : E) (e0 : e ≠ 0) : D (e * f) - D e / e * (e * f) = e * D f := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end w341306.w438664
