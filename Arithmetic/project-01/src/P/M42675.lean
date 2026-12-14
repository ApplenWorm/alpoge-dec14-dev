import P.M78943
set_option autoImplicit false

noncomputable section
namespace w341306.v011509
open MvPolynomial
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A)
theorem v122109 : subst 1 F = F := by
  have : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) A) i j) * X j : Fin n → MvPolynomial (Fin n) A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [subst, this, aeval_X_left_apply]
theorem mul : subst h (subst g F) = subst (g * h) F := by
  rw [subst, subst, subst, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem hom {d : ℕ} (H : F.IsHomogeneous d) : (subst g F).IsHomogeneous d := by
  have := H.aeval (fun i => ∑ j, C (g i j) * X j) fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rwa [one_mul] at this
theorem w479638 (a : A) {d : ℕ} (H : F.IsHomogeneous d) : subst (a • g) F = C (a ^ d) * subst g F := by
  have e : ∀ i, ∑ j, C ((a • g) i j) * X j = C a * ∑ j, C (g i j) * (X j : MvPolynomial (Fin n) A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [subst, subst, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem v113546 {δ δ₀ : MvPolynomial (Fin n) A → MvPolynomial (Fin n) A} (y : Fin n → MvPolynomial (Fin n) A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have s : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : MvPolynomial (Fin n) A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, s, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem w466165 (j : Fin n) : pderiv j (subst g F) = ∑ i, C (g i j) * subst g (pderiv i F) := by
  refine (v113546 F (δ := pderiv j) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne o, mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
theorem ev (φ : A →+* B) (x : Fin n → B) : eval₂ φ x (subst g F) = eval₂ φ ((g.map φ).mulVec x) F := by
  rw [subst, ← coe_eval₂Hom, ← coe_eval₂Hom, aeval_eq_bind₁, eval₂Hom_bind₁]
  exact congrArg (eval₂Hom φ · F) (funext fun i => by simp [Matrix.mulVec, dotProduct])
theorem w827766 (φ : A →+* B) (x : Fin n → B) (j : Fin n) : eval₂ φ x (pderiv j (subst g F)) = ∑ i, φ (g i j) * eval₂ φ ((g.map φ).mulVec x) (pderiv i F) := by
  rw [w466165, eval₂_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, ev]
theorem w347583 (g : GL (Fin n) A) (H : w209013 F) : w209013 (subst g.val F) := fun k _ φ x a b => by
  have e1 : g.val.map φ * (g⁻¹).val.map φ = 1 := by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have e2 : (g⁻¹).val.map φ * g.val.map φ = 1 := by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one]
  have v : Matrix.vecMul (fun i => eval₂ φ ((g.val.map φ).mulVec x) (pderiv i F)) (g.val.map φ) = 0 := funext fun j => by
    have := b j
    rw [w827766] at this
    simpa only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, mul_comm] using this
  have w := congrArg (Matrix.vecMul · ((g⁻¹).val.map φ)) v
  simp only [Matrix.vecMul_vecMul, e1, Matrix.vecMul_one, Matrix.zero_vecMul] at w
  have y : (g.val.map φ).mulVec x = 0 := H k φ _ ((ev g.val F φ x).symm.trans a) fun i => congrFun w i
  have z := congrArg ((g⁻¹).val.map φ).mulVec y
  rwa [Matrix.mulVec_mulVec, e2, Matrix.one_mulVec, Matrix.mulVec_zero] at z
theorem v182749 (f : A →+* B) : map f (subst g F) = subst (g.map f) (map f F) := by
  rw [subst, subst, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem w741975 (f : A →+* B) : map f (∑ i, ∑ j, C (Y i j) * (X j * pderiv i F)) = ∑ i, ∑ j, C (Y.map f i j) * (X j * pderiv i (map f F)) := by
  simp only [map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem w713064 (f : A →+* B) (i j : Fin n) (α : Fin n →₀ ℕ) : (X j * pderiv i (map f F)).coeff α = f ((X j * pderiv i F).coeff α) := by
  rw [← coeff_map, map_mul, map_X, pderiv_map]
theorem w878027 (f : A →+* B) (φ : MvPolynomial (Fin n →₀ ℕ) ℤ) :
    eval₂Hom (Int.castRingHom B) (fun α => (map f F).coeff α) φ = f (eval₂Hom (Int.castRingHom A) (fun α => F.coeff α) φ) := by
  rw [map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem w961677 (f : A →+* B) (H : w209013 F) : w209013 (map f F) := fun k _ φ x a b =>
  H k (φ.comp f) x ((eval₂_map _ _ _ _).symm.trans a) fun i => (eval₂_map _ _ _ _).symm.trans (pderiv_map (φ := f) (f := F) (i := i) ▸ b i)
theorem co (α : Fin n →₀ ℕ) : (∑ i, ∑ j, C (Y i j) * (X j * pderiv i F)).coeff α = ∑ r : Fin n × Fin n, (X r.2 * pderiv r.1 F).coeff α * Y r.1 r.2 := by
  simp only [Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _)]
theorem v121055 (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : Fin n →₀ ℕ) : (subst g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := v182749 (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show subst g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : ∑ a, ∑ b, C (Y a b) * (X b * pderiv a (subst g F)) = ∑ i, ∑ b, C ((g * Y) i b) * (X b * subst g (pderiv i F)) := by
  simp only [w466165, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X b * subst g (pderiv i F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem w685942 (α : Fin n →₀ ℕ) : (∑ β ∈ F.support, monomial β (D (F.coeff β))).coeff α = D (F.coeff α) := by
  rw [coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, if_neg o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, if_pos rfl]
theorem v869893 (p q : MvPolynomial (Fin n) A) (α : Fin n →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem w107538 {Δ : MvPolynomial (Fin n) A → MvPolynomial (Fin n) A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (subst g F) = subst g (Δ F) + ∑ i, ∑ j, C (D (g i j)) * (X j * subst g (pderiv i F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [v869893, H, H, H, v869893, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [v869893, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have w097175 : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (w097175 _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := w097175 0
  refine (v113546 F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  rw [show Δ (∑ j, C (g i j) * X j) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
end w341306.v011509
