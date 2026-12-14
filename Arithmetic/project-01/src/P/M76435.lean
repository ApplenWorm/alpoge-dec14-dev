import P.M45963
import P.M35060
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace w901613.w885523
open MvPolynomial hiding funext
open IntermediateField Matrix w955610
noncomputable section

section
variable {k S S' ι : Type} [Field k] [CommRing S] [CommRing S'] [Fintype ι]
def w814908 (y u : ι → S) : Matrix ι ι S := vecMulVec y u - vecMulVec u y
omit [Fintype ι] in
theorem w042358 (y u : ι → S) (i j) : w814908 y u i j = y i * u j - u i * y j := rfl
theorem w645443 [CharZero k] [Algebra k S] {d : ℕ} (hd : d ≠ 0) {J : Matrix ι ι S} {y f : ι → S} (h : J *ᵥ y = (d : k) • f)
    (g u : ι → S) : w814908 f g + (d : k)⁻¹ • (J * w814908 y u * Jᵀ) = w814908 f (g + J *ᵥ u) := by
  rw [w814908, w814908, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul, vecMul_transpose,
    vecMul_transpose, h, smul_vecMulVec, vecMulVec_smul, ← smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd), w814908,
    vecMulVec_add, add_vecMulVec]
  abel
def w142759 (y : ι → S) : Submodule S (Matrix ι ι S) where
  carrier := {w | (∀ i j, w j i = -w i j) ∧ ∀ i j l, y i * w j l + y l * w i j = y j * w i l}
  add_mem' a b := ⟨fun i j => by rw [Matrix.add_apply, Matrix.add_apply, a.1, b.1, neg_add],
    fun i j l => by simp only [Matrix.add_apply]; linear_combination a.2 i j l + b.2 i j l⟩
  zero_mem' := ⟨fun _ _ => neg_zero.symm, fun _ _ _ => by simp⟩
  smul_mem' c w a := ⟨fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, a.1, smul_neg],
    fun i j l => by simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * a.2 i j l⟩
def w874362 (F : ι → MvPolynomial ι k) : Matrix ι ι (MvPolynomial ι k) := of fun i j => pderiv j (F i)
theorem w032105 {d : ℕ} {F : ι → MvPolynomial ι k} (h : ∀ i, (F i).IsHomogeneous d) : w874362 F *ᵥ X = (d : k) • F := funext fun i =>
  (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans ((h i).sum_X_mul_pderiv.trans (Nat.cast_smul_eq_nsmul k d (F i)).symm)
theorem v588094 {Φ Ω : Type} [Field Φ] [Field Ω] [Algebra Φ Ω] [CharZero Φ] [IsAlgClosed Ω] (alg : ∀ a : Ω, IsAlgebraic Φ a)
    (ψ : Ω ≃+* Ω) (hψ : ∀ c, ∃ c', ψ (algebraMap Φ Ω c) = algebraMap Φ Ω c') (b ω : Matrix ι ι Ω)
    (L : Matrix ι ι Ω →ₗ[Ω] Matrix ι ι Ω) (inj : Function.Injective L) (W : Submodule Ω (Matrix ι ι Ω))
    (hτ : ∀ τ : Ω ≃ₐ[Φ] Ω, ω.map τ ∈ W ∧ (b + L ω).map τ = b + L (ω.map τ)) (e : ω.map ψ = b + L ω) :
    ∃ w ∈ W, (∀ i j, w i j ∈ Set.range (algebraMap Φ Ω)) ∧ w.map ψ = b + L w := by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap Φ Ω).injective
  obtain ⟨s, hs⟩ := Set.Finite.exists_finset (s := Set.range fun τ : Ω ≃ₐ[Φ] Ω => ω.map τ)
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => (minpoly Φ (ω i j)).rootSet_finite Ω).subset (by
      rintro _ ⟨τ, rfl⟩ i j
      exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (alg _).isIntegral, minpoly.aeval_algHom _ τ.toAlgHom _⟩))
  have perm : ∀ Θ : Matrix ι ι Ω → Matrix ι ι Ω, Function.Injective Θ → (∀ τ : Ω ≃ₐ[Φ] Ω, ∃ τ' : Ω ≃ₐ[Φ] Ω,
      ω.map τ' = Θ (ω.map τ)) → ∑ c ∈ s, Θ c = ∑ c ∈ s, c := fun Θ h1 h2 => by
    rw [← Finset.sum_image (f := fun c => c) h1.injOn, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun c hc => by
      obtain ⟨τ, rfl⟩ := (hs c).1 hc
      exact (hs _).2 (h2 τ)) (Finset.card_image_of_injective s h1).ge]
  have n0 : (s.card : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((hs _).2 ⟨1, rfl⟩))
  have mp : ∀ (χ : Ω ≃+* Ω) (Θ : Matrix ι ι Ω → Matrix ι ι Ω), ((s.card : Ω)⁻¹ • ∑ c ∈ s, Θ c).map χ =
      (s.card : Ω)⁻¹ • ∑ c ∈ s, (Θ c).map χ := fun χ Θ => by
    ext i j
    simp [Matrix.sum_apply]
  refine ⟨(s.card : Ω)⁻¹ • ∑ c ∈ s, c, W.smul_mem _ (W.sum_mem fun c hc => ?_), fun i j => C.v062926 _ (alg _) fun σ => congrFun₂
    ((mp σ.toRingEquiv fun c => c).trans (congrArg _ (perm _ (Matrix.map_injective σ.injective) fun τ => ⟨τ.trans σ, rfl⟩))) i j, ?_⟩
  · obtain ⟨τ, rfl⟩ := (hs c).1 hc
    exact (hτ τ).1
  · conv_lhs => rw [← perm (fun c => (b + L c).map ψ.symm)
      ((Matrix.map_injective ψ.symm.injective).comp ((add_right_injective b).comp inj)) fun τ =>
        ⟨AlgEquiv.ofRingEquiv (f := (ψ.trans τ.toRingEquiv).trans ψ.symm) fun c => (hψ c).elim fun c' hc =>
          ψ.symm_apply_eq.2 (((congrArg τ hc).trans (τ.commutes c')).trans hc.symm), by rw [← (hτ τ).2, ← e]; rfl⟩, mp]
    simp only [show ∀ A : Matrix ι ι Ω, (A.map ψ.symm).map ψ = A from fun A => Matrix.ext fun i j => ψ.apply_symm_apply _]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← map_sum, smul_add, map_smul, ← Nat.cast_smul_eq_nsmul Ω, inv_smul_smul₀ n0]
theorem w536605 [Algebra k S] (c : k) (J w B : Matrix ι ι S) (i j : ι) :
    (B + c • (J * w * Jᵀ)) i j = B i j + c • ∑ b, ∑ a, (J i a * J j b) * w a b := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
end

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
def v930451 (F : ι → MvPolynomial ι k) (p : ι → k) : Prop := ∃ a b, b < a ∧ (v644959 F)^[a] p = (v644959 F)^[b] p

variable [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [IsAlgClosed Ω] in
theorem Lift.ev (l : Lift F x φ) (P : MvPolynomial ι k) : φ (aeval x P) = aeval x (bind₁ F P) := by
  rw [aeval_bind₁, ← funext l.app, comp_aeval_apply]
omit [CharZero k] [DecidableEq ι] in
theorem Lift.v754893 (l : Lift F x φ) (h : v838904 d F) : Function.Bijective φ := by
  have le : adjoin k (Set.range x) ≤ φ.fieldRange := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := h.fin.1 (X i)
    refine w884758 φ.toRingHom ⟨p.map (aeval x).toRingHom, p1.map _, ?_⟩
    rw [Polynomial.eval₂_map, show φ.toRingHom.comp (aeval x).toRingHom = (aeval x).toRingHom.comp (bind₁ F).toRingHom from
      RingHom.ext l.ev, ← aeval_X (R := k) x i]
    exact (Polynomial.hom_eval₂ p _ (aeval x).toRingHom _).symm.trans (by rw [p2, map_zero]))
  refine ⟨φ.injective, fun a => ?_⟩
  obtain ⟨p, p1, p2⟩ := (l.alg a).isIntegral
  exact w884758 φ.toRingHom ⟨p.map ((AlgEquiv.ofInjectiveField φ).symm.toAlgHom.comp (inclusion le)).toRingHom, p1.map _,
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (p.eval₂ · a) (RingHom.ext fun c => congrArg Subtype.val
      ((AlgEquiv.ofInjectiveField φ).apply_symm_apply (inclusion le c)))).trans p2)⟩
omit [IsAlgClosed Ω] in
def w391106 (ψ : Ω ≃+* Ω) (E : w927134 Ω) : w927134 Ω :=
  .mk' (AddMonoidHom.mk' (fun a => ψ.symm (E (ψ a))) fun a b => by simp).toIntLinearMap fun a b => by simp
omit [IsAlgClosed Ω] in
theorem w170962 (ψ : Ω ≃+* Ω) (E : w927134 Ω) (a : Ω) : w391106 ψ E a = ψ.symm (E (ψ a)) := rfl
omit [IsAlgClosed Ω] in
theorem w464336 (ψ : Ω ≃+* Ω) (E : w927134 Ω) (a b : Ω) : (w391106 ψ E - E) a = b ↔ E (ψ a) = ψ (b + E a) := by
  rw [Derivation.sub_apply, sub_eq_iff_eq_add, w170962, RingEquiv.symm_apply_eq]
omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] in
theorem opt {T : Type} {y : T → Ω} (h : AlgebraicIndependent k y) {a : Ω} (ha : ¬ IsAlgebraic (adjoin k (Set.range y)) a) :
    AlgebraicIndependent k fun o : Option T => o.elim a y :=
  AlgebraicIndependent.option_iff.2 ⟨h, IntermediateField.transcendental_adjoin_iff.1 ha⟩

end
end w901613.w885523
