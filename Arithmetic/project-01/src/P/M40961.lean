import Mathlib

set_option autoImplicit false
noncomputable section
namespace w858682.w542701
open MvPolynomial
open Ideal hiding map
variable {K L σ τ : Type} [Field K] [Field L] {m κ : ℕ} {P : MvPolynomial σ K} {χ : MvPolynomial τ K} {a : σ → MvPolynomial τ K}

theorem w890153 {S : Type} [CommRing S] [Algebra K S] (h : P.IsHomogeneous m) (c : S) (x : σ → S) : aeval (fun i => c * x i) P = c ^ m * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  rw [← show ∑ i ∈ d.support, d i = m by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 u)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
variable (χ a) in
def w603763 : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial τ K ⧸ span {χ}) := aeval fun i => .X * .C (Ideal.Quotient.mk _ (a i))
theorem w934825 (P : MvPolynomial σ K) (m : ℕ) : (w603763 χ a P).coeff m = Ideal.Quotient.mk _ (bind₁ a (homogeneousComponent m P)) := by
  induction P using induction_on' with
  | add p q u v => simp only [map_add, Polynomial.coeff_add, u, v]
  | monomial d c =>
    have h := isHomogeneous_monomial c (d := d) rfl
    rw [w603763, w890153 h, homogeneousComponent_of_mem h, show aeval _ _ = .C (Ideal.Quotient.mk _ (bind₁ a (monomial d c))) from
      (comp_aeval_apply a (Polynomial.CAlgHom.comp (Quotient.mkₐ K _)) _).symm, mul_comm, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
theorem v674953 : P ∈ RingHom.ker (w603763 χ a) ↔ ∀ m, χ ∣ bind₁ a (homogeneousComponent m P) := by
  simp only [RingHom.mem_ker, Polynomial.ext_iff, w934825, Polynomial.coeff_zero, Quotient.eq_zero_iff_mem, mem_span_singleton]
theorem w482005 (h : P.IsHomogeneous m) : P ∈ RingHom.ker (w603763 χ a) ↔ χ ∣ bind₁ a P := by
  simp only [v674953, homogeneousComponent_of_mem h]
  exact ⟨fun k => by simpa using k m, fun k n => by split_ifs <;> simp [k]⟩
theorem hom (h : P ∈ RingHom.ker (w603763 χ a)) (m) : homogeneousComponent m P ∈ RingHom.ker (w603763 χ a) :=
  (w482005 (homogeneousComponent_isHomogeneous m P)).2 (v674953.1 h m)
theorem v202846 (p : Prime χ) : IsDomain (MvPolynomial τ K ⧸ span {χ}) := (Quotient.isDomain_iff_prime _).2 ((span_singleton_prime p.ne_zero).2 p)
theorem v113605 (p : Prime χ) : (RingHom.ker (w603763 χ a)).IsPrime := have := v202846 p; RingHom.ker_isPrime _
section
variable [Algebra K L]
def v325187 (σ : Type) (l : L →ₗ[K] K) : MvPolynomial σ L →+ MvPolynomial σ K :=
  ((TensorProduct.lid K _).toLinearMap ∘ₗ l.rTensor _).toAddMonoidHom.comp (algebraTensorAlgEquiv K L).symm.toRingEquiv.toAddMonoidHom
theorem w623698 (l : L →ₗ[K] K) (c : L) (p : MvPolynomial σ K) : v325187 σ l (c • map (algebraMap K L) p) = l c • p := by
  rw [← algebraTensorAlgEquiv_tmul]
  exact congrArg ((TensorProduct.lid K _).toLinearMap ∘ₗ l.rTensor _) ((algebraTensorAlgEquiv K L).symm_apply_apply _)
theorem rep (Q : MvPolynomial σ L) : ∃ (ι : Type) (s : Finset ι) (c : ι → L) (p : ι → MvPolynomial σ K),
    Q = ∑ i ∈ s, c i • map (algebraMap K L) (p i) ∧ ∀ i ∈ s, ∃ l, v325187 σ l Q = p i := by
  classical
  obtain ⟨p, e⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace K L) ((algebraTensorAlgEquiv K L).symm Q)
  have e := ((AlgEquiv.eq_symm_apply _).1 e).symm
  simp only [Finsupp.sum, map_sum, algebraTensorAlgEquiv_tmul] at e
  refine ⟨_, _, _, p, e, fun i u => ⟨(Module.Basis.ofVectorSpace K L).coord i, ?_⟩⟩
  rw [e, map_sum, Finset.sum_eq_single_of_mem i u fun j _ n => by rw [w623698, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne' n, zero_smul], w623698, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
theorem w502421 (l : L →ₗ[K] K) {Q : MvPolynomial τ L} (h : map (algebraMap K L) χ ∣ Q) : χ ∣ v325187 τ l Q := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨_, s, c, p, rfl, -⟩ := rep (K := K) Q
  simp only [Finset.mul_sum, mul_smul_comm, ← map_mul, map_sum, w623698]
  exact Finset.dvd_sum fun i _ => (dvd_mul_right _ _).trans (smul_eq_C_mul (χ * p i) _ ▸ dvd_mul_left _ _)
theorem v456779 {Q : MvPolynomial τ K} : map (algebraMap K L) χ ∣ map (algebraMap K L) Q ↔ χ ∣ Q := ⟨fun h => by
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' L)
  have := w502421 l h
  rwa [← one_smul L (map _ Q), w623698, e, one_smul] at this, map_dvd _⟩
theorem w863021 (p : Irreducible (map (algebraMap K L) χ)) : Prime χ := ⟨fun e => p.ne_zero (by rw [e, map_zero]), fun u => p.not_isUnit (u.map _),
  fun x y h => (p.prime.dvd_or_dvd (map_mul (map (algebraMap K L)) x y ▸ map_dvd _ h)).imp v456779.1 v456779.1⟩
theorem w440814 (P : MvPolynomial σ K) : bind₁ (fun i => map (algebraMap K L) (a i)) (homogeneousComponent m (map (algebraMap K L) P)) =
    map (algebraMap K L) (bind₁ a (homogeneousComponent m P)) := by
  rw [map_bind₁]
  exact congrArg _ (ext _ _ fun d => by simp [coeff_homogeneousComponent, coeff_map, apply_ite (algebraMap K L)])
theorem w355484 : (RingHom.ker (w603763 χ a)).map (map (algebraMap K L)) =
    RingHom.ker (w603763 (map (algebraMap K L) χ) fun i => map (algebraMap K L) (a i)) := by
  refine le_antisymm (map_le_iff_le_comap.2 fun P h => mem_comap.2 (v674953.2 fun m => ?_)) fun Q h => ?_
  · rw [w440814]
    exact map_dvd _ (v674953.1 h m)
  obtain ⟨_, s, c, p, e, k⟩ := rep (K := K) Q
  refine e ▸ sum_mem _ fun i u => Submodule.smul_of_tower_mem _ _ (mem_map_of_mem _ (v674953.2 fun m => ?_))
  obtain ⟨l, r⟩ := k i u
  have := w502421 l (v674953.1 h m)
  rw [← r, e]
  rw [e] at this
  simpa only [map_sum, map_smul, w440814, w623698] using this
end
theorem w932147 {R : Type} [CommRing R] [IsDomain R] [Algebra K R] (q : MvPolynomial (Fin (κ + 1)) K →ₐ[K] R) (s : Function.Surjective q) {χ}
    (n : χ ≠ 0) (z : q χ = 0) (i : ∀ Q, q (rename Fin.succ Q) = 0 → Q = 0) : Algebra.trdeg K (Polynomial R) = (κ + 1 : ℕ) := by
  let φ := q.comp (rename Fin.succ)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin κ) K) R := .of_algHom φ
  have : FaithfulSMul (MvPolynomial (Fin κ) K) R := (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero _).2 i)
  have t : ∀ Q, Polynomial.aeval (q (X 0)) (MvPolynomial.finSuccEquiv K κ Q) = q Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C r => exact (congrArg _ ((MvPolynomial.finSuccEquiv K κ).commutes r)).trans ((Polynomial.aeval_C ..).trans (congrArg q (rename_C ..)))
    | add _ _ u v => simp only [map_add, u, v]
    | mul_X _ j u =>
      rw [map_mul, map_mul, map_mul, u]
      cases j using Fin.cases
      · rw [finSuccEquiv_X_zero, Polynomial.aeval_X]
      · rw [finSuccEquiv_X_succ, Polynomial.aeval_C]; exact congrArg (_ * q ·) (rename_X ..)
  have u : IsAlgebraic (MvPolynomial (Fin κ) K) (q (X 0)) := ⟨_, (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K κ).injective).2 n, (t χ).trans z⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin κ) K) R := ⟨s.forall.2 fun Q => by
    rw [← t]
    induction MvPolynomial.finSuccEquiv K κ Q using Polynomial.induction_on' with
    | add _ _ v w => rw [map_add]; exact v.add w
    | monomial k c => rw [Polynomial.aeval_monomial]; exact (isAlgebraic_algebraMap c).mul (u.pow k)⟩
  rw [← trdeg_add_eq K R, ← trdeg_add_eq K (MvPolynomial (Fin κ) K) (A := R), trdeg_eq_zero (A := R), Polynomial.trdeg_of_isDomain,
    MvPolynomial.trdeg_of_isDomain]
  simp
theorem w707494 {R : Type} [CommRing R] [IsDomain R] [Algebra K R] (f : MvPolynomial σ K →ₐ[K] R) (t : Algebra.trdeg K R = m) (e : Fin m → σ)
    (i : ∀ Q, f (rename e Q) = 0 → Q = 0) : Algebra.trdeg K (MvPolynomial σ K ⧸ RingHom.ker f) = m := by
  refine le_antisymm ((trdeg_le_of_injective (Quotient.liftₐ _ f fun _ => id) ((injective_iff_map_eq_zero _).2
    (Quotient.mk_surjective.forall.2 fun _ h => Quotient.eq_zero_iff_mem.2 h))).trans_eq t) ((Cardinal.mk_fin _).ge.trans
      (AlgebraicIndependent.cardinalMk_le_trdeg (x := fun j => Quotient.mkₐ K _ (X (e j))) (algebraicIndependent_iff.2 fun Q h => i Q ?_)))
  rw [← comp_aeval_apply] at h
  rw [rename_eq_aeval]
  exact Quotient.eq_zero_iff_mem.1 h
section
variable {χ : MvPolynomial (Fin (κ + 1)) K} {a : σ → MvPolynomial (Fin (κ + 1)) K} (p : Prime χ)
include p
theorem v357690 {d δ : ℕ} {H : MvPolynomial (Fin (κ + 2)) K} {A : σ → MvPolynomial (Fin (κ + 2)) K} {F : σ → MvPolynomial σ K} {o : σ}
    {Y : Fin (κ + 1) → MvPolynomial σ K} (hH : H.IsHomogeneous d) (hA : ∀ i, (A i).IsHomogeneous d) (hF : ∀ i, (F i).IsHomogeneous δ)
    (e : bind₁ (Fin.cons 1 X) H = χ) (e' : ∀ i, bind₁ (Fin.cons 1 X) (A i) = a i) {π : MvPolynomial (Fin (κ + 2)) K →ₐ[K] MvPolynomial σ K}
    (hπ : π = bind₁ (Fin.cons (X o) Y)) (on : χ ∣ bind₁ a (bind₁ F (π H))) (eq : ∀ i, χ ∣ bind₁ a (bind₁ F (π (A i) * X o - π (A o) * X i)))
    (off : ¬ χ ∣ bind₁ a (bind₁ F (X o * π (A o)))) (h : P ∈ RingHom.ker (w603763 χ a)) : bind₁ F P ∈ RingHom.ker (w603763 χ a) := by
  have := v202846 p
  obtain ⟨E, _, _, z, k⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (z : σ → E), ∀ Q, χ ∣ bind₁ a (bind₁ F Q) ↔ aeval z Q = 0 := by
    let φ := (IsScalarTower.toAlgHom K _ (FractionRing (_ ⧸ span {χ}))).comp ((Quotient.mkₐ K (span {χ})).comp ((bind₁ a).comp (bind₁ F)))
    refine ⟨_, inferInstance, inferInstance, φ ∘ X, fun Q => ?_⟩
    rw [← aeval_unique φ, ← mem_span_singleton, ← Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
  simp only [k] at on eq off
  simp only [map_sub, map_mul, aeval_X, sub_eq_zero, mul_eq_zero, not_or] at eq off
  have w : ∀ {G : MvPolynomial (Fin (κ + 2)) K}, G.IsHomogeneous d →
      aeval (fun j => (z o)⁻¹ * aeval z (Y j)) (bind₁ (Fin.cons 1 X) G) = (z o)⁻¹ ^ d * aeval z (π G) := fun g => by
    rw [hπ, aeval_bind₁, aeval_bind₁, ← w890153 g]
    exact congrArg (aeval · _) (funext (Fin.cases (by simp [off.1]) fun j => by simp))
  rw [← sum_homogeneousComponent P, map_sum]
  refine sum_mem _ fun m _ => (w482005 ((homogeneousComponent_isHomogeneous m P).aeval _ hF)).2 ((k _).2 ?_)
  have := map_dvd (aeval fun j => (z o)⁻¹ * aeval z (Y j)) (v674953.1 h m)
  rw [← e, w hH, on, mul_zero, zero_dvd_iff, aeval_bind₁, show (fun i => aeval _ (a i)) = fun i => ((z o)⁻¹ ^ d * aeval z (π (A o)) * (z o)⁻¹) * z i from
    funext fun i => by rw [← e', w (hA i), mul_right_comm, mul_assoc _ _ (z i), ← eq, ← mul_assoc, mul_inv_cancel_right₀ off.1],
    w890153 (homogeneousComponent_isHomogeneous m P)] at this
  exact (mul_eq_zero.1 this).resolve_left (by simp [off.1, off.2])
omit p in
theorem v253188 (d : χ.degreeOf 0 ≠ 0) (Q : MvPolynomial (Fin κ) K) (h : χ ∣ rename Fin.succ Q) : Q = 0 := by_contra fun n => by
  have := Polynomial.natDegree_le_of_dvd (map_dvd (MvPolynomial.finSuccEquiv K κ) h) ((map_ne_zero_iff _
    (MvPolynomial.finSuccEquiv K κ).injective).2 ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective κ))).2 n))
  rw [natDegree_finSuccEquiv, natDegree_finSuccEquiv] at this
  refine d (Nat.le_zero.1 (this.trans_eq (by_contra fun q => ?_)))
  obtain ⟨j, -, r⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 q)
  exact Fin.succ_ne_zero j r
variable [Infinite K] (d : χ.degreeOf 0 ≠ 0) {e : Fin (κ + 1) → σ} (o : ¬ χ ∣ a (e 0))
include d o
theorem v777704 {Q} (h : Q ∈ RingHom.ker (w603763 χ fun j : Fin (κ + 1) => a (e 0) * rename Fin.succ ((Fin.cons 1 X : _ → MvPolynomial (Fin κ) K) j))) : Q = 0 := by
  rw [← sum_homogeneousComponent Q]
  refine Finset.sum_eq_zero fun m _ => ?_
  have g := homogeneousComponent_isHomogeneous m Q
  have := v674953.1 h m
  generalize homogeneousComponent m Q = G at g this
  rw [show bind₁ _ G = _ from w890153 g _ _, ← comp_aeval_apply] at this
  have := v253188 d _ ((p.dvd_or_dvd this).resolve_left fun q => o (p.dvd_of_dvd_pow q))
  refine (mul_eq_zero.1 (funext (q := 0) fun x => ?_)).resolve_left (X_ne_zero 0)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro n
  have := congrArg (aeval fun j => (x 0)⁻¹ * x j.succ) this
  rw [comp_aeval_apply, map_zero, show (fun j => aeval _ _) = fun j => (x 0)⁻¹ * x j from _root_.funext (Fin.cases (by simp [n]) fun j => by simp),
    w890153 g] at this
  exact (mul_eq_zero.1 this).resolve_left (by simp [n])
theorem w220956 (c : ∀ j : Fin κ, χ ∣ a (e j.succ) - a (e 0) * X j.succ) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ RingHom.ker (w603763 χ a)) = (κ + 1 : ℕ) := by
  have := v202846 p
  refine w707494 _ (w932147 (Quotient.mkₐ K _) Quotient.mk_surjective p.ne_zero (Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self χ))
    fun Q h => v253188 d Q (mem_span_singleton.1 (Quotient.eq_zero_iff_mem.1 h))) e fun Q h => v777704 p d o (RingHom.mem_ker.2 ?_)
  rw [← h, w603763, w603763, aeval_rename]
  exact congrArg (aeval · Q) (_root_.funext (Fin.cases (by simp) fun j => by
    simp only [Function.comp_apply, Fin.cons_succ, rename_X, Ideal.Quotient.eq.2 (mem_span_singleton.2 (c j))]))
end

end w858682.w542701
