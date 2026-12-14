import P.M41489
import P.M87227
set_option autoImplicit false

namespace w858682.M.K
end w858682.M.K
namespace w438756.M.K
open w858682 w858682.M.K
variable [v139598]
open MvPolynomial w740347 w456828
open w456828.C (w676138)
noncomputable section
variable {K : Type} [Field K] {N d : ℕ}

def v208596 (μ : w213904 N d) : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
theorem prod_eq {R : Type} [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    (∏ i, X i ^ α i : MvPolynomial (Fin n) R) = monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem w487661 (u : w213904 N d → K) : w676138 u = ∑ μ : w213904 N d with ∑ i, (μ i : ℕ) = d, monomial (v208596 μ) (u μ) := by
  rw [w676138, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [w901613.w544947]; split_ifs
  · rw [prod_eq, smul_monomial, smul_eq_mul, mul_one]; rfl
  · exact smul_zero _
theorem w445574 {n : ℕ} (α : Fin n →₀ ℕ) : α.degree = ∑ i, α i := Finsupp.degree_eq_sum α
theorem w791110 (α : Fin (N + 2) →₀ ℕ) (c : K) : w117276 (monomial α c) = monomial α.tail c := by
  rw [w117276, bind₁_monomial, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_subset (Finset.subset_univ _) fun i _ h => by
    rw [Finsupp.notMem_support_iff.1 h, pow_zero], Fin.prod_univ_succ]
  simp [Finsupp.tail_apply]
theorem w497090 {ι σ K : Type} [CommRing K] [DecidableEq σ] (s : Finset ι) (f : ι → σ →₀ ℕ) (u : ι → K) (i : Set.InjOn f s) {a} (m : a ∈ s) :
    (∑ μ ∈ s, monomial (f μ) (u μ)).coeff (f a) = u a := by
  rw [coeff_sum, Finset.sum_eq_single_of_mem a m fun b n o => by rw [coeff_monomial, if_neg fun e => o (i n m e)], coeff_monomial, if_pos rfl]
theorem w069986 {ι σ : Type} (s : Finset ι) (f : ι → σ →₀ ℕ) (i : Set.InjOn f s) (P : MvPolynomial σ K) (h : ∀ α ∈ P.support, ∃ a ∈ s, f a = α) :
    ∑ μ ∈ s, monomial (f μ) (P.coeff (f μ)) = P := by
  classical
  ext α
  by_cases e : ∃ a ∈ s, f a = α
  · obtain ⟨a, m, rfl⟩ := e
    exact w497090 s f (fun μ => P.coeff (f μ)) i m
  · rw [coeff_sum, Finset.sum_eq_zero fun b n => by rw [coeff_monomial, if_neg fun o => e ⟨b, n, o⟩], notMem_support_iff.1 fun o => e (h α o)]
theorem w040237 : Function.Injective (v208596 : w213904 N d → _) := fun _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i)
theorem w030159 (α : Fin (N + 1) →₀ ℕ) (h : ∑ i, α i = d) : ∃ μ ∈ Finset.univ.filter fun μ : w213904 N d => ∑ i, (μ i : ℕ) = d, v208596 μ = α :=
  ⟨fun i => ⟨α i, Nat.lt_succ_of_le (h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, Finsupp.ext fun _ => rfl⟩
theorem w430461 : Set.InjOn (fun μ : w213904 (N + 1) d => (v208596 μ).tail) (Finset.univ.filter fun μ : w213904 (N + 1) d => ∑ i, (μ i : ℕ) = d) :=
  fun μ a ν b e => by
    have q : ∀ i : Fin (N + 1), (μ i.succ : ℕ) = ν i.succ := fun i => DFunLike.congr_fun e i
    have := (Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 b).2.symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => (ν i : ℕ)), Finset.sum_congr rfl fun i _ => q i] at this
    exact funext (Fin.cases (Fin.ext (Nat.add_right_cancel this)) fun i => Fin.ext (q i))
theorem w969861 (u : w213904 (N + 1) d → K) : w117276 (w676138 u) = ∑ μ : w213904 (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (v208596 μ).tail (u μ) := by
  simp only [w487661, map_sum, w791110]
theorem w718620 : w846000 := fun K _ N d => by
  have sp : ∀ (u : w213904 (N + 1) d → K), ∀ α ∈ (w117276 (w676138 u)).support, ∃ μ : w213904 (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ := fun u α m => by
    rw [w969861, mem_support_iff, coeff_sum] at m
    obtain ⟨μ, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero m
    rw [coeff_monomial] at b
    exact ⟨μ, (Finset.mem_filter.1 a).2, fun i => DFunLike.congr_fun (ite_ne_right_iff.1 b).1.symm i⟩
  refine ⟨fun u => ⟨?_, fun L _ φ => by simp only [w487661, map_sum, map_monomial, Function.comp]⟩, fun P h => ⟨fun μ => P.coeff (v208596 μ), ?_⟩,
    fun P h => ⟨fun μ => P.coeff (v208596 μ).tail, ?_⟩, fun u => ⟨Finset.sup_le fun α m => ?_, fun μ e => ?_, sp u⟩⟩
  · rw [w487661]
    exact IsHomogeneous.sum _ _ _ fun μ m => isHomogeneous_monomial _ ((w445574 _).trans (Finset.mem_filter.1 m).2)
  · rw [w487661]
    exact w069986 _ _ w040237.injOn P fun α m => w030159 α ((w445574 α).symm.trans (by_contra fun o => mem_support_iff.1 m (h.coeff_eq_zero o)))
  · rw [w969861]
    refine w069986 _ _ w430461 P fun α m => ?_
    have l : ∑ i, α i ≤ d := (w445574 α).ge.trans ((le_totalDegree m).trans h)
    obtain ⟨μ, a, b⟩ := w030159 (d := d) (α.cons (d - ∑ i, α i)) (by rw [Fin.sum_univ_succ]; simp [l])
    exact ⟨μ, a, by rw [b, Finsupp.tail_cons]⟩
  · obtain ⟨μ, a, b⟩ := sp u α m
    rw [Fin.sum_univ_succ, ← Finset.sum_congr rfl fun i _ => b i] at a
    exact (w445574 α).le.trans (Nat.le_of_add_left_le a.le)
  · rw [w969861]
    exact w497090 _ (fun μ : w213904 (N + 1) d => (v208596 μ).tail) u w430461 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)

theorem w497158 {L : Type} [Field L] [Algebra K L] (w : Fin (N + 1) → L) (P : w387038 N K) :
    (finSuccEquiv K N P).eval₂ (aeval fun j : Fin N => w j.succ).toRingHom (w 0) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q a b => rw [map_add, Polynomial.eval₂_add, a, b, map_add]
  | mul_X p i a =>
    rw [map_mul, Polynomial.eval₂_mul, a, map_mul]
    refine i.cases ?_ fun j => ?_
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem gen : w802107 := fun K L _ _ _ κ χ w ir i z P e => by
  classical
  let R := MvPolynomial (Fin κ) K
  let F := FractionRing R
  letI : NormalizedGCDMonoid R := Nonempty.some inferInstance
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F →+* L, ψ.comp (algebraMap R F) = (aeval fun j : Fin κ => w j.succ : R →ₐ[K] L).toRingHom :=
    ⟨IsFractionRing.lift (A := R) (g := (aeval fun j : Fin κ => w j.succ : R →ₐ[K] L).toRingHom) i,
      RingHom.ext fun a => (RingHom.comp_apply _ _ _).trans (IsFractionRing.lift_algebraMap i a)⟩
  have ev : ∀ P, ((finSuccEquiv K κ P).map (algebraMap R F)).eval₂ ψ (w 0) = aeval w P := fun P => by
    rw [Polynomial.eval₂_map, hψ, w497158]
  rw [← map_dvd_iff (finSuccEquiv K κ)]
  rw [← ev] at z e
  have w518053 := ir.map (finSuccEquiv K κ).toMulEquiv
  change Irreducible (finSuccEquiv K κ χ) at w518053
  generalize finSuccEquiv K κ χ = p at z w518053
  generalize finSuccEquiv K κ P = q at e
  have pr : p.IsPrimitive := w518053.isPrimitive fun o => w518053.ne_zero (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o, Polynomial.map_C, Polynomial.eval₂_C, map_eq_zero, FaithfulSMul.algebraMap_eq_zero_iff] at z
    rw [Polynomial.eq_C_of_natDegree_eq_zero o, z, map_zero])
  refine pr.dvd_of_fraction_map_dvd_fraction_map (K := F) (by_contra fun o => ?_)
  obtain ⟨a, b, c⟩ := ((pr.irreducible_iff_irreducible_map_fraction_map (K := F)).1 w518053).coprime_iff_not_dvd.2 o
  have := congrArg (Polynomial.eval₂ ψ (w 0)) c
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, z, e, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at this
  exact zero_ne_one this

theorem w850467 {R : Type} [CommRing R] (n : ℕ) : ∀ (χ : MvPolynomial (Fin n) R) α, χ.coeff α = 1 → χ ∈ nonZeroDivisors _ := by
  induction n with
  | zero => intro χ α h; rw [eq_C_of_isEmpty χ, Subsingleton.elim 0 α, h, C_1]; exact one_mem _
  | succ n ih =>
    intro χ α h
    have := Polynomial.mem_nonzeroDivisors_of_coeff_mem (p := finSuccEquiv R n χ) (α 0) (ih _ α.tail (by rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail, h]))
    exact mem_nonZeroDivisors_iff_left.2 fun x e => (finSuccEquiv R n).injective ((mem_nonZeroDivisors_iff_left.1 this _ (by
      rw [← map_mul, e, map_zero])).trans (map_zero _).symm)
theorem w347792 : w356771 := fun R K _ _ φ κ χ P α i h ⟨Q, e⟩ => by
  classical
  letI := φ.toAlgebra
  let V := K ⧸ (1 : Submodule R K)
  letI : Module Rᵐᵒᵖ V := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
  obtain ⟨Q', q⟩ : ∃ Q' : w387038 κ (TrivSqZeroExt R V), ∀ β, Q'.coeff β = .inr (Submodule.mkQ _ (Q.coeff β)) :=
    ⟨∑ β ∈ Q.support, monomial β (.inr (Submodule.mkQ _ (Q.coeff β))), fun β => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ite_not]
      split_ifs with o
      exacts [by rw [o, map_zero, TrivSqZeroExt.inr_zero], rfl]⟩
  have z : Q' = 0 := mem_nonZeroDivisors_iff_left.1 (w850467 _ (map (TrivSqZeroExt.inlHom R V) χ) α (by rw [coeff_map, h, map_one])) Q' (by
    ext1 γ
    have : Submodule.mkQ (1 : Submodule R K) ((map φ χ * Q).coeff γ) = 0 := by
      rw [← e, coeff_map]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨_, rfl⟩)
    replace this := congrArg (TrivSqZeroExt.inrHom R V) this
    rw [coeff_mul, map_sum, map_sum, map_zero] at this
    refine (coeff_mul _ _ _).trans (.trans (Finset.sum_congr rfl fun x _ => ?_) (this.trans (by simp)))
    rw [coeff_map, coeff_map, q, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inl_mul_inr, ← map_smul]; rfl)
  choose c hc using fun β => Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 (TrivSqZeroExt.inr_injective (R := R)
    (((q β).symm.trans (by simp [z])).trans (TrivSqZeroExt.inr_zero R).symm)))
  refine ⟨∑ β ∈ Q.support, monomial β (c β), map_injective φ i ?_⟩
  rw [e, map_mul, map_sum]
  congr 1
  exact Q.as_sum.trans (Finset.sum_congr rfl fun β _ => by rw [map_monomial]; exact congrArg _ (hc β).symm)

end
end w438756.M.K
