import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.D.w239012
variable {μ ι E K : Type} [Field E] [CharZero E] [Field K] [CharZero K] (a : ι → MvPolynomial (μ ⊕ ι) ℚ)

def w507285 : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial μ (MvPolynomial ι ℚ) := aeval fun i => aeval (Sum.elim X fun j => C (X j)) (a i)
def G (y : ι → K) : MvPolynomial ι ℚ →+* MvPolynomial μ K := (map (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom).comp (w507285 a).toRingHom

theorem ev (y : ι → K) (γ : μ → K) (P : MvPolynomial ι ℚ) : eval γ (G a y P) = aeval (fun i => aeval (Sum.elim γ y) (a i)) P := by
  have e : ((eval γ).comp (map (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom)).comp (aeval (Sum.elim X fun j => C (X j)) : MvPolynomial (μ ⊕ ι) ℚ →ₐ[ℚ] _).toRingHom =
      (aeval (Sum.elim γ y) : MvPolynomial (μ ⊕ ι) ℚ →ₐ[ℚ] K).toRingHom := ringHom_ext' (RingHom.ext_rat _ _) (by rintro (i | i) <;> simp)
  exact DFunLike.congr_fun (ringHom_ext' (f := (eval γ).comp (G a y)) (g := (aeval fun i => aeval (Sum.elim γ y) (a i) : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom)
    (RingHom.ext_rat _ _) fun i => (congrArg (fun R => eval γ (map _ R)) (aeval_X _ i)).trans ((DFunLike.congr_fun e (a i)).trans
      (aeval_X (R := ℚ) (fun i => aeval (Sum.elim γ y) (a i)) i).symm)) P

theorem v657442 {x : ι → E} {y : ι → K} (h : ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) {R : MvPolynomial μ (MvPolynomial ι ℚ)}
    (z : map (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] E).toRingHom R = 0) : map (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom R = 0 :=
  MvPolynomial.ext _ _ fun β => (coeff_map _ _ _).trans (h _ ((coeff_map _ _ _).symm.trans (congrArg (fun p : MvPolynomial μ E => p.coeff β) z)))

theorem co (y : ι → K) (P : MvPolynomial ι ℚ) (β : μ →₀ ℕ) : (G a y P).coeff β = aeval y ((w507285 a P).coeff β) := coeff_map _ _ _

def v601406 (y : ι → K) (w u : MvPolynomial ι ℚ) : Prop := C (aeval y u) * G a y w = C (aeval y w) * G a y u

theorem v601406.v657442 {x : ι → E} {y : ι → K} (h : ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) {w u : MvPolynomial ι ℚ} (z : v601406 a x w u) : v601406 a y w u := by
  have := w239012.v657442 h (R := C u * w507285 a w - C w * w507285 a u) (by rw [map_sub, map_mul, map_mul, map_C, map_C]; exact sub_eq_zero.2 z)
  rw [map_sub, map_mul, map_mul, map_C, map_C] at this
  exact sub_eq_zero.1 this

theorem v279909 {Γ : Set (μ → ℚ)} (h : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0) {R : MvPolynomial μ K} (z : ∀ γ ∈ Γ, eval (Rat.cast ∘ γ) R = 0) : R = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun β => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by_contra fun n => n ?_
  have := congrArg (fun p : MvPolynomial μ ℚ => p.coeff β) (h (∑ α ∈ R.support, monomial α (l (R.coeff α))) fun γ m => by
    have := congrArg l (z γ m)
    rw [eval_eq, map_sum, map_zero] at this
    rw [map_sum, ← this]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_def, mul_comm, Finsupp.prod, Rat.cast_prod]
    simp only [Rat.cast_pow, Function.comp_apply])
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at this
  rwa [ite_eq_left (mem_support_iff.2 fun e => n (by rw [e, map_zero]))] at this

theorem lift {L : Type} [Field L] {x : ι → E} (t : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (g : MvPolynomial ι ℚ →+* L) (h : ∀ P, g P = 0 ↔ aeval x P = 0) :
    ∃ σ : E →+* L, ∀ P, σ (aeval x P) = g P := by
  let f := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] E).toRingHom
  obtain ⟨φ, hφ⟩ : ∃ φ : f.range →+* L, ∀ P, φ (f.rangeRestrict P) = g P := ⟨f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨g, fun P m => (h P).2 (congrArg Subtype.val m)⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
  have : IsFractionRing f.range E := .of_field _ _ fun z => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (t.ge IntermediateField.mem_top)
    exact ⟨f.rangeRestrict r, f.rangeRestrict s, e⟩
  have i : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun c z => by
    obtain ⟨P, rfl⟩ := f.rangeRestrict_surjective c
    exact Subtype.ext ((h P).1 ((hφ P).symm.trans z))
  exact ⟨IsFractionRing.lift i, fun P => (IsFractionRing.lift_algebraMap i (f.rangeRestrict P)).trans (hφ P)⟩

variable {a} {e : μ → ℚ} (he : ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y)
include he

theorem v122109 (y : ι → K) (P : MvPolynomial ι ℚ) : eval (Rat.cast ∘ e) (G a y P) = aeval y P := by rw [ev, he]

theorem v308409 {y : ι → K} {w u : MvPolynomial ι ℚ} {c : K} (h : G a y w = C c * G a y u) : v601406 a y w u := by
  have := congrArg (eval (Rat.cast ∘ e)) h
  rw [map_mul, eval_C, v122109 he, v122109 he] at this
  rw [v601406, h, this, map_mul]
  ring

theorem low {x : ι → E} (t : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (st : ∀ P, aeval x P = 0 → G a x P = 0) {S : Set E}
    (h : ∀ s ∈ S, ∃ w u, aeval x u ≠ 0 ∧ aeval x w = aeval x u * s ∧ v601406 a x w u) {w u : MvPolynomial ι ℚ} (u0 : aeval x u ≠ 0)
    (al : IsAlgebraic (IntermediateField.adjoin ℚ S) (aeval x w / aeval x u)) : v601406 a x w u := by
  obtain ⟨Ω, _, _, j⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (E →+* Ω) := ⟨AlgebraicClosure E, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  obtain ⟨j⟩ := j
  have := j.charZero_iff j.injective |>.1 inferInstance
  have w626790 : ∀ P : MvPolynomial ι ℚ, aeval (fun i => j (x i)) P = j (aeval x P) := fun P => (comp_aeval_apply x j.toRatAlgHom P).symm
  generalize (fun i => j (x i)) = y at w626790
  have s1 : ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0 := fun P z => by rw [w626790, z, map_zero]
  have s2 : ∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval x P = 0 := fun P z => (map_eq_zero j).1 ((w626790 P).symm.trans z)
  obtain ⟨L, _, k, w919495⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ Ω →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ Ω), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  obtain ⟨σ, hσ⟩ := lift t (k.comp (G a y)) fun P => (map_eq_zero_iff k w919495).trans
    ⟨fun z => s2 P ((v122109 he y P).symm.trans ((congrArg _ z).trans (map_zero _))), fun z => v657442 s1 (st P z)⟩
  replace hσ : ∀ P, k (G a y P) = σ (aeval x P) := fun P => (hσ P).symm
  let _ := (k.comp C).toAlgebra
  have eq : (IntermediateField.adjoin ℚ S).toSubfield ≤ σ.eqLocusField ((algebraMap Ω L).comp j) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun q => (map_ratCast σ q).trans (map_ratCast _ q).symm) fun s m => ?_)
    obtain ⟨w, u, u0, e, i⟩ := h s m
    have := congrArg k (i.v657442 a s1)
    rw [map_mul, map_mul, hσ, hσ, w626790, w626790, e, map_mul, map_mul, map_mul, map_mul, mul_assoc, mul_comm (σ _)] at this
    exact mul_right_cancel₀ ((map_ne_zero σ).2 u0) (mul_left_cancel₀ ((map_ne_zero ((k.comp C).comp j)).2 u0) this)
  obtain ⟨Q, q0, q⟩ := al
  have i : IsAlgebraic Ω (σ (aeval x w / aeval x u)) := ⟨Q.map (j.comp (algebraMap _ E)), Polynomial.map_ne_zero q0, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap Ω L).comp (j.comp (algebraMap (IntermediateField.adjoin ℚ S) E)) = σ.comp (algebraMap _ E) from
      RingHom.ext fun c => (eq c.2).symm, ← Polynomial.hom_eval₂]
    exact (congrArg σ q).trans (map_zero σ)⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible i.isIntegral))
  refine (v308409 he (c := c) (w919495 ?_)).v657442 a s2
  rw [map_mul, hσ, hσ, show k (C c) = _ from hc, ← map_mul, div_mul_cancel₀ _ u0]

theorem fin {Γ : Set (μ → ℚ)} (d : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0) {x : ι → E} {w u : MvPolynomial ι ℚ} (u0 : aeval x u ≠ 0) {V : Set E}
    (f : V.Finite) (h : ∀ γ ∈ Γ, eval (Rat.cast ∘ γ) (G a x u) ≠ 0 → eval (Rat.cast ∘ γ) (G a x w) / eval (Rat.cast ∘ γ) (G a x u) ∈ V) : v601406 a x w u := by
  have := v279909 d (R := G a x u * ∏ v ∈ f.toFinset, (G a x w - C v * G a x u)) fun γ m => by
    rw [map_mul, map_prod]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => Finset.prod_eq_zero (f.mem_toFinset.2 (h γ m n)) ?_)
    rw [map_sub, map_mul, eval_C, div_mul_cancel₀ _ n, sub_self]
  obtain ⟨v, -, z⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left fun z => u0 ((v122109 he x u).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact v308409 he (sub_eq_zero.1 z)

end w675311.D.w239012
