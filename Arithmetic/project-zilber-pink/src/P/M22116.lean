import P.M53158
import P.M72960

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open Polynomial (derivative)

theorem w844389 {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra K L] {n δ : ℕ} {x : Fin n → L} (i : ∀ j, IsIntegral K (x j))
    (h : ∀ c : Fin n → ℂ, (minpoly K (∑ j, algebraMap ℂ K (c j) • x j)).natDegree ≤ δ) (y : Fin (δ + 1) → L)
    (m : ∀ j, y j ∈ IntermediateField.adjoin K (Set.range x)) : ¬LinearIndependent K y := fun li => by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  haveI := IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 i)
  let z : Fin n → IntermediateField.adjoin K (Set.range x) := fun j => ⟨x j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun q : {q : (_ →ₐ[K] AlgebraicClosure K) × _ // q.1 ≠ q.2} =>
    LinearMap.ker (Fintype.linearCombination ℂ fun j => q.1.1 (z j) - q.1.2 (z j))) fun q e => q.2
      (IntermediateField.algHom_ext_of_eq_adjoin K rfl (by
        rintro _ ⟨j, rfl⟩
        simpa [sub_eq_zero] using e.ge (Submodule.mem_top (x := Pi.single j 1))))
  have e := h c
  rw [show ∑ j, algebraMap ℂ K (c j) • x j = ↑(∑ j, algebraMap ℂ K (c j) • z j) by simp [z], ← IntermediateField.minpoly_eq] at e
  have := (LinearIndependent.of_comp (IntermediateField.adjoin K (Set.range x)).val.toLinearMap
    (v := fun j => (⟨y j, m j⟩ : IntermediateField.adjoin K (Set.range x))) li).fintype_card_le_finrank
  rw [Fintype.card_fin, ← AlgHom.card K _ (AlgebraicClosure K)] at this
  refine absurd (this.trans ((Finset.card_le_card_of_injOn (fun φ => φ (∑ j, algebraMap ℂ K (c j) • z j)) (fun φ _ =>
    Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero_of_finite _ _, minpoly.aeval_algHom _ φ _⟩)) fun φ _ φ' _ q =>
      by_contra fun ne => hc ⟨(φ, φ'), ne⟩ ?_).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (Polynomial.natDegree_map_le.trans e))))) (by omega)
  have t : ∀ φ : _ →ₐ[K] AlgebraicClosure K, φ (∑ j, algebraMap ℂ K (c j) • z j) = ∑ j, c j • φ (z j) := fun φ =>
    (map_sum φ _ _).trans (Finset.sum_congr rfl fun j _ => (φ.toLinearMap.map_smul _ _).trans (algebraMap_smul _ _ _))
  exact (Finset.sum_congr rfl fun j _ => smul_sub _ _ _).trans ((Finset.sum_sub_distrib _ _).trans
    (sub_eq_zero.2 ((t φ).symm.trans (q.trans (t φ')))))

section
variable {e : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (MvPolynomial (Fin (e + 1)) ℂ) B]
  [IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) B] [Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) B]
  [FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) B]
local notation "𝔸" => MvPolynomial (Fin (e + 1)) ℂ
theorem w809121 (f : B) {v : Fin (e + 1) → ℂ} {a : ℂ} (r : (minpoly 𝔸 f).eval₂ (eval v) a = 0) :
    ∃ ψ : B →ₐ[ℂ] ℂ, ∀ p : Polynomial 𝔸, ψ (Polynomial.aeval f p) = p.eval₂ (eval v) a := by
  let φ : Polynomial 𝔸 →+* ℂ := Polynomial.eval₂RingHom (eval v) a
  letI := (Polynomial.aeval f : Polynomial 𝔸 →ₐ[𝔸] B).toRingHom.toAlgebra
  haveI : IsScalarTower 𝔸 (Polynomial 𝔸) B := .of_algebraMap_eq fun x => ((Polynomial.aeval f).commutes x).symm
  haveI : Algebra.IsIntegral (Polynomial 𝔸) B := ⟨fun b => (Algebra.IsIntegral.isIntegral (R := 𝔸) b).tower_top⟩
  haveI := RingHom.ker_isMaximal_of_surjective φ fun c => ⟨.C (.C c), by simp [φ]⟩
  obtain ⟨Q, w087246, w105579⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker φ) fun p z => by
    obtain ⟨u, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral f) (show Polynomial.aeval f p = 0 from z)
    exact (map_mul φ _ _).trans (mul_eq_zero_of_left r _)
  have e : ∀ p, Ideal.Quotient.mk Q (Polynomial.aeval f p) = algebraMap ℂ _ (φ p) := fun p => Ideal.Quotient.eq.2 (by
    have : Polynomial.aeval f (p - .C (algebraMap ℂ 𝔸 (φ p))) ∈ Q := w105579.ge (by simp [φ])
    rwa [map_sub, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply] at this)
  haveI : Algebra.IsIntegral ℂ (B ⧸ Q) := ⟨fun b => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, p1, p2⟩ := Algebra.IsIntegral.isIntegral (R := 𝔸) b
    exact ⟨p.map (eval v), p1.map _, by
      rw [Polynomial.eval₂_map, show (algebraMap ℂ _).comp (eval v) = (Ideal.Quotient.mk Q).comp (algebraMap 𝔸 B) from
        RingHom.ext fun x => by simpa [φ] using (e (.C x)).symm, ← Polynomial.hom_eval₂, p2, map_zero]⟩⟩
  let E := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun p => (congrArg E.symm (e p)).trans (E.symm.commutes _)⟩
theorem w372124 (f : B) {h : B} (h0 : h ≠ 0) : ∃ (v : Fin (e + 1) → ℂ) (S : Finset ℂ), S.card = (minpoly 𝔸 f).natDegree ∧
    ∀ a ∈ S, ∃ ψ : B →ₐ[ℂ] ℂ, ψ h ≠ 0 ∧ ψ f = a ∧ ∀ Q, ψ (algebraMap 𝔸 B Q) = eval v Q := by
  classical
  have i := Algebra.IsIntegral.isIntegral (R := 𝔸) f
  have n := (minpoly.natDegree_pos i).ne'
  obtain ⟨N, w314287, g, hg⟩ := (Algebra.IsIntegral.isIntegral (R := 𝔸) _).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h0 fun z => Polynomial.not_dvd_of_natDegree_lt
      (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero n) (Polynomial.natDegree_derivative_lt n)
        (minpoly.isIntegrallyClosed_dvd i z)))
  obtain ⟨v, w573381⟩ : ∃ v, eval v N ≠ 0 := not_forall.1 fun q => w314287 (MvPolynomial.funext fun v => (q v).trans (map_zero _).symm)
  have m := ((minpoly.monic i).map (eval v)).ne_zero
  have key : ∀ a, ((minpoly 𝔸 f).map (eval v)).IsRoot a → ¬(derivative ((minpoly 𝔸 f).map (eval v))).IsRoot a ∧
      ∃ ψ : B →ₐ[ℂ] ℂ, ψ h ≠ 0 ∧ ψ f = a ∧ ∀ Q, ψ (algebraMap 𝔸 B Q) = eval v Q := fun a r => by
    obtain ⟨ψ, hψ⟩ := w809121 f ((Polynomial.eval_map _ _).symm.trans r)
    have c : ∀ Q, ψ (algebraMap 𝔸 B Q) = eval v Q := fun Q => by simpa using hψ (.C Q)
    rw [← c, hg, map_mul, map_mul, hψ, ← Polynomial.eval_map, ← Polynomial.derivative_map] at w573381
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul w573381), ψ, left_ne_zero_of_mul (left_ne_zero_of_mul w573381), by simpa using hψ .X, c⟩
  refine ⟨v, _, ?_, fun a q => (key a ((Polynomial.mem_roots m).1 (Multiset.mem_toFinset.1 q))).2⟩
  rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 fun a => (Polynomial.count_roots _).trans_le
    (not_lt.1 fun q => let ⟨p, q⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot m).1 q; (key a p).1 q)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, (minpoly.monic i).natDegree_map]
instance : IsIntegrallyClosed 𝔸 := inferInstance
theorem w439201 (K F : Type) [Field K] [Field F] [Algebra 𝔸 K] [IsFractionRing 𝔸 K] [Algebra B F] [IsFractionRing B F] [Algebra K F]
    [Algebra 𝔸 F] [Algebra ℂ K] [Algebra ℂ F] [IsScalarTower ℂ 𝔸 K] [IsScalarTower 𝔸 K F] [IsScalarTower 𝔸 B F] [IsScalarTower ℂ B F]
    (h0 : E.v019152) {j k δ : ℕ} {x : Fin j → B} (li : LinearIndependent ℂ x) (h : ∀ c : Fin j → ℂ,
    E.w654877 (algebraMap 𝔸 B) k (∑ i, c i • x i) ∧ (minpoly 𝔸 (∑ i, c i • x i)).natDegree ≤ δ) : j ≤ δ * (k + 1) ^ e := by
  haveI : FaithfulSMul 𝔸 F := .trans _ B _
  haveI : IsScalarTower ℂ 𝔸 F := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply 𝔸 B F, ← IsScalarTower.algebraMap_apply ℂ 𝔸 B, ← IsScalarTower.algebraMap_apply]
  haveI : IsScalarTower ℂ K F := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ 𝔸 K, ← IsScalarTower.algebraMap_apply 𝔸 K F, ← IsScalarTower.algebraMap_apply]
  let ι := IsScalarTower.toAlgHom ℂ B F
  let L := IntermediateField.adjoin K (Set.range (ι ∘ x))
  have a : ∀ Q, algebraMap 𝔸 F Q ∈ L := fun Q => by rw [IsScalarTower.algebraMap_apply 𝔸 K F]; exact L.algebraMap_mem _
  have c : ∀ z, algebraMap ℂ F z ∈ L := fun z => by rw [IsScalarTower.algebraMap_apply ℂ K F]; exact L.algebraMap_mem _
  have s : ∀ c : Fin j → ℂ, ∑ i, c i • (ι ∘ x) i = ι (∑ i, c i • x i) := fun c => by simp only [map_sum, map_smul, Function.comp]
  have := h0 e k δ F (IsScalarTower.toAlgHom ℂ 𝔸 _) L.toSubfield (Submodule.span ℂ (Set.range (ι ∘ x)))
    (FaithfulSMul.algebraMap_injective _ _) (fun y m => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
      refine ⟨(h u).1.imp fun m => Exists.imp fun p q => ⟨q.1, ?_⟩, div_mem (sum_mem fun i _ => by
        rw [Algebra.smul_def]; exact mul_mem (c _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)) (_root_.pow_mem (a _) _)⟩
      have := congrArg ι q.2
      rw [s]
      generalize ∑ i, u i • x i = b at this
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, show ∀ Q, ι (algebraMap 𝔸 B Q) = algebraMap 𝔸 F Q from
        fun Q => (IsScalarTower.algebraMap_apply 𝔸 B F Q).symm] at this
      exact this) (fun y m => by
      obtain ⟨u, p, q⟩ := Fintype.not_linearIndependent_iff.1 (mt (LinearIndependent.iff_fractionRing 𝔸 K).1
        (w844389 (fun i => ((Algebra.IsIntegral.isIntegral (R := 𝔸) (x i)).algebraMap (B := F)).tower_top) (fun u => by
          simp only [algebraMap_smul]
          exact (congrArg (fun b => (minpoly K b).natDegree) (s u)).trans_le ((congrArg Polynomial.natDegree
            (minpoly.isIntegrallyClosed_eq_field_fractions K F (Algebra.IsIntegral.isIntegral (R := 𝔸) _))).trans_le
              (Polynomial.natDegree_map_le.trans (h u).2))) y m))
      exact ⟨u, Function.ne_iff.2 q, (Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm).trans p⟩)
    (fun i => div_mem (a _) (a _)) c
  have r := (linearIndependent_span (li.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (IsFractionRing.injective B _)))).cardinal_le_rank
  rw [Cardinal.mk_fin] at r
  exact_mod_cast r.trans this
theorem w768924 (h0 : E.v019152) {j k δ : ℕ} {x : Fin j → B} (li : LinearIndependent ℂ x) (h : ∀ c : Fin j → ℂ,
    E.w654877 (algebraMap 𝔸 B) k (∑ i, c i • x i) ∧ (minpoly 𝔸 (∑ i, c i • x i)).natDegree ≤ δ) : j ≤ δ * (k + 1) ^ e := by
  haveI : FaithfulSMul 𝔸 (FractionRing B) := .trans _ B _
  letI := FractionRing.liftAlgebra 𝔸 (FractionRing B)
  haveI := FractionRing.isScalarTower_liftAlgebra 𝔸 (FractionRing B)
  exact w439201 (FractionRing 𝔸) (FractionRing B) h0 li h
end

variable {D : w063846} {w k : ℕ} {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ}
theorem w762499 (w924829 : F.w311857) : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (hat : ℕ → w902096 D → R)
    (ev : D.X → ℂ → R →ₐ[ℂ] ℂ), (∀ k f x t, ev x t (hat k f) = t ^ k * f.1 x) ∧ ∀ r, (∀ x t, ev x t r = 0) → r = 0 := by
  let ρ : w902096 D →ₐ[ℂ] D.X → ℂ := Pi.algHom ℂ _ fun x => (Pi.evalAlgHom ℂ _ x.1).comp (w902096 D).val
  haveI : Nonempty D.X := ⟨⟨_, w350410⟩⟩
  haveI : NoZeroDivisors ρ.range := ⟨by
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩ h
    exact (w403806 w924829 _ f.2 _ g.2 fun x m => congrFun (congrArg Subtype.val h) ⟨x, m⟩).imp
      (fun q => Subtype.ext (funext fun x => q _ x.2)) fun q => Subtype.ext (funext fun x => q _ x.2)⟩
  haveI := NoZeroDivisors.to_isDomain ρ.range
  let e : D.X → ρ.range →ₐ[ℂ] ℂ := fun x => (Pi.evalAlgHom ℂ _ x).comp ρ.range.val
  refine ⟨Polynomial ρ.range, inferInstance, inferInstance, inferInstance, fun k f => .X ^ k * .C (ρ.rangeRestrict f),
    fun x t => (Polynomial.aeval t).comp (Polynomial.mapAlgHom (e x)), fun k f x t => by
      simp only [AlgHom.comp_apply, map_mul, map_pow, Polynomial.coe_mapAlgHom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl, fun r h =>
      Polynomial.ext fun n => Subtype.ext (funext fun x => ?_)⟩
  have : r.map (e x) = 0 := Polynomial.funext fun t => by simpa using h x t
  exact (Polynomial.coeff_map (e x : ρ.range →+* ℂ) n).symm.trans (by rw [this]; rfl)
local notation "𝔸" => MvPolynomial (Fin (v426578 D + 1)) ℂ
theorem w318689 (w924829 : F.w311857) (w579066 : 0 < w) (m : ∀ i, (s · i) ∈ w902096 D) (id : v658437 D.X s) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B)
    (_ : Algebra ℂ B) (_ : Algebra 𝔸 B) (_ : IsScalarTower ℂ 𝔸 B) (_ : Algebra.IsIntegral 𝔸 B) (_ : FaithfulSMul 𝔸 B)
    (ev : D.X → ℂ → B →ₐ[ℂ] ℂ), (∀ a b, (∀ x t, ev x t a = ev x t b) → a = b) ∧ (∀ Q x t, ev x t (algebraMap 𝔸 B Q) = eval (t ^ w • s x) Q) ∧
      ∀ k, ∀ f ∈ w902096 D, Int D.X Set.univ k (fun x => f x ^ w) s → ∃ b, ∀ x t, ev x t b = t ^ k * f x := by
  obtain ⟨R, _, _, _, hat, ev, h1, h2⟩ := w762499 (D := D) w924829
  letI := (aeval fun i => hat w ⟨_, m i⟩ : 𝔸 →ₐ[ℂ] R).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ 𝔸 R := .of_algebraMap_eq fun c => ((aeval fun i => hat w ⟨_, m i⟩ : 𝔸 →ₐ[ℂ] R).commutes c).symm
  have e : ∀ Q x t, ev x t (algebraMap 𝔸 R Q) = eval (t ^ w • s x) Q := fun Q x t =>
    (w191094 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => h1 _ _ _ _))
  refine ⟨integralClosure 𝔸 R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun Q z => ?_), fun x t => (ev x t).comp
      ((integralClosure 𝔸 R).val.restrictScalars ℂ), fun a b h => Subtype.ext (sub_eq_zero.1 (h2 _ fun x t =>
        (map_sub _ _ _).trans (sub_eq_zero.2 (h x t)))), e, fun k f o ⟨P, p1, p2, w042049⟩ =>
          ⟨⟨hat k ⟨f, o⟩, IsIntegral.of_pow w579066 ⟨P, p1, h2 _ fun x t => ?_⟩⟩, h1 _ _⟩⟩
  · rw [← MvPolynomial.sum_homogeneousComponent Q]
    refine Finset.sum_eq_zero fun j _ => id j _ (MvPolynomial.homogeneousComponent_isHomogeneous j Q) fun y q =>
      v715206.v916255 (η := s y) w579066 (Polynomial.funext fun t => ?_) j
    refine (w191094 (Polynomial.aeval t) _ Q).trans (Eq.trans ?_ ((e Q ⟨y, q⟩ t).symm.trans (by
      rw [show algebraMap 𝔸 R Q = 0 from congrArg Subtype.val z, map_zero, Polynomial.eval_zero])))
    exact congrArg (eval · Q) (funext fun i => by simp [mul_comm])
  · refine (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e Q x t) ?_)
      ((w443571 (fun m => (p2 m).1) (t ^ w) (f x ^ w) (s x)).trans (mul_eq_zero_of_right _ (w042049 x x.2))))
    exact (map_pow (ev x t) _ _).trans (by rw [h1]; ring)

end w581521.w926680.J
