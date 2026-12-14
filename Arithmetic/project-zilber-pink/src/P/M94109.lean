import P.M63722

set_option autoImplicit false
noncomputable section
namespace w581521.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open w810138.F (w340002 w071643)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

theorem w466702 {A B : Type} [CommRing A] [Algebra A ℂ] [Algebra ℚ A] [IsScalarTower ℚ A ℂ] [CommRing B] (φ : B →+* w340002)
    {v : σ → ℂ} (h : ∀ j, IsIntegral A (v j)) (G : MvPolynomial σ B) :
    IsIntegral A (eval₂Hom ((algebraMap w340002 ℂ).comp φ) v G) :=
  eval₂_mem (s := integralClosure A ℂ) (f := (algebraMap w340002 ℂ).comp φ)
    (fun i _ => (w119897 (φ (G.coeff i))).isIntegral.tower_top) h
theorem w023310 (L : Subfield ℂ) {u : ℂ} (hu : IsIntegral L u) (u0 : u ≠ 0) : ∃ x ∈ L, x ≠ 0 ∧ ∃ r, 0 < r ∧
    ∀ (A : Subalgebra ℚ ℂ) (g : ℂ), (∀ z ∈ A, z ∈ L) → g ∈ L → IsIntegral A (u * g) → IsIntegral A (x * g ^ r) := by
  have m := (minpoly.monic hu).map (algebraMap L ℂ)
  have s := IsAlgClosed.splits ((minpoly L u).map (algebraMap L ℂ))
  refine ⟨_, ((minpoly L u).coeff 0).2, fun w => minpoly.coeff_zero_ne_zero hu u0 (Subtype.ext w), _,
    (minpoly.natDegree_pos hu).trans_eq (((minpoly.monic hu).natDegree_map (algebraMap L ℂ)).symm.trans
      s.natDegree_eq_card_roots), fun A g a b ⟨p, p1, p2⟩ => ?_⟩
  have k : ∀ T : Multiset ℂ, T.prod * g ^ T.card = (T.map (· * g)).prod := fun T => by
    rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate]
  rw [show ((minpoly L u).coeff 0 : ℂ) = _ from (Polynomial.coeff_map (algebraMap L ℂ) 0).symm.trans
    (s.coeff_zero_eq_prod_roots_of_monic m), mul_assoc, k]
  refine (isIntegral_one.neg.pow _).mul (IsIntegral.multiset_prod fun x c => ?_)
  obtain ⟨x, c', rfl⟩ := Multiset.mem_map.1 c
  have e : ∀ x : ℂ, Polynomial.aeval x ((p.map (A.val.toRingHom.codRestrict L fun z => a _ z.2)).comp
      (.X * .C ⟨g, b⟩)) = p.eval₂ (algebraMap A ℂ) (x * g) := fun x => by
    rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  exact ⟨p, p1, (e x).symm.trans (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd L u ((e u).trans p2))
    (Polynomial.mem_aroots.1 c').2)⟩
theorem v563462 {B : Type} [CommRing B] (r : ℚ →+* B) (i : σ → κ) (Q : Polynomial (MvPolynomial σ B)) (a b : MvPolynomial κ B)
    (g : MvPolynomial κ ℚ) : ∃ H : MvPolynomial κ B, ∀ (ψ : B →+* ℂ) z, eval₂Hom ψ z b ≠ 0 → (eval₂Hom ψ z H = 0 ↔
      Q.eval₂ (eval₂Hom ψ (z ∘ i)) (eval₂Hom ψ z a * aeval z g / eval₂Hom ψ z b) = 0) :=
  ⟨((Q.map (rename i : _ →ₐ[B] MvPolynomial κ B).toRingHom).scaleRoots b).eval (a * map r g), fun ψ z w => by
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename i : _ →ₐ[B] MvPolynomial κ B).toRingHom) (eval₂Hom ψ z)
      (eval₂Hom ψ z a * aeval z g / eval₂Hom ψ z b) b
    rw [mul_div_cancel₀ _ w, Polynomial.eval₂_map, show (eval₂Hom ψ z).comp (rename i : _ →ₐ[B] MvPolynomial κ B).toRingHom =
      eval₂Hom ψ (z ∘ i) from RingHom.ext fun G => eval₂Hom_rename _ _ _ _] at this
    rw [← Polynomial.eval₂_at_apply, map_mul, eval₂Hom_map_hom, Subsingleton.elim (ψ.comp r) (algebraMap ℚ ℂ)]
    exact (Eq.congr_left this).trans (mul_eq_zero.trans (or_iff_right (pow_ne_zero _ w)))⟩
theorem w566004 : w164138 := fun κ τ _ _ η a b g R ha hb h => by
  have hP := w524831 η
  choose Q w087246 w105579 using h
  obtain ⟨y, w223984, y2⟩ := w288256 hP fun w => (hP.mem_or_mem w).elim ha hb
  obtain ⟨B, s, hB⟩ := w398907 ((a.coeffs.finite_toSet.union b.coeffs.finite_toSet).union ((Set.finite_range y).union
    (Set.finite_iUnion fun t => (Q t).coeffs.finite_toSet.biUnion fun c _ => c.coeffs.finite_toSet)))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff] at s
  obtain ⟨a, rfl⟩ := w906576 B s.1.1
  obtain ⟨b, rfl⟩ := w906576 B s.1.2
  choose Q' e _ w358612 using fun t => Polynomial.lifts_and_natDegree_eq_and_monic (f := map (algebraMap B ℂ))
    ((Polynomial.lifts_iff_coeffs_subset_range _).2 fun c w => w906576 B (s.2.2 t c w)) (w087246 t)
  obtain ⟨y, rfl⟩ : ∃ x : κ → B, algebraMap B ℂ ∘ x = y := ⟨fun j => ⟨_, s.2.1 j⟩, rfl⟩
  obtain ⟨φ, c⟩ := hB (eval y (a * b)) fun w => y2 (by rw [← map_mul, eval_map, ← eval₂_comp, w, map_zero])
  have n : eval₂Hom ((algebraMap w340002 ℂ).comp (φ : B →+* w340002)) η (a * b) ≠ 0 := fun w => c (by
    have := w223984 _ (v797687 ((eval₂_map _ _ _ _).trans w))
    rw [aeval_map_algebraMap] at this
    have := (map_eq_zero_iff B.val Subtype.val_injective).1 ((comp_aeval_apply y B.val _).trans this)
    exact (eval₂_comp (φ : B →+* w340002) y _).trans ((eval_map _ _ _).symm.trans
      ((comp_aeval_apply y φ _).symm.trans ((congrArg φ this).trans (map_zero φ)))))
  rw [map_mul] at n
  have hη : ∀ j, η j ∈ Subfield.closure (Set.range η) := fun j => Subfield.subset_closure ⟨j, rfl⟩
  have hq : ∀ q, algebraMap ℚ ℂ q ∈ Subfield.closure (Set.range η) := fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _
  have i := w466702 (A := Subfield.closure (Set.range η)) (φ : B →+* w340002) (v := η) fun j =>
    isIntegral_algebraMap (x := (⟨_, hη j⟩ : Subfield.closure (Set.range η)))
  obtain ⟨x, x1, w838305, r, w575353, k⟩ := w023310 _ ((i a).mul (i b).inv)
    (mul_ne_zero (left_ne_zero_of_mul n) (inv_ne_zero (right_ne_zero_of_mul n)))
  refine ⟨x, x1, w838305, r, w575353, fun t => k _ _ (fun z w => Algebra.adjoin_le (S := (Subfield.toIntermediateField _ hq).toSubalgebra)
    (Set.image_subset_iff.2 fun j _ => hη j) w) (eval₂_mem (fun _ _ => hq _) hη) ?_⟩
  obtain ⟨H, e'⟩ := v563462 ((algebraMap w340002 B).comp (Rat.castHom w340002)) Subtype.val (Q' t) a b (g t)
  rw [mul_right_comm, ← div_eq_mul_inv]
  have z := (e' ((algebraMap w340002 ℂ).comp (φ : B →+* w340002)) η (right_ne_zero_of_mul n)).1 ((eval₂_map _ _ _ _).symm.trans
    (w847014 B φ (w844245 hP hb fun z w617143 w020316 => (eval_map _ _ _).trans
      ((e' (algebraMap B ℂ) z ((eval_map _ _ _).symm.trans_ne w020316)).2 (by
        have := w105579 t z w617143 w020316
        rw [← e, Polynomial.eval₂_map, eval_map, eval_map, show (eval fun j : R t => z j).comp (map (algebraMap B ℂ)) =
          eval₂Hom (algebraMap B ℂ) (z ∘ Subtype.val) from RingHom.ext fun G => eval_map _ _ _] at this
        exact this)))))
  exact isIntegral_trans (A := integralClosure (Algebra.adjoin ℚ (η '' R t)) ℂ) _ ⟨(Q' t).map
    ((eval₂Hom ((algebraMap w340002 ℂ).comp (φ : B →+* w340002)) (η ∘ Subtype.val)).codRestrict
      (integralClosure (Algebra.adjoin ℚ (η '' R t)) ℂ) (w466702 (φ : B →+* w340002) fun j => isIntegral_algebraMap
        (x := (⟨η j, Algebra.subset_adjoin ⟨j, j.2, rfl⟩⟩ : Algebra.adjoin ℚ (η '' R t))))), (w358612 t).map _,
    (Polynomial.eval₂_map _ _ _).trans z⟩

end w581521.Z.A
