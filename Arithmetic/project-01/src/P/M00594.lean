import P.M94713
set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section
open MvPolynomial
open Filter (hyperfilter eventually_all_finset eventually_ge_atTop)
namespace w675311.F.w502376
theorem w858464 {R : Type} [CommRing R] [IsNoetherianRing R] {J : Ideal R} [p : J.IsPrime] {x : R} (n : x ∉ J) (π : R) : ∃ j, ∀ f, x * f ∈ J ⊔ Ideal.span {π ^ j} → f ∈ J ⊔ Ideal.span {π} := by
  obtain ⟨k, h⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian R R› ⟨fun j => Submodule.comap (LinearMap.mulLeft R (π ^ j)) (J ⊔ Ideal.span {x}), monotone_nat_of_le_succ fun j g m => by
    show π ^ (j + 1) * g ∈ J ⊔ Ideal.span {x}
    rw [pow_succ', mul_assoc]
    exact Ideal.mul_mem_left _ π m⟩
  simp only [sup_comm J, Ideal.mem_span_singleton_sup]
  refine ⟨k + 1, fun f ⟨g, a, m, e⟩ => ?_⟩
  have u : π ^ k * g ∈ J ⊔ Ideal.span {x} := (h (k + 1) k.le_succ).ge (show π ^ (k + 1) * g ∈ J ⊔ Ideal.span {x} from
    Submodule.mem_sup.2 ⟨-a, J.neg_mem m, x * f, Ideal.mem_span_singleton.2 ⟨f, rfl⟩, by rw [← e]; ring⟩)
  obtain ⟨b, m', _, q, e'⟩ := Submodule.mem_sup.1 u
  obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton.1 q
  exact ⟨g', f - g' * π, (p.mem_or_mem (show x * (f - g' * π) ∈ J by
    convert J.add_mem m (J.mul_mem_left π m') using 1
    linear_combination -e - π * e')).resolve_left n, add_sub_cancel _ _⟩
theorem w290733 {R S : Type} [CommRing R] [CommRing S] (y : S →+* R) {J P : Ideal R} [q : J.IsPrime] [p : P.IsPrime] {π : S} (n : y π ∉ J) (le : J ⊔ Ideal.span {y π} ≤ P)
    (h : ∀ U, y U ∈ P → π ∣ U) {H : R} (hH : H ∉ P) (r : ℕ) (U : S) (m : H * y U ∈ J ⊔ Ideal.span {y π ^ r}) : π ^ r ∣ U := by
  induction r generalizing U with
  | zero => exact (pow_zero π).symm ▸ one_dvd U
  | succ r i =>
    obtain ⟨U, rfl⟩ := h U ((p.mem_or_mem (le (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ r.succ_ne_zero)) J m))).resolve_left hH)
    obtain ⟨a, u, _, v, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 v
    rw [pow_succ', map_mul] at e
    rw [pow_succ']
    exact mul_dvd_mul_left π (i U (Submodule.mem_sup.2 ⟨_, (q.mem_or_mem (show y π * (H * y U - y π ^ r * b) ∈ J by
      convert u using 1; linear_combination -e)).resolve_left n, _, Ideal.mem_span_singleton.2 ⟨b, rfl⟩, sub_add_cancel _ _⟩))
theorem den {A L σ : Type} [CommRing A] [Field L] (ψ : A →+* L) (h : ∀ z, ∃ a d, ψ d ≠ 0 ∧ ψ d * z = ψ a) (c : MvPolynomial σ L) : ∃ d c', ψ d ≠ 0 ∧ C (ψ d) * c = map ψ c' := by
  induction c using MvPolynomial.induction_on with
  | C z => obtain ⟨a, d, n, e⟩ := h z; exact ⟨d, C a, n, by rw [← C_mul, e, map_C]⟩
  | add p q a b =>
    obtain ⟨d, c, n, e⟩ := a
    obtain ⟨d', c', n', e'⟩ := b
    exact ⟨d * d', C d' * c + C d * c', by rw [map_mul]; exact mul_ne_zero n n', by simp only [map_add, map_mul, map_C, ← e, ← e']; ring⟩
  | mul_X p i a => exact a.imp fun d ⟨c, n, e⟩ => ⟨c * X i, n, by rw [map_mul, map_X, ← e, mul_assoc]⟩
theorem w664113 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} (i : Irreducible π) : ∃ (L : Type) (_ : Field L) (ψ : (ℕ → O) →+* L),
    (∀ a, ψ a = 0 ↔ ∀ j, ∀ᶠ t in hyperfilter ℕ, π ^ j ∣ a t) ∧ ∀ z, ∃ a d, ψ d ≠ 0 ∧ ψ d * z = ψ a := by
  let q : Ideal (ℕ → O) :=
    { carrier := {a | ∀ j, ∀ᶠ t in hyperfilter ℕ, π ^ j ∣ a t}
      add_mem' := fun a b j => ((a j).and (b j)).mono fun _ h => h.1.add h.2
      zero_mem' := fun _ => .of_forall fun _ => dvd_zero _
      smul_mem' := fun c _ a j => (a j).mono fun t h => h.mul_left (c t) }
  have _i : q.IsPrime := ⟨(Ideal.ne_top_iff_one q).2 fun h => (h 1).exists.elim fun _ u => i.not_isUnit (isUnit_of_dvd_one (pow_one π ▸ u)), fun {a b} h => or_iff_not_imp_left.2 fun n j => by
    obtain ⟨r, u⟩ := not_forall.1 n
    filter_upwards [h (r + j), Ultrafilter.eventually_not.2 u] with t v w
    exact (mul_dvd_mul_iff_left (pow_ne_zero r i.ne_zero)).1 ((pow_add π r j ▸ v).trans (mul_dvd_mul_right ((ValuationRing.dvd_total _ _).resolve_left w) _))⟩
  refine ⟨q.ResidueField, inferInstance, algebraMap _ _, fun a => Ideal.algebraMap_residueField_eq_zero, fun z => ?_⟩
  obtain ⟨a, d, m, rfl⟩ := IsFractionRing.div_surjective ((ℕ → O) ⧸ q) z
  have n := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := q.ResidueField) m
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  exact ⟨a, d, n, mul_div_cancel₀ _ n⟩
theorem v044035 {N : ℕ} {O s : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} (i : Irreducible π) (y : s → Fin N) {J P : Ideal (v288669 N O)} [J.IsPrime] [p : P.IsPrime]
    (n : C π ∉ J) (le : J ⊔ Ideal.span {C π} ≤ P) {l : Fin N} (hl : X l ∉ P) (h : ∀ U, rename y U ∈ P → C π ∣ U)
    (al : ∀ (L : Type) [Field L] (φ : O →+* L), Function.Injective φ → ∀ F : v288669 N L, ∃ e, X l ^ e * F ∈ J.map (map φ) ∨ ∃ u ≠ 0, ∃ c, X l ^ e * (rename y u - F * c) ∈ J.map (map φ)) (m : ℕ) :
    ∃ j₀, ∀ (f h : v288669 N O) (j : ℕ), f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀ := by
  by_contra! c
  choose f g j f1 f2 g1 g2 lt using c
  obtain ⟨L, _, ψ, z, fr⟩ := w664113 i
  have nz : ∀ d, ψ d ≠ 0 → ∃ r, ∀ᶠ t in hyperfilter ℕ, ¬ π ^ r ∣ d t := fun d u => (not_forall.1 (mt (z d).2 u)).imp fun r => Ultrafilter.eventually_not.2
  obtain ⟨F, hF⟩ : ∃ F : v288669 N (ℕ → O), ∀ t, map (Pi.evalRingHom (fun _ => O) t) F = f t := ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun t => (f t).coeff α, fun t => by
    simp only [map_sum, map_monomial]
    exact ((f t).as_sum.trans (Finset.sum_subset (fun α u => Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans
      (by_contra fun v => mem_support_iff.1 u ((f1 t).coeff_eq_zero v)), Finset.subset_univ _⟩) fun α _ u => by rw [notMem_support_iff.1 u, map_zero])).symm⟩
  have w807418 : ∀ W : v288669 N (ℕ → O), map ψ W ∈ J.map (map (ψ.comp (Pi.constRingHom ℕ O))) → ∃ d, ψ d ≠ 0 ∧ ∀ r, ∀ᶠ t in hyperfilter ℕ, C (d t) * map (Pi.evalRingHom (fun _ => O) t) W ∈ J ⊔ Ideal.span {C π ^ r} := fun W u => by
    obtain ⟨d, V, d0, v, e⟩ := Submodule.span_induction (p := fun w _ => ∃ d V, ψ d ≠ 0 ∧ (∀ t, map (Pi.evalRingHom (fun _ => O) t) V ∈ J) ∧ C (ψ d) * w = map ψ V)
      (by rintro _ ⟨a, u, rfl⟩; exact ⟨1, map (Pi.constRingHom ℕ O) a, by simp, fun t => by rw [MvPolynomial.map_map]; exact (MvPolynomial.map_id a).symm ▸ u, by simp [MvPolynomial.map_map]⟩)
      ⟨1, 0, by simp, by simp, by simp⟩
      (fun _ _ _ _ ⟨d, V, a, b, e⟩ ⟨d', V', a', b', e'⟩ => ⟨d * d', C d' * V + C d * V', by rw [map_mul]; exact mul_ne_zero a a',
        fun t => by rw [map_add, map_mul, map_mul]; exact J.add_mem (J.mul_mem_left _ (b t)) (J.mul_mem_left _ (b' t)), by simp only [map_add, map_mul, map_C, ← e, ← e']; ring⟩)
      (fun c _ _ ⟨d, V, a, b, e⟩ => (den ψ fr c).elim fun d' ⟨c', a', e'⟩ => ⟨d' * d, c' * V, by rw [map_mul]; exact mul_ne_zero a' a,
        fun t => by rw [map_mul]; exact J.mul_mem_left _ (b t), by simp only [map_mul, smul_eq_mul, ← e, ← e']; ring⟩) u
    refine ⟨d, d0, fun r => ((eventually_all_finset (C d * W - V).support).2 fun α _ => (z ((C d * W - V).coeff α)).1 (by
      rw [← coeff_map, map_sub, map_mul, map_C, e, sub_self]; rfl) r).mono fun t w => Submodule.mem_sup.2 ⟨_, v t, map (Pi.evalRingHom (fun _ => O) t) (C d * W - V), ?_, by simp⟩⟩
    rw [Ideal.mem_span_singleton, ← C_pow, C_dvd_iff_dvd_coeff]
    exact fun α => by rw [coeff_map]; exact (em _).elim (w α) fun u => by rw [notMem_support_iff.1 u]; exact dvd_zero _
  have w379932 : ∀ e, X l ^ e ∉ P := fun e u => hl (p.mem_of_pow_mem e u)
  obtain ⟨e, u | ⟨u, u0, c, v⟩⟩ := al L (ψ.comp (Pi.constRingHom ℕ O)) ((injective_iff_map_eq_zero _).2 fun a u => by_contra fun a0 =>
    (FiniteMultiplicity.of_not_isUnit i.not_isUnit a0).elim fun r v => ((z _).1 u (r + 1)).exists.elim fun _ => v) (map ψ F)
  · obtain ⟨d, d0, hd⟩ := w807418 (X l ^ e * F) (by rwa [map_mul, map_pow, map_X])
    obtain ⟨r, hr⟩ := nz d d0
    obtain ⟨k, hk⟩ := w858464 (J := J) (x := C π ^ r * X l ^ e) (fun u => (‹J.IsPrime›.mem_or_mem u).elim (fun u => n (‹J.IsPrime›.mem_of_pow_mem r u)) fun u => w379932 e (le (Ideal.mem_sup_left u))) (C π)
    obtain ⟨t, a, b⟩ := (hr.and (hd k)).exists
    obtain ⟨w, q⟩ := (ValuationRing.dvd_total _ _).resolve_left a
    refine f2 t (hk _ ?_)
    convert Ideal.mul_mem_left _ (C w) b using 1
    rw [← C_pow, q, C_mul, map_mul, map_pow, map_X, hF]
    ring
  obtain ⟨d₁, U, d1, e1⟩ := den ψ fr u
  obtain ⟨d₂, V, d2, e2⟩ := den ψ fr c
  obtain ⟨d, d0, hd⟩ := w807418 (X l ^ e * (C d₂ * rename y U - C d₁ * V * F)) (by
    convert Ideal.mul_mem_left _ (C (ψ d₁) * C (ψ d₂)) v using 1
    simp only [map_mul, map_sub, map_pow, map_X, map_C, map_rename, ← e1, ← e2, rename_C]
    ring)
  obtain ⟨α, hα⟩ := ne_zero_iff.1 (e1 ▸ mul_ne_zero (C_ne_zero.2 d1) u0 : map ψ U ≠ 0)
  obtain ⟨r, hr⟩ := nz (d * d₂ * U.coeff α) (by rw [map_mul, map_mul, ← coeff_map]; exact mul_ne_zero (mul_ne_zero d0 d2) hα)
  obtain ⟨t, a, b, w⟩ := (hr.and ((hd r).and ((eventually_ge_atTop r).filter_mono Nat.hyperfilter_le_atTop))).exists
  have rc : (rename y).toRingHom (C π) = (C π : v288669 N O) := rename_C y π
  have k := w290733 (rename y).toRingHom (J := J) (P := P) (π := C π) (by rwa [rc]) (by rwa [rc]) h (H := g t * X l ^ e) (fun u => (p.mem_or_mem u).elim (g1 t) (w379932 e)) r
    (C (d t * d₂ t) * map (Pi.evalRingHom (fun _ => O) t) U) (by
      rw [rc]
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ (g t) b) (Ideal.mul_mem_left _ (C (d t) * X l ^ e * C (d₁ t) * map (Pi.evalRingHom (fun _ => O) t) V)
        (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (w.trans (lt t).le))) J (g2 t))) using 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_pow, map_X, map_C, map_rename, rename_C, hF, Pi.evalRingHom_apply]
      ring)
  rw [← C_pow, C_dvd_iff_dvd_coeff] at k
  have w475049 := k α
  rw [coeff_C_mul, coeff_map] at w475049
  exact a w475049
theorem v784864 (w015032 : w341306.w752521) {N c : ℕ} {L : Type} [Field L] [CharZero L] (G : Fin c → v288669 N L) (κ : Fin c → Fin N) (Q : Ideal (v288669 N L)) [Q.IsPrime] (hG : ∀ j, G j ∈ Q) (w544947 : v015178 G id κ ∉ Q)
    (F : v288669 N L) : F ∈ Q ∨ ∃ u ≠ (0 : MvPolynomial {i // i ∉ Set.range κ} L), ∃ c, rename Subtype.val u - F * c ∈ Q := by
  refine or_iff_not_imp_left.2 fun n => by_contra fun z => ?_
  let β := IsScalarTower.toAlgHom L (v288669 N L) Q.ResidueField
  have w277002 : ∀ p, β p = 0 ↔ p ∈ Q := fun p => Ideal.algebraMap_residueField_eq_zero
  have ch : ∀ (D : Derivation L Q.ResidueField Q.ResidueField) p, D (β p) = ∑ i, β (pderiv i p) * D (β (X i)) := fun D p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]; exact (congrArg D (β.commutes a)).trans (D.map_algebraMap a)
    | add p q a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
    | mul_X p j a => simp only [map_mul, Derivation.leibniz, a, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, apply_ite β, map_one, map_zero, mul_assoc,
        ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have dt : (Matrix.of fun i j => β (pderiv (κ j) (G i))).det ≠ 0 := fun e => w544947 ((w277002 _).1 ((β.toRingHom.map_det _).trans e))
  have w492569 : Function.Injective κ := fun a b e => by_contra fun u => dt (Matrix.det_zero_of_column_eq u fun k => by rw [Matrix.of_apply, Matrix.of_apply, e])
  have a1 := ((w015032 L Q.ResidueField).1 (Set.range fun i : {i // i ∉ Set.range κ} => β (X i)) (β F)).2 fun D h => by
    have h1 : ∀ i ∉ Set.range κ, D (β (X i)) = 0 := fun i u => h _ ⟨⟨i, u⟩, rfl⟩
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero dt (v := fun j => D (β (X (κ j)))) (_root_.funext fun i => (Fintype.sum_of_injective κ w492569 _ (fun a => β (pderiv a (G i)) * D (β (X a)))
      (fun a u => by rw [h1 a u, mul_zero]) fun _ => rfl).trans ((ch D _).symm.trans (by rw [(w277002 _).2 (hG i), map_zero]; rfl)))
    rw [ch]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((em _).elim (fun ⟨j, e⟩ => e ▸ congrFun h2 j) (h1 i))
  have ev : ∀ u : MvPolynomial {i // i ∉ Set.range κ} L, aeval (fun i : {i // i ∉ Set.range κ} => β (X i)) u = β (rename Subtype.val u) := fun u =>
    DFunLike.congr_fun (algHom_ext fun i => by simp : aeval (fun i : {i // i ∉ Set.range κ} => β (X i)) = β.comp (rename Subtype.val)) u
  have hi : AlgebraicIndependent L fun i : {i // i ∉ Set.range κ} => β (X i) := algebraicIndependent_iff.2 fun u e => by_contra fun u0 =>
    z ⟨u, u0, 0, by rw [mul_zero, sub_zero, ← w277002, ← ev, e]⟩
  obtain ⟨q, q0, e⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 a1).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (mt (w277002 F).1 n))
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective hi.aevalEquiv.toRingHom hi.aevalEquiv.surjective q
  refine z ⟨q.coeff 0, fun u => q0 (by rw [Polynomial.coeff_map, u, map_zero]), -q.divX.eval₂ (rename Subtype.val).toRingHom F, (w277002 _).1 ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap _ Q.ResidueField).comp hi.aevalEquiv.toRingHom = β.toRingHom.comp (rename Subtype.val).toRingHom from
    RingHom.ext fun u => (hi.algebraMap_aevalEquiv u).trans (ev u)] at e
  have e2 := (Polynomial.hom_eval₂ q _ β.toRingHom F).trans e
  rw [← q.X_mul_divX_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at e2
  rw [mul_neg, sub_neg_eq_add, add_comm]
  exact e2
theorem flat {N : ℕ} {K L : Type} [Field K] [Field L] (φ : K →+* L) (I : Ideal (v288669 N K)) {p : v288669 N K} (h : map φ p ∈ I.map (map φ)) : p ∈ I := by
  let _i := φ.toAlgebra
  let _i : Algebra (v288669 N K) (v288669 N L) := MvPolynomial.algebraMvPolynomial
  have _i : Module.FaithfullyFlat (v288669 N K) (v288669 N L) := .of_linearEquiv _ _ (Algebra.IsPushout.equiv K (v288669 N K) L (v288669 N L)).symm.toLinearEquiv
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat (B := v288669 N L) I).le h
theorem w445489 {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] (φ : A →+* B) (G : J → v288669 N A) (ι : Fin c → J) (κ : Fin c → Fin N) : v015178 (fun j => map φ (G (ι j))) id κ = map φ (v015178 G ι κ) :=
  ((RingHom.map_det (map φ) _).trans (congrArg Matrix.det (Matrix.ext fun _ _ => pderiv_map.symm))).symm
end w675311.F.w502376
