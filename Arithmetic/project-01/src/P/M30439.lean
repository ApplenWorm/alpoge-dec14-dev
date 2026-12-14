import P.M28617
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w740347.w821864.M
open MvPolynomial IsLocalRing w740347.w196953.M
open Filter hiding map map_map map_injective
open scoped Polynomial
variable {k K K' σ : Type} [Field k] [Field K] [Field K'] [Algebra k K] {p : ℕ} {O : ValuationSubring K} {z : σ → K} {a : K}

variable (k) in
def w568829 (z : σ → K) : MvPolynomial σ k →+* K := eval₂Hom (algebraMap k K) z
@[simp] theorem w798877 (z : σ → K) (c : k) : w568829 k z (C c) = algebraMap k K c := eval₂Hom_C _ _ c
@[simp] theorem w721031 (z : σ → K) (i : σ) : w568829 k z (X i) = z i := eval₂Hom_X' _ _ i
theorem w678771 (h : AlgebraicIndependent k z) {d : MvPolynomial σ k} (n : d ≠ 0) : w568829 k z d ≠ 0 := fun c => n (h (c.trans (map_zero _).symm))
def w156232 (α : K →+* K') (O : ValuationSubring K') : O.comap α →+* O := (α.comp (O.comap α).subtype).codRestrict O fun x => x.2
instance (α : K →+* K') (O : ValuationSubring K') : IsLocalHom (w156232 α O) := ⟨fun x h => by_contra fun n =>
  (O.valuation_lt_one_iff (w156232 α O x)).2 ((w075560 α O).1 (((O.comap α).valuation_lt_one_iff x).1 n)) h⟩
theorem w384715 {V : ValuationSubring k} {P : MvPolynomial σ k} (h : ∀ β, P.coeff β ∈ V) : ∃ t, map V.subtype t = P :=
  mem_range_map_iff_coeffs_subset.2 fun c m => let ⟨β, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨c, e ▸ h β⟩, rfl⟩
theorem w285731 {ι : Type} {s : Finset ι} {x m : ι → K} {γ : O.ValueGroup} (hm : ∀ j, m j ∈ O) (h : ∀ j, O.valuation (x j) ≤ γ) :
    O.valuation (∑ j ∈ s, x j * m j) ≤ γ := O.valuation.map_sum_le fun j _ => by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm j))).trans (h j)
theorem up (hz : ∀ i, z i ∈ O) {P : MvPolynomial σ k} {γ : O.ValueGroup} (h : ∀ β, O.valuation (algebraMap k K (P.coeff β)) ≤ γ) :
    O.valuation (w568829 k z P) ≤ γ := by
  rw [w568829, coe_eval₂Hom, eval₂_eq]
  exact w285731 (fun β => prod_mem fun i _ => pow_mem (hz i) _) h
theorem w382937 {ι : Type} [Finite ι] (O : ValuationSubring K) (s : ι → MvPolynomial σ k) (i : ι) : ∃ j γ, ∀ i β,
    O.valuation (algebraMap k K ((s i).coeff β)) ≤ O.valuation (algebraMap k K ((s j).coeff γ)) := by
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := Set.exists_max_image (Set.range fun x : ι × (σ →₀ ℕ) => (s x.1).coeff x.2)
    (fun c => O.valuation (algebraMap k K c)) (((Set.finite_iUnion fun i => (s i).coeffs.finite_toSet).insert 0).subset (by
      rintro _ ⟨x, rfl⟩
      exact or_iff_not_imp_left.2 fun n => Set.mem_iUnion.2 ⟨x.1, coeff_mem_coeffs _ n⟩)) ⟨_, (i, 0), rfl⟩
  exact ⟨x.1, x.2, fun i β => h _ ⟨(i, β), rfl⟩⟩
theorem v171196 {c c' : k} (n : c' ≠ 0) :
    O.valuation (algebraMap k K c) ≤ O.valuation (algebraMap k K c') ↔ c'⁻¹ * c ∈ O.comap (algebraMap k K) := by
  rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀,
    inv_mul_le_one₀ (zero_lt_iff.2 (by simpa using n))]
variable (k) in
def v692636 (O : ValuationSubring K) (z : σ → K) {ι : Type} [Fintype ι] (m : ι → K) : Prop := ∀ (s : ι → MvPolynomial σ k) i β,
  O.valuation (algebraMap k K ((s i).coeff β)) ≤ O.valuation (∑ j, w568829 k z (s j) * m j)
theorem w225675 {ι : Type} [Fintype ι] {m : ι → K} (h : ∀ s : ι → MvPolynomial σ (O.comap (algebraMap k K)),
    O.valuation (∑ j, w568829 k z (map (ValuationSubring.subtype _) (s j)) * m j) < 1 → ∀ j, map (residue _) (s j) = 0) : v692636 k O z m := fun s i β => by
  obtain ⟨j, γ, b⟩ := w382937 O s i
  refine (b i β).trans ?_
  by_cases n : (s j).coeff γ = 0
  · simp [n]
  choose t e using fun l => w384715 (V := O.comap (algebraMap k K)) (P := C ((s j).coeff γ)⁻¹ * s l) fun β => by
    rw [coeff_C_mul]; exact (v171196 n).1 (b l β)
  have o : (t j).coeff γ = 1 := Subtype.ext ((coeff_map (ValuationSubring.subtype _) (t j) γ).symm.trans (by
    rw [e j, coeff_C_mul]; exact inv_mul_cancel₀ n))
  have := not_lt.1 (mt (h t) fun c => one_ne_zero (α := ResidueField (O.comap (algebraMap k K))) (by
    rw [← map_one (residue _), ← o, ← coeff_map, c j]; rfl))
  simp only [e, map_mul, mul_assoc, ← Finset.mul_sum, w798877, map_inv₀] at this
  rwa [one_le_inv_mul₀ (zero_lt_iff.2 (by simpa using n))] at this
theorem w504582 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P : MvPolynomial (Option σ) A) :
    optionEquivLeft B σ (map f P) = (optionEquivLeft A σ P).map (map f) :=
  RingHom.congr_fun (ringHom_ext (f := (optionEquivLeft B σ).toRingHom.comp (map f))
    (g := (Polynomial.mapRingHom (map f)).comp (optionEquivLeft A σ).toRingHom) (fun c => by simp [optionEquivLeft_C]) fun o => by
      cases o <;> simp [optionEquivLeft_X_some, optionEquivLeft_X_none]) P
theorem v040221 {V : ValuationSubring k} (e : V = O.comap (algebraMap k K)) {t : MvPolynomial (Option σ) V} (m : (optionEquivLeft V σ t).Monic)
    (h : ∀ t' : MvPolynomial (Option σ) O, map O.subtype t' = map (algebraMap k K) (map V.subtype t) → Irreducible (map (residue O) t')) :
    Irreducible ((optionEquivLeft V σ t).map (map (residue V))) := by
  subst e
  have j := h (map (w156232 _ O) t) (by rw [map_map, map_map]; rfl)
  refine (m.map _).irreducible_of_irreducible_map (map (ResidueField.map (w156232 _ O))) _ ?_
  rwa [← w504582, ← w504582, map_map, ResidueField.map_comp_residue, MulEquiv.irreducible_iff, ← map_map]
theorem w973388 (V : ValuationSubring k) (l : V.valuation p < 1) (q : p.Prime) (h : AlgebraicIndependent k z) :
    ∃ O, w413139 p O z ∧ O.comap (algebraMap k K) = V := by
  have := Fact.mk q
  have : CharP (ResidueField V) p := by
    rw [CharP.charP_iff_prime_eq_zero q, ← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]
    exact l
  let I := RingHom.ker (map (σ := σ) (residue V))
  have : I.IsPrime := RingHom.ker_isPrime _
  let φ := (w568829 k z).comp (map V.subtype)
  have u : ∀ y : I.primeCompl, IsUnit (φ y) := fun y => Ne.isUnit (w678771 h fun e => y.2
    (map_injective V.subtype Subtype.val_injective (e.trans (map_zero _).symm) ▸ I.zero_mem))
  obtain ⟨O, m, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime I) u)
  have e : ∀ P, O.valuation (φ P) < 1 ↔ map (residue V) P = 0 := fun P => by
    rw [← RingHom.mem_ker, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime I) I,
      ← IsLocalization.lift_eq (S := Localization.AtPrime I) u]
    exact (O.valuation_lt_one_iff ⟨_, m _⟩).symm.trans (isUnit_map_iff (RingHom.codRestrict _ O.toSubring m) _).not
  have m' : ∀ P, φ P ∈ O := fun P => IsLocalization.lift_eq (S := Localization.AtPrime I) u P ▸ m _
  have c : ∀ b : V, φ (C b) = algebraMap k K b := fun b => by simp [φ]
  have x : ∀ i, φ (X i) = z i := fun i => by simp [φ]
  refine ⟨O, ⟨q, map_natCast φ p ▸ (e _).2 (by rw [map_natCast, ← map_natCast C, CharP.cast_eq_zero, map_zero]), fun i => x i ▸ m' _,
    fun P g => ?_⟩, ValuationSubring.ext _ _ fun a => ⟨fun g => by_contra fun n => ?_, fun g => (c ⟨a, g⟩ ▸ m' (C ⟨a, g⟩) : algebraMap k K a ∈ O)⟩⟩
  · rw [← w652441 (f := φ.comp (map (Int.castRingHom V))) fun i => by simp [x], RingHom.comp_apply, e, map_map] at g
    rw [← map_natCast C, C_dvd_iff_dvd_coeff]
    exact fun β => (CharP.intCast_eq_zero_iff (ResidueField V) p _).1 (by simpa [coeff_map] using congrArg (·.coeff β) g)
  · have := (e (C ⟨a⁻¹, (V.mem_or_inv_mem a).resolve_left n⟩)).2 (by
      rw [map_C, (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2 (V.mem_nonunits_iff.1 (V.mem_nonunits_iff_or.2 (.inr
        (by rwa [inv_inv]))))), map_zero])
    rw [c, ← w075560, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv, inv_eq_zero] at this
    exact this.elim (fun e => n (e ▸ zero_mem V)) fun e => e g
theorem w395834 (hz : IsTranscendenceBasis ℤ z) {R ι S : Type} [CommRing R] [Fintype ι] (ψ : R →+* K) {A : S → ι → R} {x : ι → R}
    (h : x ∈ Submodule.span R (Set.range A)) : ∀ᶠ p in atTop, ∀ O, w413139 p O z → ∀ y γ, (∀ b, O.valuation (ψ (y ⬝ᵥ A b)) ≤ γ) →
      O.valuation (ψ (y ⬝ᵥ x)) ≤ γ := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨b, rfl⟩ := h; exact .of_forall fun _ _ _ _ _ h => h b
  | zero => exact .of_forall fun _ _ _ _ _ _ => by simp
  | add _ _ _ _ a b =>
    refine (a.and b).mono fun _ h O g y γ l => ?_
    rw [dotProduct_add, map_add]; exact O.valuation.map_add_le (h.1 O g y γ l) (h.2 O g y γ l)
  | smul c _ _ a =>
    refine (a.and (v509008 hz (ψ c))).mono fun _ h O g y γ l => ?_
    rw [dotProduct_smul, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.2 O g))).trans (h.1 O g y γ l)
theorem w370779 (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : ∃ (_ : Algebra k (AlgebraicClosure ℚ))
    (V : ℕ → ValuationSubring (AlgebraicClosure ℚ)), Normal k (AlgebraicClosure ℚ) ∧ Algebra.IsAlgebraic ℤ k ∧
      ∀ p : ℕ, p.Prime → (V p).valuation p < 1 := by
  let := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : IsScalarTower ℚ k (AlgebraicClosure ℚ) := .of_algebraMap_eq' (Subsingleton.elim _ _)
  choose! V hV using fun (p : ℕ) (q : p.Prime) => w673033 (K := AlgebraicClosure ℚ) (z := Empty.elim)
    (algebraicIndependent_empty_type_iff.2 Int.cast_injective) q
  exact ⟨_, V, .tower_top_of_normal ℚ k _, (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance, fun p q => (hV p q).lt⟩
theorem w399324 {R ι S : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι] {A : S → ι → R} (h : ∀ r : ι → R, (∀ s, r ⬝ᵥ A s = 0) → r = 0) (j : ι) :
    ∃ δ ≠ 0, Pi.single j δ ∈ Submodule.span R (Set.range A) := by
  classical
  let L := (Algebra.linearMap R (FractionRing R)).compLeft ι
  have i := IsFractionRing.injective R (FractionRing R)
  obtain ⟨δ, m⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) (FractionRing R) (L '' Set.range A) (Pi.single j 1)
    (by_contra fun c => by
      obtain ⟨φ, n, e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
      obtain ⟨b, l⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) fun i => φ (Pi.single i 1)
      choose r l using l
      have := l j
      rw [h r fun s => i (by
        have := (Submodule.mem_bot _).1 (e.le ⟨_, Submodule.subset_span ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩)
        rw [pi_eq_sum_univ' (L (A s)), map_sum] at this
        simp only [dotProduct, map_sum, map_mul, l, smul_mul_assoc, ← Finset.smul_sum, map_zero]
        exact smul_eq_zero_of_right _ ((Finset.sum_congr rfl fun x _ => (mul_comm _ _).trans (φ.map_smul _ _).symm).trans this))] at this
      exact smul_ne_zero (nonZeroDivisors.coe_ne_zero b) n (this.symm.trans (map_zero _)))
  rw [Submodule.span_image] at m
  obtain ⟨x, m, e⟩ := m
  obtain rfl : x = Pi.single j δ.1 := funext fun k => i ((congrFun e k).trans (by
    by_cases c : k = j <;> simp [c, Submonoid.smul_def, Algebra.smul_def]))
  exact ⟨δ, nonZeroDivisors.coe_ne_zero δ, m⟩
theorem w947314 (hz : IsTranscendenceBasis k z) (a : K) : ∃ f : (MvPolynomial σ k)[X], f ≠ 0 ∧ f.eval₂ (w568829 k z) a = 0 := by
  obtain ⟨g, n, e⟩ := hz.isAlgebraic.1 a
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective hz.1.aevalEquiv.toRingHom hz.1.aevalEquiv.surjective g
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at e
  exact ⟨f, fun c => n (by rw [c, Polynomial.map_zero]),
    (congrArg (f.eval₂ · a) (RingHom.ext fun x => (hz.1.algebraMap_aevalEquiv x).symm)).trans e⟩
variable [CharZero k] [Algebra.IsAlgebraic ℤ k]
omit [Algebra k K] in
theorem w993765 {y : σ → O} (h : w413139 p O fun i => (y i : K)) (V : ValuationSubring k) [Algebra (ResidueField V) (ResidueField O)] :
    AlgebraicIndependent (ResidueField V) (residue O ∘ y) := by
  have := h.w532367
  have := ((algebraMap (ResidueField V) (ResidueField O)).charP_iff_charP p).2 h.w532367
  have := Fact.mk h.pr
  let := ZMod.algebra (ResidueField O) p
  let := ZMod.algebra (ResidueField V) p
  have : IsScalarTower (ZMod p) (ResidueField V) (ResidueField O) := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField V) := ⟨fun a => by
    obtain ⟨c, rfl⟩ := residue_surjective a
    obtain ⟨f, n, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (c : k)
    have e' : Polynomial.aeval c f.primPart = 0 := Subtype.ext
      ((Polynomial.aeval_algHom_apply V.subtype.toIntAlgHom c _).symm.trans (Polynomial.aeval_primPart_eq_zero n e))
    refine ⟨f.primPart.map (algebraMap ℤ _), fun w => (Nat.prime_iff_prime_int.1 h.pr).not_isUnit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        ((Polynomial.coeff_map _ i).symm.trans (congrArg (·.coeff i) w)))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.ext_int (RingHom.comp _ _) ((residue V).comp (algebraMap ℤ V)),
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, e', map_zero]⟩
  exact (w390991.2 fun P c => h.dvd P ((w768150 y).1 c)).extendScalars _
theorem v233583 (h : w413139 p O z) (ha : a ∈ O) {χ : (MvPolynomial σ (O.comap (algebraMap k K)))[X]} (m : χ.Monic)
    (i : Irreducible (χ.map (map (residue _)))) (e : χ.eval₂ ((w568829 k z).comp (map (ValuationSubring.subtype _))) a = 0) {n : ℕ}
    (d : χ.degree = n) : v692636 k O z fun j : Fin n => a ^ (j : ℕ) := w225675 fun s c => by
  lift z to σ → O using h.mem
  lift a to O using ha
  let := (ResidueField.map (w156232 (algebraMap k K) O)).toAlgebra
  let φ := eval₂Hom (w156232 (algebraMap k K) O) z
  have e1 : O.subtype.comp φ = (w568829 k fun i => (z i : K)).comp (map (ValuationSubring.subtype _)) :=
    ringHom_ext (fun c => by simp [φ]; rfl) fun i => by simp [φ]
  have e2 : (w568829 _ (residue O ∘ z)).comp (map (residue _)) = (residue O).comp φ :=
    ringHom_ext (fun c => by simp [φ, RingHom.algebraMap_toAlgebra]) fun i => by simp [φ]
  have r : ∀ f : (MvPolynomial σ (O.comap (algebraMap k K)))[X], O.valuation (f.eval₂ (O.subtype.comp φ) a) < 1 →
      (f.map (map (residue _))).eval₂ (w568829 _ (residue O ∘ z)) (residue O a) = 0 := fun f l => by
    rwa [Polynomial.eval₂_map, e2, ← Polynomial.hom_eval₂, residue_eq_zero_iff, O.valuation_lt_one_iff,
      show ((f.eval₂ φ a : O) : K) = _ from Polynomial.hom_eval₂ f _ O.subtype a]
  refine low (φ := w568829 _ (residue O ∘ z)) (w993765 h _) (m.map _) i (r χ (by rw [e1, e]; simp)) ((m.degree_map _).trans d)
    (r := fun j => map _ (s j)) ?_
  have := r (∑ j, Polynomial.C (s j) * Polynomial.X ^ (j : ℕ)) (by rw [e1]; simpa [Polynomial.eval₂_finsetSum] using c)
  simpa [Polynomial.map_sum, Polynomial.eval₂_finsetSum] using this
theorem w290733 (h : w413139 p O z) (P : MvPolynomial σ k) (β) : O.valuation (algebraMap k K (P.coeff β)) ≤ O.valuation (w568829 k z P) := by
  simpa using v233583 (n := 1) h O.zero_mem Polynomial.monic_X (by rw [Polynomial.map_X]; exact Polynomial.irreducible_X)
    (Polynomial.eval₂_X _ _) Polynomial.degree_X (fun _ => P) 0 β
theorem w755921 {O' : ValuationSubring K} (h : w413139 p O z) (h' : w413139 p O' z) (e : O.comap (algebraMap k K) = O'.comap (algebraMap k K))
    {ι : Type} [Fintype ι] {m : ι → K} (c : v692636 k O z m) (hm : ∀ j, m j ∈ O') {d : MvPolynomial σ k} (n : w568829 k z d ≠ 0)
    {s : ι → MvPolynomial σ k} (r : a * w568829 k z d = ∑ j, w568829 k z (s j) * m j) (ha : a ∈ O) : a ∈ O' := by
  obtain ⟨-, β, b⟩ := w382937 O (fun _ : Unit => d) ()
  have b' := up h.mem (b ())
  have n' : d.coeff β ≠ 0 := fun w => n (by simpa [w] using b')
  have := (w285731 (s := Finset.univ) hm fun j => up h'.mem fun γ => (v171196 n').2 (e ▸ (v171196 n').1 ((c s j γ).trans (by
    rw [← r, map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans b')))).trans (w290733 h' d β)
  rwa [← r, map_mul, mul_le_iff_le_one_left (zero_lt_iff.2 (by simpa using n)), O'.valuation_le_one_iff] at this
variable (k) in
structure w879198 (K : Type) [Field K] [Algebra k K] : Prop where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
theorem w762808 : w879198 k k := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => IntermediateField.mem_bot.2 ⟨a, rfl⟩⟩
variable {Q : Type} [Field Q] [Algebra k Q] (V : ℕ → ValuationSubring Q)
def w759576 : Prop := ∀ (σ : Type) [Finite σ] (P : MvPolynomial σ Q), Irreducible P →
  ∀ᶠ p in atTop, p.Prime → ∀ t : MvPolynomial σ (V p), map (V p).subtype t = P → Irreducible (map (residue _) t)
variable (k) in
def w239167 (p : ℕ) (O : ValuationSubring K) (z : σ → K) : Prop := w413139 p O z ∧ O.comap (algebraMap k K) = (V p).comap (algebraMap k Q)
variable (k) in
def w371044 (K : Type) [Field K] [Algebra k K] (p : ℕ) : ValuationSubring K := Classical.epsilon fun O => w239167 k V p O ((↑) : v381367 K → K)
theorem v042171 : IsTranscendenceBasis ℤ z ↔ IsTranscendenceBasis k z := Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ k
variable {V} [Normal k Q] [CharZero K] (r : w879198 k K)
include r
theorem w124146 : Finite (v381367 K) ∧ IsTranscendenceBasis ℤ ((↑) : v381367 K → K) := by
  have := IntermediateField.fg_top_iff.1 r.fg
  obtain ⟨s, h⟩ := exists_finset_isTranscendenceBasis k K
  exact Classical.epsilon_spec (p := fun t : Set K => t.Finite ∧ IsTranscendenceBasis ℤ ((↑) : t → K)) ⟨s, s.finite_toSet, v042171.2 h⟩
theorem w320304 (q : p.Prime) (l : (V p).valuation p < 1) : w239167 k V p (w371044 k V K p) ((↑) : v381367 K → K) :=
  Classical.epsilon_spec (w973388 _ ((w075560 _ _).2 (by rwa [map_natCast])) q (v042171.1 (w124146 r).2).1)
variable (Q)
theorem w698778 (hz : AlgebraicIndependent k z) {χ : (MvPolynomial σ k)[X]} (m : χ.Monic) (e : χ.eval₂ (w568829 k z) a = 0)
    (l : ∀ g : K[X], g.Monic → (∀ i, g.coeff i ∈ Subfield.closure (Set.range (w568829 k z))) → g.eval a = 0 → χ.natDegree ≤ g.natDegree) :
    Irreducible (χ.map (map (algebraMap k Q))) := by
  let Ω := AlgebraicClosure K
  let := (IsAlgClosed.lift : Q →ₐ[k] Ω).toRingHom.toAlgebra
  have : IsScalarTower k Q Ω := .of_algebraMap_eq fun c => ((IsAlgClosed.lift : Q →ₐ[k] Ω).commutes c).symm
  have w342685 : Algebra.IsAlgebraic k Q := inferInstance
  have w662402 := (hz.map' (f := IsScalarTower.toAlgHom k K Ω) (algebraMap K Ω).injective).extendScalars Q
  let φ := eval₂Hom (algebraMap Q Ω) (algebraMap K Ω ∘ z)
  let := φ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ Q) Ω).2 w662402
  have e' : Polynomial.aeval (algebraMap K Ω a) (χ.map (map (algebraMap k Q))) = 0 := by
    have : φ.comp (map (algebraMap k Q)) = (algebraMap K Ω).comp (w568829 k z) :=
      ringHom_ext (fun c => by simp [φ, ← IsScalarTower.algebraMap_apply]) fun i => by simp [φ]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, this, ← Polynomial.hom_eval₂, e, map_zero]
  have t : IsIntegral (MvPolynomial σ Q) (algebraMap K Ω a) := ⟨_, m.map _, e'⟩
  have m' := minpoly.monic t
  have e₀ := minpoly.aeval (MvPolynomial σ Q) (algebraMap K Ω a)
  have w269440 := fun g => minpoly.isIntegrallyClosed_dvd t (p := g)
  have ir := minpoly.irreducible t
  generalize minpoly (MvPolynomial σ Q) (algebraMap K Ω a) = f at m' e₀ w269440 ir
  have c : ∀ i, φ (f.coeff i) ∈ (Subfield.closure (Set.range (w568829 k z))).map (algebraMap K Ω) := fun i => eval₂_mem (fun β _ => by
    obtain ⟨b, h⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (algebraMap Q Ω ((f.coeff i).coeff β))).2 fun s => by
      have u := (s.restrictScalars k).restrictNormal_commutes Q
      have v : φ.comp (map ((s.restrictScalars k).restrictNormal Q).toRingHom) = s.toRingHom.comp φ :=
        ringHom_ext (fun x => by simp [φ]) fun j => by simp [φ]
      have w := Polynomial.eq_of_monic_of_dvd_of_natDegree_le m' (m'.map (map ((s.restrictScalars k).restrictNormal Q).toRingHom))
        (w269440 _ ((Polynomial.eval₂_map _ _ _).trans ((congrArg₂ f.eval₂ v (s.commutes a).symm).trans
          ((Polynomial.hom_eval₂ f φ s.toRingHom _).symm.trans ((congrArg _ e₀).trans (map_zero _)))))) Polynomial.natDegree_map_le
      exact (u _).symm.trans (congrArg _ ((coeff_map _ _ β).symm.trans (congrArg (fun P : MvPolynomial σ Q => P.coeff β)
        ((Polynomial.coeff_map _ i).symm.trans (congrArg (·.coeff i) w)))))
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 (r.reg b ((isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).1 (h ▸ (w342685.1 _).algebraMap)))
    exact ⟨_, Subfield.subset_closure ⟨_, w798877 z q⟩, h⟩) fun j => ⟨_, Subfield.subset_closure ⟨_, w721031 z j⟩, rfl⟩
  obtain ⟨g, g1, g2, w731638⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap K Ω) _).2
    fun i => (c i).imp fun _ h => h.2.trans (Polynomial.coeff_map φ i).symm) (m'.map φ)
  rwa [Polynomial.eq_of_monic_of_dvd_of_natDegree_le m' (m.map _) (w269440 _ e') (Polynomial.natDegree_map_le.trans ((l g w731638 (fun i => ?_)
    ((algebraMap K Ω).injective ?_)).trans (g2.trans_le Polynomial.natDegree_map_le)))]
  · rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, g1, Polynomial.eval_map, map_zero]
    exact e₀
  · obtain ⟨b, h, h'⟩ := c i
    rw [← Polynomial.coeff_map, ← g1, Polynomial.coeff_map] at h'
    exact (algebraMap K Ω).injective h' ▸ h
theorem w348426 (hz : IsTranscendenceBasis k z) : ∃ (θ : K) (χ : (MvPolynomial σ k)[X]), χ.Monic ∧ χ.eval₂ (w568829 k z) θ = 0 ∧
    Irreducible (χ.map (map (algebraMap k Q))) ∧
    ∀ a, ∃ d ≠ 0, ∃ s : Fin χ.natDegree → _, a * w568829 k z d = ∑ j, w568829 k z (s j) * θ ^ (j : ℕ) := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  let := (w568829 k z).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R K).2 hz.1
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have w425014 : Algebra.IsAlgebraic R K := ⟨w947314 hz⟩
  have fa : Algebra.IsAlgebraic F K := IsFractionRing.comap_isAlgebraic_iff.1 w425014
  obtain ⟨s, e⟩ := r.fg
  have := IntermediateField.finiteDimensional_adjoin (K := F) (S := (s : Set K)) fun x _ => (fa.1 x).isIntegral
  have : FiniteDimensional F K := .of_surjective (IntermediateField.adjoin F (s : Set K)).val.toLinearMap fun x =>
    ⟨⟨x, (Subfield.closure_le (s := Set.range (algebraMap k K) ∪ s) (t := (IntermediateField.adjoin F (s : Set K)).toSubfield)).2
      (Set.union_subset (Set.range_subset_iff.2 fun c => ((IsScalarTower.algebraMap_apply R F K (C c)).symm.trans (w798877 z c)) ▸
        IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F _)) (e.ge (IntermediateField.mem_top (x := x)))⟩, rfl⟩
  obtain ⟨α, h⟩ := Field.exists_primitive_element F K
  obtain ⟨y, w253539, t⟩ := (w425014.1 α).exists_integral_multiple
  replace h : ⊤ ≤ IntermediateField.adjoin F {y • α} := h.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
    have := IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F (y • α)) (x := (algebraMap R F y)⁻¹)
    rwa [show (algebraMap R F y)⁻¹ • y • α = α by
      rw [← algebraMap_smul F y, inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 w253539)]] at this))
  generalize y • α = θ at t h
  have m := minpoly.monic t
  refine ⟨θ, minpoly R θ, m, minpoly.aeval R θ, w698778 Q r hz.1 m (minpoly.aeval R θ) fun g g1 g2 w731638 => ?_, fun a => ?_⟩
  · obtain ⟨g, rfl, w969539, w120277⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap F K) _).2
      fun i => (Subfield.closure_le (t := (algebraMap F K).fieldRange)).2 (Set.range_subset_iff.2 fun j =>
        ⟨_, (IsScalarTower.algebraMap_apply R F K j).symm⟩) (g2 i)) g1
    rw [← w969539, ← m.natDegree_map (algebraMap R F), ← minpoly.isIntegrallyClosed_eq_field_fractions' F t]
    exact Polynomial.natDegree_le_natDegree (minpoly.min F θ w120277 ((Polynomial.eval_map _ _).symm.trans w731638))
  · obtain ⟨g, rfl⟩ : a ∈ (Polynomial.aeval (R := F) θ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (fa.1 θ)]
      exact h trivial
    obtain ⟨b, w277002, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    generalize IsLocalization.integerNormalization (nonZeroDivisors R) g = f at e
    refine ⟨b, nonZeroDivisors.ne_zero w277002, fun j => (f %ₘ minpoly R θ).coeff j, ?_⟩
    rw [← Finset.sum_range fun j => w568829 k z ((f %ₘ minpoly R θ).coeff j) * θ ^ j, ← Polynomial.eval₂_eq_sum_range' _
      (Polynomial.natDegree_modByMonic_lt f m (minpoly.ne_one R θ)), Polynomial.eval₂_modByMonic_eq_self_of_root (f := w568829 k z) (minpoly.aeval R θ)]
    refine .trans ?_ (Polynomial.aeval_map_algebraMap F θ f)
    rw [e, ← algebraMap_smul F b, map_smul, algebraMap_smul, Algebra.smul_def, mul_comm]
    rfl
variable {Q} [Finite σ] (no : w759576 V) (hz : IsTranscendenceBasis ℤ z)
include no hz
theorem w258593 : ∃ (n : ℕ) (m : Fin n → K), (∀ a, ∃ d ≠ 0, ∃ s : Fin n → _, a * w568829 k z d = ∑ j, w568829 k z (s j) * m j) ∧
    (∀ s : Fin n → _, ∑ j, w568829 k z (s j) * m j = 0 → ∀ j, s j = 0) ∧ ∀ᶠ p in atTop, ∀ O, w239167 k V p O z → v692636 k O z m := by
  obtain ⟨θ, χ, m, e, i, g⟩ := w348426 Q r (v042171.1 hz)
  have dg := Polynomial.degree_eq_natDegree m.ne_zero
  refine ⟨_, _, g, fun s => low (v042171.1 hz).1 m (m.irreducible_of_irreducible_map _ _ i) e dg, ?_⟩
  generalize χ.natDegree = n at dg
  obtain ⟨P, rfl⟩ := (optionEquivLeft k σ).surjective χ
  rw [← w504582, MulEquiv.irreducible_iff] at i
  filter_upwards [no _ _ i, v509008 hz θ, (eventually_all_finset P.support).2 fun β _ => v509008 hz (algebraMap k K (P.coeff β))]
    with p i t c O h
  obtain ⟨P, rfl⟩ := w384715 (V := O.comap (algebraMap k K)) (P := P) fun β => (em _).elim (c β · O h.1) fun n => by
    rw [notMem_support_iff.1 n]; exact zero_mem _
  have j := map_injective (σ := σ) (O.comap (algebraMap k K)).subtype Subtype.val_injective
  rw [w504582] at m e dg
  have m' := Polynomial.monic_of_injective j m
  exact v233583 h.1 (t O h.1) m' (v040221 h.2 m' (i h.1.pr)) ((Polynomial.eval₂_map _ _ _).symm.trans e)
    ((Polynomial.degree_map_eq_of_injective j _).symm.trans dg)
theorem w402393 : ∀ᶠ p in atTop, ∀ O O', w239167 k V p O z → w239167 k V p O' z → O = O' := by
  obtain ⟨n, m, g, -, h⟩ := w258593 r no hz
  filter_upwards [h, eventually_all.2 fun j => v509008 hz (m j)] with p h l O O' a b
  refine ValuationSubring.ext _ _ fun x => ?_
  obtain ⟨d, n, s, e⟩ := g x
  have n' := w678771 (v042171.1 hz).1 n
  exact ⟨w755921 a.1 b.1 (a.2.trans b.2.symm) (h _ a) (l · _ b.1) n' e, w755921 b.1 a.1 (b.2.trans a.2.symm) (h _ b) (l · _ a.1) n' e⟩
theorem w017912 {ι : Type} [Fintype ι] [CharZero K'] [Algebra k K'] (r' : w879198 k K') [Algebra K' K] [IsScalarTower k K' K] {g : ι → K}
    (hg : LinearIndependent K' g) : ∀ᶠ p in atTop, ∀ O, w239167 k V p O z → ∀ (c : ι → K') i,
      O.valuation (algebraMap K' K (c i)) ≤ O.valuation (∑ i, c i • g i) := by
  classical
  obtain ⟨U, u, f, hu⟩ : ∃ (U : Type) (u : U → K'), Finite U ∧ IsTranscendenceBasis ℤ u := ⟨_, _, w124146 r'⟩
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis K' K
  have hw := hu.sumElim_comp ht
  have := fin hz hw
  have e2 : ∀ P, w568829 k (algebraMap K' K ∘ u) P = algebraMap K' K (w568829 k u P) := RingHom.congr_fun (ringHom_ext
    (g := (algebraMap K' K).comp (w568829 k u)) (fun c => by simp [← IsScalarTower.algebraMap_apply]) fun i => by simp)
  have e0 : ∀ P, w568829 k (Sum.elim (↑) (algebraMap K' K ∘ u) : T ⊕ U → K) (rename Sum.inr P) = algebraMap K' K (w568829 k u P) := fun P =>
    (eval₂Hom_rename ..).trans (e2 P)
  have e1 : ∀ P, sumAlgEquiv k T U (rename Sum.inr P) = C P := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr k T U)
  generalize (Sum.elim (↑) (algebraMap K' K ∘ u) : T ⊕ U → K) = w at hw e0
  obtain ⟨n, m, s1, s2, -⟩ := w258593 r' no hu
  obtain ⟨n', m', t1, -, w823203⟩ := w258593 r no hw
  choose d d0 s t1 using fun j : ι × Fin n => t1 (m j.2 • g j.1)
  choose e he using fun j => Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have w109557 := w678771 (v042171.1 hw).1 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => d0 j)
  generalize ∏ j, d j = D at he w109557
  have w456038 : ∀ x : ι × Fin n → _, ∑ l, w568829 k w (∑ j, rename Sum.inr (x j) * (e j * s j l)) * m' l =
      w568829 k w D * ∑ i, (∑ l, w568829 k u (x (i, l)) * m l) • g i := fun x => by
    simp only [map_sum, map_mul, e0, Finset.sum_mul, Finset.sum_smul, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← t1 j]
    rw [he j, map_mul, mul_smul, Algebra.smul_def (w568829 k u _)]
    ring
  have w475049 : ∀ (x : ι × Fin n → _) (l β), x ⬝ᵥ (fun j => (sumAlgEquiv k T U (e j * s j l)).coeff β) =
      (sumAlgEquiv k T U (∑ j, rename Sum.inr (x j) * (e j * s j l))).coeff β := fun x l β => by
    simp only [map_sum, map_mul _ (rename _ _), e1, coeff_sum, coeff_C_mul, dotProduct]
  choose δ δ0 hδ using w399324 (A := fun (b : _ × _) j => (sumAlgEquiv k T U (e j * s j b.1)).coeff b.2) fun x h => funext fun j =>
    s2 _ (Fintype.linearIndependent_iff.1 hg _ ((mul_eq_zero.1 ((w456038 x).symm.trans (Finset.sum_eq_zero fun l _ => by
      rw [(map_eq_zero_iff _ (sumAlgEquiv k T U).injective).1 (MvPolynomial.ext _ _ fun β => (w475049 x l β).symm.trans (h (l, β))),
        map_zero, zero_mul]))).resolve_left w109557) j.1) j.2
  have ne : ∀ P ≠ 0, algebraMap K' K (w568829 k u P) ≠ 0 := fun P n => (map_ne_zero _).2 (w678771 (v042171.1 hu).1 n)
  filter_upwards [w683317 hz hw, w823203, eventually_all.2 fun j => v122109 hz (ne _ (δ0 j)),
    eventually_all.2 fun j => w395834 hz (w568829 k (algebraMap K' K ∘ u)) (hδ j), v509008 hz (w568829 k w D),
    eventually_all.2 fun j => v509008 hz (algebraMap K' K (u j)), eventually_all.2 fun j => v509008 hz (algebraMap K' K (m j))]
    with p h w823203 nn sp w401937 mu mm O h' c i
  choose a a0 x hx using fun i => s1 (c i)
  choose b hb using fun j => Finset.dvd_prod_of_mem a (Finset.mem_univ j)
  have w160042 := ne _ (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => a0 j)
  generalize ∏ j, a j = A at hb w160042
  have w303567 : ∀ i, ∑ l, w568829 k u (b i * x i l) * m l = w568829 k u A * c i := fun i => by
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← hx i]
    rw [hb i, map_mul]
    ring
  have w824431 := (congrArg O.valuation (w456038 fun j => b j.1 * x j.1 j.2)).trans_le ((map_mul _ _ _).trans_le
    (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w401937 O h'.1))))
  simp only [w303567, mul_smul, ← Finset.smul_sum] at w824431
  have w629055 : ∀ l, O.valuation (algebraMap K' K (w568829 k u (b i * x i l))) ≤ O.valuation (w568829 k u A • ∑ x, c x • g x) := fun l => by
    have := sp (i, l) O h'.1 (fun j => b j.1 * x j.1 j.2) (O.valuation (w568829 k u A • ∑ x, c x • g x)) fun β => by
      rw [w475049]
      exact up (mu · O h'.1) fun α => by
        rw [coeff_coeff_sumAlgEquiv_apply_apply_apply]
        exact (w823203 O ⟨h O h'.1, h'.2⟩ _ β.1 _).trans w824431
    rwa [dotProduct_single, e2, map_mul (w568829 k u), map_mul (algebraMap K' K), map_mul O.valuation, nn _ O h'.1, mul_one] at this
  have w353047 := w285731 (s := Finset.univ) (mm · O h'.1) w629055
  simp only [← map_mul (algebraMap K' K), ← map_sum, w303567] at w353047
  rwa [Algebra.smul_def, map_mul, map_mul, map_mul, mul_le_mul_iff_right₀ (zero_lt_iff.2 (by simpa using w160042))] at w353047
omit hz [Finite σ] in
theorem w978106 [CharZero K'] [Algebra k K'] (r' : w879198 k K') (α : K →ₐ[k] K') : ∀ᶠ p in atTop, p.Prime → (V p).valuation p < 1 →
    (w371044 k V K' p).comap (α : K →+* K') = w371044 k V K p := by
  obtain ⟨f, b⟩ := w124146 r
  obtain ⟨f', b'⟩ := w124146 r'
  exact ((w500014 b' (b.1.map' (f := (α : K →+* K').toIntAlgHom) α.injective)).and (w402393 r no b)).mono fun p h q l =>
    h.2 _ _ ⟨w413139.v663963 (α := (α : K →+* K')) (h.1 _ (w320304 r' q l).1), by rw [ValuationSubring.comap_comap, α.comp_algebraMap]; exact (w320304 r' q l).2⟩
      (w320304 r q l)
end w740347.w821864.M
