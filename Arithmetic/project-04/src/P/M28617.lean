import Mathlib
set_option autoImplicit false

noncomputable section
namespace w740347.w196953.M
open MvPolynomial Filter IsLocalRing
open scoped Polynomial
variable {K K' σ τ : Type} [Field K] [Field K'] {p : ℕ} {O : ValuationSubring K} {z : σ → K} {P d : MvPolynomial σ ℤ} {a : K}

def ev {A : Type} [CommRing A] (z : σ → A) : MvPolynomial σ ℤ →+* A := (aeval z : _ →ₐ[ℤ] A).toRingHom
theorem w695311 {A : Type} [CommRing A] (z : σ → A) (i : σ) : ev z (X i) = z i := aeval_X z i
theorem w652441 {A : Type} [CommRing A] {f : MvPolynomial σ ℤ →+* A} {z : σ → A} (h : ∀ i, f (X i) = z i) : f = ev z :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => (h i).trans (w695311 z i).symm
theorem w201548 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A) : φ.comp (ev z) = ev (φ ∘ z) :=
  w652441 fun i => congrArg φ (w695311 z i)
theorem w584159 (h : AlgebraicIndependent ℤ z) (n : d ≠ 0) : ev z d ≠ 0 := fun c => n (h (c.trans (map_zero _).symm))
theorem v253188 (h : d ≠ 0) : ∀ᶠ p : ℕ in atTop, ¬ (p : MvPolynomial σ ℤ) ∣ d := by
  obtain ⟨m, h⟩ := ne_zero_iff.1 h
  exact (eventually_gt_atTop (d.coeff m).natAbs).mono fun p l e => h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((C_dvd_iff_dvd_coeff (p : ℤ) d).1 (by rwa [map_natCast]) m) l)
theorem v780494 (h : p.Prime) : Prime (p : MvPolynomial σ ℤ) := by
  rw [← map_natCast C]; exact (prime_C_iff σ).2 (Nat.prime_iff_prime_int.1 h)
theorem w390991 {k : Type} [CommRing k] [Algebra (ZMod p) k] {y : σ → k} :
    AlgebraicIndependent (ZMod p) y ↔ ∀ P, ev y P = 0 → (p : MvPolynomial σ ℤ) ∣ P := by
  rw [algebraicIndependent_iff, (map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p)))).forall]
  refine forall_congr' fun P => ?_
  rw [← C_dvd_iff_zmod, map_natCast, ← w652441 (f := (aeval y).toRingHom.comp (map (Int.castRingHom (ZMod p)))) fun i => by simp]
  rfl

structure w413139 (p : ℕ) (O : ValuationSubring K) (z : σ → K) : Prop where
  pr : p.Prime
  lt : O.valuation p < 1
  mem : ∀ i, z i ∈ O
  dvd : ∀ P, O.valuation (ev z P) < 1 → (p : MvPolynomial σ ℤ) ∣ P
theorem w245792 (y : σ → O) (P) : (ev y P : O) = ev (fun i => (y i : K)) P := RingHom.congr_fun (w201548 O.subtype y) P
theorem w768150 (y : σ → O) : ev (residue O ∘ y) P = 0 ↔ O.valuation (ev (fun i => (y i : K)) P) < 1 := by
  rw [← w201548, ← w245792, ← O.valuation_lt_one_iff, RingHom.comp_apply, residue_eq_zero_iff]
theorem w119132 (y : σ → O) (f : (MvPolynomial σ ℤ)[X]) (b : O) :
    f.eval₂ (ev (residue O ∘ y)) (residue O b) = 0 ↔ O.valuation (f.eval₂ (ev fun i => (y i : K)) b) < 1 := by
  rw [← w201548, ← Polynomial.hom_eval₂, residue_eq_zero_iff, O.valuation_lt_one_iff,
    show ((f.eval₂ (ev y) b : O) : K) = _ from Polynomial.hom_eval₂ f _ O.subtype b, w201548]
  rfl
theorem w413139.w532367 (h : w413139 p O z) : CharP (ResidueField O) p := by
  have := Fact.mk h.pr
  rw [CharP.charP_iff_prime_eq_zero h.pr, ← map_natCast (residue O), residue_eq_zero_iff, O.valuation_lt_one_iff]
  exact h.lt
theorem w413139.le (h : w413139 p O z) (P) : O.valuation (ev z P) ≤ 1 := w245792 (fun i => ⟨z i, h.mem i⟩) P ▸ O.valuation_le_one _
theorem w413139.v122109 (h : w413139 p O z) (n : ¬ (p : MvPolynomial σ ℤ) ∣ d) : O.valuation (ev z d) = 1 := (h.le d).antisymm (not_lt.1 (mt (h.dvd d) n))
theorem w413139.int (h : w413139 p O z) (i : (ev z).IsIntegralElem a) : a ∈ O := by
  obtain ⟨f, m, e⟩ := i
  obtain ⟨b, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (x := a)).1 ⟨f.map (ev fun i => ⟨z i, h.mem i⟩), m.map _, by
    rwa [Polynomial.eval₂_map, w201548]⟩
  exact b.2
theorem w413139.v121055 (h : w413139 p O z) {j : τ → σ} (i : j.Injective) : w413139 p O (z ∘ j) := ⟨h.pr, h.lt, fun _ => h.mem _, fun P e => by
  have := map_dvd (killCompl i) (h.dvd (rename j P) (by rwa [show ev z (rename j P) = _ from aeval_rename ..]))
  rwa [map_natCast, killCompl_rename_app] at this⟩
theorem w075560 (α : K →+* K') (O : ValuationSubring K') : (O.comap α).valuation a < 1 ↔ O.valuation (α a) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem w413139.v663963 {α : K →+* K'} {O : ValuationSubring K'} (h : w413139 p O (α ∘ z)) : w413139 p (O.comap α) z :=
  ⟨h.pr, (w075560 α O).2 (by rw [map_natCast]; exact h.lt), h.mem, fun P e => h.dvd P (w201548 α z ▸ (w075560 α O).1 e)⟩
theorem w673033 (h : AlgebraicIndependent ℤ z) (q : p.Prime) : ∃ O, w413139 p O z := by
  let I := Ideal.span {(p : MvPolynomial σ ℤ)}
  have : I.IsPrime := (Ideal.span_singleton_prime (v780494 q).ne_zero).2 (v780494 q)
  have u : ∀ y : I.primeCompl, IsUnit (ev z y) := fun y => Ne.isUnit fun e => y.2 (h (e.trans (map_zero _).symm) ▸ I.zero_mem)
  obtain ⟨O, m, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime I) u)
  have e : ∀ P, O.valuation (ev z P) < 1 ↔ (p : MvPolynomial σ ℤ) ∣ P := fun P => by
    rw [← Ideal.mem_span_singleton, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime I) I,
      ← IsLocalization.lift_eq (S := Localization.AtPrime I) u]
    exact (O.valuation_lt_one_iff ⟨_, m _⟩).symm.trans (isUnit_map_iff (RingHom.codRestrict _ O.toSubring m) _).not
  exact ⟨O, q, map_natCast (ev z) p ▸ (e _).2 dvd_rfl, fun i => w695311 z i ▸ IsLocalization.lift_eq (S := Localization.AtPrime I) u _ ▸ m _,
    fun P => (e P).1⟩
theorem w320139 {F k : Type} [Field F] [Field k] [Algebra F k] {y : σ → k} {b : k} {f : (MvPolynomial σ ℤ)[X]} (e : f.eval₂ (ev y) b = 0) {i}
    (n : ev y (f.coeff i) ≠ 0) : IsAlgebraic (Algebra.adjoin F (Set.range y)) b :=
  have := w201548 (algebraMap (Algebra.adjoin F (Set.range y)) k) fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  ⟨f.map (ev _), fun c => n ((RingHom.congr_fun this _).symm.trans (by
    rw [RingHom.comp_apply, ← Polynomial.coeff_map, c, Polynomial.coeff_zero, map_zero])), by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_map, this]⟩

section
variable (hz : IsTranscendenceBasis ℤ z)
include hz
theorem v784864 (a : K) : ∃ f : (MvPolynomial σ ℤ)[X], f ≠ 0 ∧ f.eval₂ (ev z) a = 0 := by
  obtain ⟨g, n, e⟩ := hz.isAlgebraic.1 a
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective hz.1.aevalEquiv.toRingHom hz.1.aevalEquiv.surjective g
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at e
  exact ⟨f, fun c => n (by rw [c, Polynomial.map_zero]),
    (congrArg (f.eval₂ · a) (RingHom.ext fun x => (hz.1.algebraMap_aevalEquiv x).symm)).trans e⟩
theorem v509008 (a : K) : ∀ᶠ p in atTop, ∀ O, w413139 p O z → a ∈ O := by
  obtain ⟨f, n, e⟩ := v784864 hz a
  refine (v253188 (Polynomial.leadingCoeff_ne_zero.2 n)).mono fun p l O h => ?_
  have := (O.valuation_le_one_iff _).2 (h.int ((ev z).isIntegralElem_leadingCoeff_mul f a e))
  rwa [map_mul, h.v122109 l, one_mul, O.valuation_le_one_iff] at this
theorem v122109 (n : a ≠ 0) : ∀ᶠ p in atTop, ∀ O, w413139 p O z → O.valuation a = 1 := ((v509008 hz a).and (v509008 hz a⁻¹)).mono fun _ l O h =>
  (O.valuation_eq_one_iff ⟨a, l.1 O h⟩).1 (IsUnit.of_mul_eq_one ⟨a⁻¹, l.2 O h⟩ (Subtype.ext (mul_inv_cancel₀ n)))
variable [Finite σ]
theorem fin {u : τ → K} (hu : IsTranscendenceBasis ℤ u) : Finite τ :=
  Cardinal.lt_aleph0_iff_finite.1 (hz.cardinalMk_eq hu ▸ Cardinal.lt_aleph0_of_finite σ)
theorem w683317 {u : τ → K} (hu : IsTranscendenceBasis ℤ u) : ∀ᶠ p in atTop, ∀ O, w413139 p O z → w413139 p O u := by
  have := fin hz hu
  choose f n e using fun i => v784864 hu (z i)
  filter_upwards [eventually_all.2 fun i => v509008 hz (u i), eventually_all.2 fun i => v122109 hz
    (w584159 hu.1 (Polynomial.leadingCoeff_ne_zero.2 (n i)))] with p m l O h
  have := h.w532367
  have := Fact.mk h.pr
  let := ZMod.algebra (ResidueField O) p
  lift z to σ → O using h.mem
  lift u to τ → O using fun i => m i O h
  have : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range (residue O ∘ u))) (ResidueField O) := ⟨fun b => by
    obtain ⟨b, rfl⟩ := residue_surjective b
    obtain ⟨g, n, e'⟩ := v784864 hz b
    obtain ⟨k, g, c, rfl⟩ := WfDvdMonoid.max_power_factor' n (mt Polynomial.isUnit_C.1 (v780494 h.pr).not_isUnit)
    obtain ⟨i, c⟩ := not_forall.1 (mt (Polynomial.C_dvd_iff_dvd_coeff _ _).2 c)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C] at e'
    replace e' := (mul_eq_zero.1 e').resolve_left (pow_ne_zero _ (w584159 hz.1 (v780494 h.pr).ne_zero))
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic ?_ (w320139 ((w119132 z g b).2 (by simp [e'])) (mt (w768150 z).1 (h.v122109 c).not_lt))
    rintro _ ⟨⟨i, rfl⟩, -⟩
    exact w320139 ((w119132 u (f i) (z i)).2 (by simp [e i])) (mt (w768150 u).1 (l i O h).not_lt)⟩
  exact ⟨h.pr, h.lt, fun i => (u i).2, fun P c => w390991.1 (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (ZMod p) _
    (hz.cardinalMk_eq hu ▸ (w390991.2 fun P c => h.dvd P ((w768150 z).1 c)).cardinalMk_le_trdeg)).1 P ((w768150 u).2 c)⟩
theorem w500014 {u : τ → K} (hu : AlgebraicIndependent ℤ u) : ∀ᶠ p in atTop, ∀ O, w413139 p O z → w413139 p O u := by
  obtain ⟨t, s, b⟩ := exists_isTranscendenceBasis_superset (s := Set.range u) hu.coe_range
  exact (w683317 hz b).mono fun p l O h => (l O h).v121055 (j := fun i => ⟨u i, s ⟨i, rfl⟩⟩) fun i j e => hu.injective (congrArg Subtype.val e)
end

def w759576 : Prop := ∀ (σ : Type) [Finite σ] (χ : (MvPolynomial σ ℤ)[X]), χ.Monic →
  Irreducible (χ.map (map (Int.castRingHom (AlgebraicClosure ℚ)))) →
    ∀ᶠ p in atTop, p.Prime → Irreducible (χ.map (map (Int.castRingHom (ZMod p))))
structure w065719 (K : Type) [Field K] : Prop where
  fg : ∃ s : Set K, s.Finite ∧ Subfield.closure s = ⊤
  reg : ∀ a : K, IsAlgebraic ℤ a → ∃ q : ℚ, a = q
theorem w241228 {σ : Type} (A : Type) [CommRing A] (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft A σ (map (Int.castRingHom A) P) = (optionEquivLeft ℤ σ P).map (map (Int.castRingHom A)) :=
  RingHom.congr_fun ((w652441 (f := (optionEquivLeft A σ).toRingHom.comp (map (Int.castRingHom A))) fun _ => rfl).trans
    (w652441 (f := (Polynomial.mapRingHom (map (Int.castRingHom A))).comp (optionEquivLeft ℤ σ).toRingHom) fun o => by
      cases o <;> simp [optionEquivLeft_X_some, optionEquivLeft_X_none]).symm) P
theorem w292663 (h : ∀ (σ : Type) [Finite σ] (P : MvPolynomial σ ℤ), Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) P) →
    ∃ n, 0 < n ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ n → ∀ V : ValuationSubring (AlgebraicClosure ℚ), V.valuation p < 1 →
      Irreducible (map (Int.castRingHom (ResidueField V)) P)) : w759576 := fun σ _ χ m i => by
  obtain ⟨P, rfl⟩ := (optionEquivLeft ℤ σ).surjective χ
  rw [← w241228, MulEquiv.irreducible_iff] at i
  obtain ⟨n, n0, h⟩ := h _ P i
  refine (eventually_gt_atTop n).mono fun p l q => ?_
  obtain ⟨V, g⟩ := w673033 (K := AlgebraicClosure ℚ) (z := Empty.elim) (algebraicIndependent_empty_type_iff.2 Int.cast_injective) q
  have := g.w532367
  have := Fact.mk q
  have j := h p q (Nat.not_dvd_of_pos_of_lt n0 l) V g.lt
  rw [← MulEquiv.irreducible_iff (optionEquivLeft _ σ), w241228] at j
  refine (m.map _).irreducible_of_irreducible_map (map (ZMod.castHom dvd_rfl (ResidueField V))) _ ?_
  have e : (MvPolynomial.map (ZMod.castHom dvd_rfl (ResidueField V))).comp (map (Int.castRingHom (ZMod p))) =
      MvPolynomial.map (σ := σ) (Int.castRingHom (ResidueField V)) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp
  rwa [Polynomial.map_map, e]
theorem w506339 : w065719 ℚ := ⟨⟨∅, Set.finite_empty, eq_top_iff.2 fun q _ => SubfieldClass.ratCast_mem (Subfield.closure (∅ : Set ℚ)) q⟩,
  fun a _ => ⟨a, rfl⟩⟩
theorem w055819 [CharZero K] (f : (⊤ : IntermediateField ℚ K).FG) (r : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)) : w065719 K := ⟨
  let ⟨s, e⟩ := f
  ⟨s, s.finite_toSet, eq_top_iff.2 fun a _ => (Subfield.closure_le (s := Set.range (algebraMap ℚ K) ∪ s)).2 (Set.union_subset
    (Set.range_subset_iff.2 (SubfieldClass.ratCast_mem (Subfield.closure (s : Set K)))) Subfield.subset_closure)
      (e.ge (IntermediateField.mem_top (x := a)))⟩,
  fun a h => (IntermediateField.mem_bot.1 (r a (h.extendScalars Int.cast_injective))).imp fun _ => Eq.symm⟩
theorem w413139.v163401 {y : σ → O} (h : w413139 p O fun i => (y i : K)) (V : ValuationSubring ℚ) [CharP (ResidueField V) p]
    [Algebra (ResidueField V) (ResidueField O)] : AlgebraicIndependent (ResidueField V) (residue O ∘ y) := by
  have := h.w532367
  have := Fact.mk h.pr
  let := ZMod.algebra (ResidueField O) p
  let := ZMod.algebra (ResidueField V) p
  have : IsScalarTower (ZMod p) (ResidueField V) (ResidueField O) := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField V) := ⟨fun a => by
    obtain ⟨c, rfl⟩ := residue_surjective a
    have e := congrArg (residue V) (show c * ((c.1.den : ℤ) : V) = c.1.num from Subtype.ext (by simp))
    rw [map_mul, map_intCast, map_intCast] at e
    have n : ((c.1.den : ℤ) : ResidueField V) ≠ 0 := fun n => by
      have := c.1.isCoprime_num_den.map (Int.castRingHom (ResidueField V))
      rw [eq_intCast, eq_intCast, ← e, n, mul_zero] at this
      exact not_isCoprime_zero_zero this
    rw [eq_div_of_mul_eq n e, div_eq_mul_inv]
    exact (isAlgebraic_intCast _).mul (isAlgebraic_intCast _).inv⟩
  exact (w390991.2 fun P c => h.dvd P ((w768150 y).1 c)).extendScalars _
theorem w623221 {ι : Type} [Fintype ι] [Algebra K' K] {V : ValuationSubring K'} (e : O.comap (algebraMap K' K) = V)
    {β : ResidueField V → ResidueField O} (b : ∀ (a : V) h, β (residue V a) = residue O ⟨algebraMap K' K a, h⟩) {g : ι → O}
    (h : ∀ c : ι → K', (∀ i, algebraMap K' K (c i) ∈ O) → O.valuation (∑ i, c i • (g i : K)) < 1 → ∀ i, O.valuation (algebraMap K' K (c i)) < 1)
    (c : ι → ResidueField V) (s : ∑ i, β (c i) * residue O (g i) = 0) (i : ι) : c i = 0 := by
  subst e
  choose c' l using fun i => residue_surjective (c i)
  simp only [← l, fun i => b (c' i) (c' i).2, ← map_mul, ← map_sum, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at s ⊢
  exact (w075560 _ _).2 (h (fun i => c' i) (fun i => (c' i).2) (by simpa [Algebra.smul_def] using s) i)
theorem low {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] {φ : B →+* K} (i : Function.Injective φ) {χ : B[X]} (m : χ.Monic)
    (c : Irreducible χ) (e : χ.eval₂ φ a = 0) {n} (k : χ.degree = (n : ℕ)) {r : Fin n → B} (h : ∑ j, φ (r j) * a ^ (j : ℕ) = 0) (j) : r j = 0 := by
  let := φ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective B K).2 i
  have t : IsIntegral B a := ⟨χ, m, e⟩
  have := Polynomial.eq_zero_of_dvd_of_degree_lt (((minpoly.irreducible t).dvd_symm c (minpoly.isIntegrallyClosed_dvd t e)).trans
    (minpoly.isIntegrallyClosed_dvd t (by simpa using show ∑ j, algebraMap B K (r j) * a ^ (j : ℕ) = 0 from h))) (k ▸ Polynomial.degree_sum_fin_lt r)
  simpa [Fin.val_inj] using congrArg (·.coeff j) this
theorem v015178 {R ι S : Type} [CommRing R] [IsDomain R] [Fintype ι] {A : S → ι → R} (h : ∀ r : ι → R, (∀ s, r ⬝ᵥ A s = 0) → r = 0) (j : ι) :
    ∃ δ ≠ 0, ∀ (π : R) (r : ι → R), (∀ s, π ∣ r ⬝ᵥ A s) → π ∣ r j * δ := by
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
  refine ⟨δ, nonZeroDivisors.coe_ne_zero δ, fun π r c => ?_⟩
  rw [← dotProduct_single, ← Ideal.mem_span_singleton]
  exact (Submodule.span_le (p := Submodule.comap (dotProductBilin R R r) (Ideal.span {π}))).2
    (Set.range_subset_iff.2 fun s => Ideal.mem_span_singleton.2 (c s)) m
variable [CharZero K] (r : w065719 K)
include r
theorem v072991 : ∃ t : Set K, t.Finite ∧ IsTranscendenceBasis ℤ ((↑) : t → K) := by
  obtain ⟨s, f, e⟩ := r.fg
  have : Algebra.IsAlgebraic (Algebra.adjoin ℤ s) K := ⟨fun a => by
    obtain ⟨b, i, c, j, rfl⟩ := Subfield.mem_closure_iff.1 (e.ge (Subfield.mem_top a))
    have l := (Subring.closure_le (t := (Algebra.adjoin ℤ s).toSubring)).2 Algebra.subset_adjoin
    exact div_eq_mul_inv b c ▸ (isAlgebraic_algebraMap (⟨b, l i⟩ : Algebra.adjoin ℤ s)).mul
      (isAlgebraic_algebraMap (⟨c, l j⟩ : Algebra.adjoin ℤ s)).inv⟩
  exact (exists_isTranscendenceBasis_subset s).imp fun t h => ⟨f.subset h.1, h.2⟩
omit r in
def v381367 (K : Type) [Field K] : Set K := Classical.epsilon fun t => t.Finite ∧ IsTranscendenceBasis ℤ ((↑) : t → K)
omit r in
def W (K : Type) [Field K] (p : ℕ) : ValuationSubring K := Classical.epsilon fun O => w413139 p O ((↑) : v381367 K → K)
theorem w718644 : Finite (v381367 K) ∧ IsTranscendenceBasis ℤ ((↑) : v381367 K → K) := Classical.epsilon_spec (v072991 r)
theorem w648733 (q : p.Prime) : w413139 p (W K p) ((↑) : v381367 K → K) := Classical.epsilon_spec (w673033 (w718644 r).2.1 q)
theorem w403806 (hz : AlgebraicIndependent ℤ z) {χ : (MvPolynomial σ ℤ)[X]} (m : χ.Monic) (e : χ.eval₂ (ev z) a = 0)
    (l : ∀ g : K[X], g.Monic → (∀ i, g.coeff i ∈ Subfield.closure (Set.range z)) → g.eval a = 0 → χ.natDegree ≤ g.natDegree) :
    Irreducible (χ.map (map (Int.castRingHom (AlgebraicClosure ℚ)))) := by
  let Ω := AlgebraicClosure K
  let Q := AlgebraicClosure ℚ
  let := (IsAlgClosed.lift : Q →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsScalarTower ℚ Q Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have w342685 : Algebra.IsAlgebraic ℤ Q := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have w662402 := (hz.map' (f := (algebraMap K Ω).toIntAlgHom) (algebraMap K Ω).injective).extendScalars Q
  let φ := eval₂Hom (algebraMap Q Ω) (algebraMap K Ω ∘ z)
  let := φ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ Q) Ω).2 w662402
  have e' : Polynomial.aeval (algebraMap K Ω a) (χ.map (map (Int.castRingHom Q))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, w652441 (f := (algebraMap _ Ω).comp _) (z := algebraMap K Ω ∘ z) fun i =>
      (congrArg φ (map_X _ i)).trans (eval₂_X _ _ i), ← w201548, ← Polynomial.hom_eval₂, e, map_zero]
  have t : IsIntegral (MvPolynomial σ Q) (algebraMap K Ω a) := ⟨_, m.map _, e'⟩
  have m' := minpoly.monic t
  have e₀ := minpoly.aeval (MvPolynomial σ Q) (algebraMap K Ω a)
  have w269440 := fun g => minpoly.isIntegrallyClosed_dvd t (p := g)
  have ir := minpoly.irreducible t
  generalize minpoly (MvPolynomial σ Q) (algebraMap K Ω a) = f at m' e₀ w269440 ir
  have c : ∀ i, φ (f.coeff i) ∈ (Subfield.closure (Set.range z)).map (algebraMap K Ω) := fun i => eval₂_mem (fun k _ => by
    obtain ⟨b, h⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (algebraMap Q Ω ((f.coeff i).coeff k))).2 fun s => by
      have u := (s.restrictScalars ℚ).restrictNormal_commutes Q
      have v : φ.comp (map ((s.restrictScalars ℚ).restrictNormal Q).toRingHom) = s.toRingHom.comp φ :=
        ringHom_ext (fun x => by simp [φ]) fun j => by simp [φ]
      have w := Polynomial.eq_of_monic_of_dvd_of_natDegree_le m' (m'.map (map ((s.restrictScalars ℚ).restrictNormal Q).toRingHom))
        (w269440 _ ((Polynomial.eval₂_map _ _ _).trans ((congrArg₂ f.eval₂ v (s.commutes a).symm).trans
          ((Polynomial.hom_eval₂ f φ s.toRingHom _).symm.trans ((congrArg _ e₀).trans (map_zero _)))))) Polynomial.natDegree_map_le
      exact (u _).symm.trans (congrArg _ ((coeff_map _ _ k).symm.trans (congrArg (fun P : MvPolynomial σ Q => P.coeff k)
        ((Polynomial.coeff_map _ i).symm.trans (congrArg (·.coeff i) w)))))
    obtain ⟨q, rfl⟩ := r.reg b ((isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).1 (h ▸ (w342685.1 _).algebraMap))
    exact ⟨q, SubfieldClass.ratCast_mem (Subfield.closure (Set.range z)) q, h⟩) fun j => ⟨_, Subfield.subset_closure ⟨j, rfl⟩, rfl⟩
  obtain ⟨g, g1, g2, w731638⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap K Ω) _).2
    fun i => (c i).imp fun _ h => h.2.trans (Polynomial.coeff_map φ i).symm) (m'.map φ)
  rwa [Polynomial.eq_of_monic_of_dvd_of_natDegree_le m' (m.map _) (w269440 _ e') (Polynomial.natDegree_map_le.trans ((l g w731638 (fun i => ?_)
    ((algebraMap K Ω).injective ?_)).trans (g2.trans_le Polynomial.natDegree_map_le)))]
  · rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, g1, Polynomial.eval_map, map_zero]
    exact e₀
  · obtain ⟨b, h, h'⟩ := c i
    rw [← Polynomial.coeff_map, ← g1, Polynomial.coeff_map] at h'
    exact (algebraMap K Ω).injective h' ▸ h
theorem v418731 (hz : IsTranscendenceBasis ℤ z) : ∃ (θ : K) (χ : (MvPolynomial σ ℤ)[X]), χ.Monic ∧ χ.eval₂ (ev z) θ = 0 ∧
    Irreducible (χ.map (map (Int.castRingHom (AlgebraicClosure ℚ)))) ∧
    ∀ a, ∃ d ≠ 0, ∃ s : Fin χ.natDegree → _, a * ev z d = ∑ k, ev z (s k) * θ ^ (k : ℕ) := by
  let R := MvPolynomial σ ℤ
  let F := FractionRing R
  let := (ev z).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R K).2 hz.1
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have w425014 : Algebra.IsAlgebraic R K := ⟨v784864 hz⟩
  have fa : Algebra.IsAlgebraic F K := IsFractionRing.comap_isAlgebraic_iff.1 w425014
  obtain ⟨s, f, e⟩ := r.fg
  have := f.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := F) (S := s) fun x _ => (fa.1 x).isIntegral
  have : FiniteDimensional F K := .of_surjective (IntermediateField.adjoin F s).val.toLinearMap fun x =>
    ⟨⟨x, (Subfield.closure_le (t := (IntermediateField.adjoin F s).toSubfield)).2 (IntermediateField.subset_adjoin F s)
      (e.ge (Subfield.mem_top x))⟩, rfl⟩
  obtain ⟨α, h⟩ := Field.exists_primitive_element F K
  obtain ⟨y, w253539, t⟩ := (w425014.1 α).exists_integral_multiple
  replace h : ⊤ ≤ IntermediateField.adjoin F {y • α} := h.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
    have := IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F (y • α)) (x := (algebraMap R F y)⁻¹)
    rwa [show (algebraMap R F y)⁻¹ • y • α = α by
      rw [← algebraMap_smul F y, inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 w253539)]] at this))
  generalize y • α = θ at t h
  have m := minpoly.monic t
  refine ⟨θ, minpoly R θ, m, minpoly.aeval R θ, w403806 r hz.1 m (minpoly.aeval R θ) fun g g1 g2 w731638 => ?_, fun a => ?_⟩
  · obtain ⟨g, rfl, w969539, w120277⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap F K) _).2
      fun i => (Subfield.closure_le (t := (algebraMap F K).fieldRange)).2 (Set.range_subset_iff.2 fun j =>
        ⟨_, (IsScalarTower.algebraMap_apply R F K (X j)).symm.trans (w695311 z j)⟩) (g2 i)) g1
    rw [← w969539, ← m.natDegree_map (algebraMap R F), ← minpoly.isIntegrallyClosed_eq_field_fractions' F t]
    exact Polynomial.natDegree_le_natDegree (minpoly.min F θ w120277 ((Polynomial.eval_map _ _).symm.trans w731638))
  · obtain ⟨g, rfl⟩ : a ∈ (Polynomial.aeval (R := F) θ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (fa.1 θ)]
      exact h trivial
    obtain ⟨b, w277002, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    generalize IsLocalization.integerNormalization (nonZeroDivisors R) g = f at e
    refine ⟨b, nonZeroDivisors.ne_zero w277002, fun k => (f %ₘ minpoly R θ).coeff k, ?_⟩
    rw [← Finset.sum_range fun k => ev z ((f %ₘ minpoly R θ).coeff k) * θ ^ k, ← Polynomial.eval₂_eq_sum_range' _
      (Polynomial.natDegree_modByMonic_lt f m (minpoly.ne_one R θ)), Polynomial.eval₂_modByMonic_eq_self_of_root (f := ev z) (minpoly.aeval R θ)]
    refine .trans ?_ (Polynomial.aeval_map_algebraMap F θ f)
    rw [e, ← algebraMap_smul F b, map_smul, algebraMap_smul, Algebra.smul_def, mul_comm]
    rfl
variable [Finite σ] (no : w759576) (hz : IsTranscendenceBasis ℤ z)
include no hz
theorem v383748 : ∃ (n : ℕ) (m : Fin n → K), (∀ a, ∃ d ≠ 0, ∃ s : Fin n → _, a * ev z d = ∑ k, ev z (s k) * m k) ∧
    (∀ s : Fin n → _, ∑ k, ev z (s k) * m k = 0 → ∀ k, s k = 0) ∧ ∀ᶠ p in atTop, ∀ O, w413139 p O z →
      (∀ s : Fin n → _, O.valuation (∑ k, ev z (s k) * m k) < 1 ↔ ∀ k, (p : MvPolynomial σ ℤ) ∣ s k) ∧
      ∀ a, a ∈ O ↔ ∃ d, ¬ (p : MvPolynomial σ ℤ) ∣ d ∧ ∃ s : Fin n → _, a * ev z d = ∑ k, ev z (s k) * m k := by
  obtain ⟨θ, χ, m, e, i, g⟩ := v418731 r hz
  have dg := Polynomial.degree_eq_natDegree m.ne_zero
  refine ⟨_, _, g, fun s => low hz.1 m (m.irreducible_of_irreducible_map _ _ i) e dg, (no σ χ m i).mono fun p i O h => ?_⟩
  have := h.w532367
  have := Fact.mk h.pr
  let := ZMod.algebra (ResidueField O) p
  lift θ to O using h.int ⟨χ, m, e⟩
  have le : ∀ s : Fin χ.natDegree → _, O.valuation (∑ k, ev z (s k) * θ ^ (k : ℕ)) ≤ 1 := fun s => O.valuation.map_sum_le fun k _ => by
    rw [map_mul, map_pow]; exact mul_le_one' (h.le _) (pow_le_one' (O.valuation_le_one θ) _)
  have mu : ∀ s : Fin χ.natDegree → _, ∑ k, ev z (p * s k) * θ ^ (k : ℕ) = p * ∑ k, ev z (s k) * θ ^ (k : ℕ) := fun s => by
    simp [Finset.mul_sum, mul_assoc]
  have lt : ∀ s : Fin χ.natDegree → _, O.valuation (∑ k, ev z (s k) * θ ^ (k : ℕ)) < 1 → ∀ k, (p : MvPolynomial σ ℤ) ∣ s k := fun s c k => by
    lift z to σ → O using h.mem
    have j := w652441 (f := (aeval (residue O ∘ z)).toRingHom.comp (map (Int.castRingHom (ZMod p)))) (z := residue O ∘ z) fun i => by simp
    rw [← map_natCast C, C_dvd_iff_zmod]
    refine low (a := residue O θ) (φ := (aeval (R := ZMod p) (residue O ∘ z)).toRingHom) (w390991.2 fun P c => h.dvd P ((w768150 z).1 c)) (m.map _) (i h.pr)
      (by rw [Polynomial.eval₂_map, j, w119132, e]; simp) ((m.degree_map _).trans dg) (r := fun k => map _ (s k)) ?_ k
    have := (w119132 z (∑ k, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ)) θ).2 (by simpa [Polynomial.eval₂_finsetSum] using c)
    simpa [Polynomial.eval₂_finsetSum, ← j] using this
  refine ⟨fun s => ⟨lt s, fun c => ?_⟩, fun a => ⟨fun c => ?_, fun ⟨d, n, s, c⟩ => ?_⟩⟩
  · choose t c using c
    simp only [c, mu]
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h.lt (le t)
  · obtain ⟨d, n, s, g⟩ := g a
    obtain ⟨l, d, n, rfl⟩ := WfDvdMonoid.max_power_factor' n (v780494 h.pr).not_isUnit
    refine ⟨d, ‹_›, ?_⟩
    clear n
    induction l generalizing s with
    | zero => exact ⟨s, by simpa using g⟩
    | succ l ih =>
      rw [pow_succ', mul_assoc, map_mul, map_natCast, mul_left_comm] at g
      choose t c using lt s (by
        rw [← g, map_mul, map_mul]; exact mul_lt_one_of_lt_of_le h.lt (mul_le_one' ((O.valuation_le_one_iff _).2 c) (h.le _)))
      simp only [c, mu] at g
      exact ih t (mul_left_cancel₀ (Nat.cast_ne_zero.2 h.pr.ne_zero) g)
  · have := le s
    rwa [← c, map_mul, h.v122109 n, mul_one, O.valuation_le_one_iff] at this
theorem v584265 : ∀ᶠ p in atTop, ∀ O O', w413139 p O z → w413139 p O' z → O = O' :=
  let ⟨_, _, _, _, h⟩ := v383748 r no hz
  h.mono fun _ h O O' a b => ValuationSubring.ext _ _ fun x => ((h O a).2 x).trans ((h O' b).2 x).symm
theorem v777704 {ι : Type} [Fintype ι] [CharZero K'] (r' : w065719 K') [Algebra K' K] {g : ι → K} (hg : LinearIndependent K' g) :
    ∀ᶠ p in atTop, ∀ O, w413139 p O z → ∀ c : ι → K', (∀ i, algebraMap K' K (c i) ∈ O) → O.valuation (∑ i, c i • g i) < 1 →
      ∀ i, O.valuation (algebraMap K' K (c i)) < 1 := by
  classical
  obtain ⟨U, f, hu⟩ := v072991 r'
  have := f.to_subtype
  generalize ((↑) : U → K') = u at hu
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis K' K
  have hw := hu.sumElim_comp ht
  have := fin hz hw
  have e0 : ∀ P, ev (Sum.elim (↑) (algebraMap K' K ∘ u) : T ⊕ U → K) (rename Sum.inr P) = algebraMap K' K (ev u P) := fun P =>
    (aeval_rename ..).trans (RingHom.congr_fun (w201548 (algebraMap K' K) u) P).symm
  have e1 : ∀ P, sumAlgEquiv ℤ T U (rename Sum.inr P) = C P := RingHom.congr_fun ((w652441 (f := (sumAlgEquiv ℤ T U).toRingHom.comp
    (rename Sum.inr).toRingHom) (z := fun i => C (X i)) fun i => by simp).trans (w652441 fun _ => rfl).symm)
  have w586492 : ∀ p O, w413139 p O (Sum.elim (↑) (algebraMap K' K ∘ u) : T ⊕ U → K) → w413139 p (O.comap (algebraMap K' K)) u :=
    fun p O h => (h.v121055 Sum.inr_injective).v663963
  generalize (Sum.elim (↑) (algebraMap K' K ∘ u) : T ⊕ U → K) = w at hw e0 w586492
  obtain ⟨n, m, -, s2, w624511⟩ := v383748 r' no hu
  obtain ⟨n', m', t1, -, w823203⟩ := v383748 r no hw
  choose d d0 s t1 using fun j : ι × Fin n => t1 (m j.2 • g j.1)
  choose e he using fun j => Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have w109557 := w584159 hw.1 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => d0 j)
  generalize ∏ j, d j = D at he w109557
  have w456038 : ∀ x : ι × Fin n → _, ∑ l, ev w (∑ j, rename Sum.inr (x j) * (e j * s j l)) * m' l =
      ev w D * ∑ i, (∑ k, ev u (x (i, k)) * m k) • g i := fun x => by
    simp only [map_sum, map_mul, e0, Finset.sum_mul, Finset.sum_smul, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← t1 j]
    rw [he j, map_mul, mul_smul, Algebra.smul_def (ev u _)]
    ring
  have w475049 : ∀ (x : ι × Fin n → _) (l β), x ⬝ᵥ (fun j => (sumAlgEquiv ℤ T U (e j * s j l)).coeff β) =
      (sumAlgEquiv ℤ T U (∑ j, rename Sum.inr (x j) * (e j * s j l))).coeff β := fun x l β => by
    simp only [map_sum, map_mul _ (rename _ _), e1, coeff_sum, coeff_C_mul, dotProduct]
  choose δ δ0 hδ using v015178 (A := fun (b : _ × _) j => (sumAlgEquiv ℤ T U (e j * s j b.1)).coeff b.2) fun x h => funext fun j =>
    s2 _ (Fintype.linearIndependent_iff.1 hg _ ((mul_eq_zero.1 ((w456038 x).symm.trans (Finset.sum_eq_zero fun l _ => by
      rw [(map_eq_zero_iff _ (sumAlgEquiv ℤ T U).injective).1 (MvPolynomial.ext _ _ fun β => (w475049 x l β).symm.trans (h (l, β))),
        map_zero, zero_mul]))).resolve_left w109557) j.1) j.2
  filter_upwards [w683317 hz hw, w624511, w823203, eventually_all.2 fun j => v253188 (δ0 j)] with p h w624511 w823203 nn O h' c w871141 v i
  replace h := h O h'
  obtain ⟨w624511, w886459⟩ := w624511 _ (w586492 p O h)
  choose a a0 x hx using fun i => (w886459 (c i)).1 (w871141 i)
  choose b hb using fun j => Finset.dvd_prod_of_mem a (Finset.mem_univ j)
  have w160042 := mt ((v780494 h.pr).dvd_finsetProd_iff (S := Finset.univ) a).1 fun ⟨j, _, c⟩ => a0 j c
  generalize ∏ j, a j = A at hb w160042
  have w303567 : ∀ i, ∑ k, ev u (b i * x i k) * m k = ev u A * c i := fun i => by
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← hx i]
    rw [hb i, map_mul]
    ring
  have w824431 := ((w823203 O h).1 _).1 ((congrArg _ (w456038 fun j => b j.1 * x j.1 j.2)).trans_lt (by
    simp only [w303567, mul_smul, ← Finset.smul_sum]
    rw [Algebra.smul_def, ← e0, map_mul, map_mul]
    exact ((mul_le_of_le_one_left' (h.le _)).trans (mul_le_of_le_one_left' (h.le _))).trans_lt v))
  have := (w624511 fun k => b i * x i k).2 fun k => ((v780494 h.pr).dvd_or_dvd (hδ (i, k) p (fun j => b j.1 * x j.1 j.2) fun l => by
    rw [w475049]
    exact (C_dvd_iff_dvd_coeff _ _).1 (by simpa only [map_natCast] using map_dvd (sumAlgEquiv ℤ T U) (w824431 l.1)) _)).resolve_right (nn _)
  rwa [w303567, map_mul, (w586492 p O h).v122109 w160042, one_mul, w075560] at this
omit hz [Finite σ] in
theorem w215020 [CharZero K'] (r' : w065719 K') (α : K →+* K') : ∀ᶠ p in atTop, p.Prime → (W K' p).comap α = W K p := by
  obtain ⟨f, b⟩ := w718644 r
  obtain ⟨f', b'⟩ := w718644 r'
  exact ((w500014 b' (b.1.map' (f := α.toIntAlgHom) α.injective)).and (v584265 r no b)).mono fun p h q =>
    h.2 _ _ (w413139.v663963 (α := α) (h.1 _ (w648733 r' q))) (w648733 r q)
end w740347.w196953.M
