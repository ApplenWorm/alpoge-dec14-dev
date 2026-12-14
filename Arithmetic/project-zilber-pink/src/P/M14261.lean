import P.M29571

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138.w250134 MvPolynomial
open w299695 (w524132 w731930 Le)
variable {ι σ F : Type} [Fintype ι]

theorem w919638 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem w655513 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem w905297 [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (w655513 h hμ)
  simp only [w270506, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem w801144 {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : w418758 f D B) :
    w418758 (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := w172155.v527400 _ f D B h
  refine (w418758.v078602 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w919638 h1)) h.v479103)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (w655513 h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.v479103
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem w118080 {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem w704880 [IsAlgClosed F] (h : w151962 Y Z z I P) (hY : w524132 Y) (m : Fintype.card ι ≤ Y) (w512847 : w731930 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, w943200 Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := w036596.w444260 ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, w000881⟩ := (w632775.v750528 _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (w059768 T f) = w059768 (z ∘ I) f := fun f => by
    rw [w576856, w921950 ev (w113124 T), funext w000881]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [w698297, w236568, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have w828684 : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, w943200 Y (l j) := fun j => w839864 (h.sz j) _
  have w652651 : ∀ j, w059768 (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (w828684 j)
    (h.ind _ ((sl j).mono ((w299695.w765902 20 Y).trans w512847)) e)
  have w864910 : ∀ j, w059768 T (l j) ≠ 0 := fun j e => w652651 j (by rw [← vj, e, v767216])
  have w097175 := fun j => Polynomial.monic_integralNormalization (w828684 j)
  have w225860 : ∀ j, ((U (P j)).integralNormalization.map (w059768 T)).natDegree = (U (P j)).natDegree := fun j =>
    ((w097175 j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a w435247 a1 a2 using fun j => (w632775.v750528 _ L T hT F).2 ev _ (w059768 (z ∘ I) (l j) * z j) ((w097175 j).map (w059768 T))
    (fun k => w036596.w864645 _ (w113124 T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (w097175 j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((w698297 (z ∘ w802353 I j) _).symm.trans (h.root j)))
  have ha : ∀ j, w357067 T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (w142950 (w538570 (Y * Y)) ((w097175 j).map (w059768 T)) (a1 j) fun k hk => by
    rw [w225860] at hk ⊢
    have := w575865 (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact w357067.v185148 (((w839864 (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((w488775.w504903 Y).pow (by omega)).2))).mono le_rfl
    ((w488775.v284890 ((w225860 j).trans_le (w575865 (h.sz j)))).mul (w488775.w504903 _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = w059768 T (l j) * ζ j := ⟨fun j => a j / w059768 T (l j), fun j =>
    (mul_div_cancel₀ _ (w864910 j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (w698297 (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (w864910 _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have w779527 : ∀ j, w059768 T (∏ i, l i) * ζ j = w059768 T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, w357067 T (w059768 T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (w357067.v227210 s fun i _ => w357067.v185148 (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((w488775.w504903 Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (w059768 T (∏ i, l i)) fun j => w059768 T (∏ i, l i) * ζ j
  have hb : ∀ o, w357067 T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((w488775.w504903 _).le (by omega))) fun j => (show b (some j) = _ from w779527 j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = w059768 (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [w921950 ev fun o => (hb o).w564880, ← w905297 _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (w779527 j)).trans ?_)
    rw [v939105 ev (hl _).w564880 (w435247 j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [w905297 _ _ le_rfl, e, mul_zero, v767216, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => w652651 i))
  have d := (w172155.v527400 _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (v436134 T) (IntermediateField.adjoin (v436134 T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have w148712 : ∀ f, w059768 T f ∈ IntermediateField.adjoin (v436134 T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, w713358 _ (w176578 T) f⟩ : v436134 T)
  have w747348 : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have w583709 : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .v458496 (by omega)
  have := v783589.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (w077934 h.ind w000881) ((w357067.comp (w801144 s) (w538570 _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((w488775.v284890 le_rfl).pow m).mul (w488775.w504903 Y)).mul ((w488775.w504903 _).pow le_rfl)).2))
    ((w827130 (w713358 _ (Option.rec (w148712 _) fun j => (show b (some j) = _ from w779527 j) ▸ mul_mem (w148712 _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (w118080 a (fun j => ⟨_, ((w097175 j).map (w059768 T)).ne_zero, (w225860 j).trans_le (w575865 (h.sz j)),
        fun k => ⟨⟨_, w036596.w864645 (v436134 T) (w176578 T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((w747348 hY).trans w512847) ((w583709 hY).trans w512847) (by rw [key f Y d, e, mul_zero])
  rw [w905297 _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => w864910 i))

end w056784.w023567
