import P.M17130
import P.M02833

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w459039
open w810138.w250134 MvPolynomial Filter Topology

theorem w968813 {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : w250134.w046834 K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (w216463 : IntermediateField K L)
    [FiniteDimensional K w216463] (hO : w250134.Over j π O) (w494166 : w250134.Over j π O') :
    ∃ ι : w216463 →ₐ[K] L, ∀ a : w216463, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.w739387 hF hπ hn hq
  have d' := w494166.w739387 hF hπ hn hq
  by_contra hn
  have : ∀ ι : w216463 →ₐ[K] L, ∃ s : w216463, (∀ σ : w216463 →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : w216463, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : w216463, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.v663963 ι).w495707 (d'.v663963 w216463.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := w925374 (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact w868482 _ m)
    have e : (((a - m)⁻¹ : w216463) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (w868482 _ m))
  choose s s1 s2 w624511 using this
  let x : w216463 := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := w170923 (K := K) O' fun i =>
    hO.w118672 hF hπ w494166 (v616541 O.toSubring (fun g => by
      have l : O.valuation (w250134.w398963 w216463 g x) < 1 := by
        simp only [x, map_prod]; exact w007649 (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have w079641 := d.v049081 (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ w079641 zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => w624511 i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.v585129] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem w157585 {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem w162647 {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev w219224 (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def w630743 (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (w219224 L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (w219224 L) →ₐ[w219224 L] L).toRingHom
abbrev v575289 (T : Fin (n + 1) → L) : IntermediateField (w219224 L) L := IntermediateField.adjoin (w219224 L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem w362119 (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : w250134.Over (w059768 T) (X 0) O) :
    w250134.Over (w630743 T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    w616424 ((w065117 hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : w219224 L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact w503897 O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have w512553 : ∀ i, w630743 T (X i) = T i := fun i => by simp [w630743]
  have hm : ∀ x, w630743 T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [w630743] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, w512553]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (w630743 T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, w512553]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := w157585 x
  have l' : O.valuation (w630743 T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (w219224 L) →+* O :=
    ((w630743 T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (w219224 L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (w162647 ((h _).2.1 ?_))
  have e : w630743 T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (w219224 L)) c)) = w059768 T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (w219224 L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem w987059 (hT : AlgebraicIndependent ℚ T) : w250134.w046834 (v575289 T) (w630743 T) := by
  have hj : Function.Injective (w630743 T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨w630743 T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (w630743 T)).symm))
theorem w063855 {b : L} (h : b ∈ v436134 T) : b ∈ v575289 T :=
  (IntermediateField.adjoin_le_iff (T := (v575289 T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (w219224 L) (Set.range T) hx) h
theorem w795168 (σ : L ≃ₐ[v436134 T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem w475558 {O : ValuationSubring L} (h : w250134.Over (w059768 T) (X 0) O) (σ : L ≃ₐ[v436134 T] L) :
    w250134.Over (w059768 T) (X 0) (v132842 O σ) := fun x => by
  have e : σ (w059768 T x) = w059768 T x := σ.commutes ⟨_, w713358 _ (w176578 T) x⟩
  have m : ∀ y, y ∈ v132842 O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem v233583 [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (v436134 T) L)
    [FiniteDimensional (v436134 T) E] {O : ValuationSubring L} (hO : w250134.Over (w059768 T) (X 0) O) (σ : L ≃ₐ[v436134 T] L) :
    ∃ d : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[v436134 T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (v575289 T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := v436134 T) x)
    let f : v436134 T →+* v575289 T := (algebraMap (v436134 T) L).codRestrict (v575289 T) fun b => w063855 b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (v436134 T) E
  let S : Set L := Set.range fun p : (E →ₐ[v436134 T] L) × Fin (Module.finrank (v436134 T) E) => p.1 (b p.2)
  have : FiniteDimensional (v575289 T) (IntermediateField.adjoin (v575289 T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[v436134 T] L) a, ι a ∈ IntermediateField.adjoin (v575289 T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (v575289 T) S).algebraMap_mem ⟨_, w063855 (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := w968813 (w987059 hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (v575289 T) S) (w362119 hT.1 (w475558 hO σ)) (w362119 hT.1 hO)
  obtain ⟨g₀, hg⟩ := w386903 _ ι₁
  let σ₀ : L ≃ₐ[v436134 T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, w063855 x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (v575289 T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem w348245 : w964849 := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[v436134 T] L) → (E →ₐ[v436134 T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[v436134 T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = v163401 E σ ∧ ι' = v163401 E σ'
  have w419095 : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[v436134 T] L) → (E →ₐ[v436134 T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := w386903 E ι
    have e₁ : ι = v163401 E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, w015032, w741447⟩ := v233583 hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), w741447, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (w795168 _ (w795168 _ ha)), σ.apply_symm_apply, ← w015032 a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, w015032 a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, w196036, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, w196036 ι₀⟩
  · rw [← AlgHom.card (v436134 T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, w379032, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ w379032]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, w379032, w196036, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) w379032]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (w419095 _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (w196036 ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (w196036 ι₀ a).symm, w419095 _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end w810138.w527224.w459039
