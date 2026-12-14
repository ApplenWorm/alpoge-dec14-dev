import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w868587

variable {K : Type} [Field K] [CharZero K]

theorem w968506 {g g' : ℕ} {σ : Type} {τ : σ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g τ x) : w854558 g' τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, ((w951798 _ σ g g' H H).1 h hb), h0⟩

theorem w696035 {K' : Type} [Field K'] (f : K →+* K') {g : ℕ} {σ : Type} {τ : σ → K}
    {x : K} (hx : w854558 g (f ∘ τ) (f x)) : w854558 g τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  have : f (aeval (fun o : Option σ => o.elim x τ) H) = aeval (fun o : Option σ =>
      o.elim (f x) (f ∘ τ)) H := by
    rw [show (fun o : Option σ => o.elim (f x) (f ∘ τ)) = f.toIntAlgHom ∘ (fun o : Option σ =>
        o.elim x τ) by
      funext o; cases o <;> rfl]
    change f.toIntAlgHom _ = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [h0] at this
  exact f.injective (by rw [this, map_zero])


theorem w236634 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w034423 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
    (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w932599 {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ)
    :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

theorem w953874 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

theorem w107786 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem w108574 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w375681 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) : v992012 (k *
    g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem w721177 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s,
    v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i) :=
  (w951798 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem w775209 {n : ℕ} (τ : Fin n → K) (P : MvPolynomial (Fin n) ℤ) : aeval τ P ∈ ring τ :=
    by
  show _ ∈ Algebra.adjoin ℚ (Set.range τ)
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem w555569 {σ κ : Type} [Field κ] [CharZero κ] (l : σ) (c : MvPolynomial σ ℤ)
    (h : (X l : MvPolynomial σ κ) ∣ MvPolynomial.map (algebraMap ℤ κ) c) : (X l : MvPolynomial σ
        ℤ) ∣ c := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext m
  have := congrArg (fun p : MvPolynomial σ κ => p.coeff m) h
  by_cases hm : Finsupp.single l 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm]; rfl
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_map] at this
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
    have h0 : (algebraMap ℤ κ) (c.coeff m) = 0 := by simpa using this
    have : c.coeff m = 0 := by simpa using h0
    simpa using this

theorem w717605 {ι : Type} [Finite ι] (y : ι → K) (hy : gen y = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  refine IntermediateField.fg_def.2 ⟨Set.range y, Set.finite_range y, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, bot_sup_eq,
      IntermediateField.restrictScalars_top]
  exact hy

theorem w288847 (s : Set K) :
    (Algebra.adjoin (⊥ : IntermediateField ℚ K) s).restrictScalars ℚ = Algebra.adjoin ℚ s := by
  rw [Algebra.Subalgebra.restrictScalars_adjoin]
  refine sup_eq_right.mpr ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp c.2
  show (c : K) ∈ _
  rw [← hr]; exact Subalgebra.algebraMap_mem _ r

theorem w331126 {n : ℕ} {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) := by
  have hind := w439130.v875870.w677755.w312713 hτ.1 l
  have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsAlgebraic.of_finite _ _
  have w105903 : AlgebraicIndependent (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) :=
    hind.extendScalars _
  refine (w105903.isTranscendenceBasis_iff_isAlgebraic).2 ⟨fun z => ?_⟩
  have h1 : IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) z := hτ.isAlgebraic.isAlgebraic z
  rw [← IntermediateField.isAlgebraic_adjoin_iff,
    ← w439130.v875870.w677755.w494704 τ l,
        IntermediateField.isAlgebraic_adjoin_iff,
    ← w288847] at h1
  exact h1

theorem v523684 {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w153433 τ θ W) :
    0 < (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ∧
    (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ W.natDegree ∧
    Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range τ))
        θ)) ≠ 0 ∧
    ∀ x, x = ∑ i : Fin (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) *
      ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
        Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range
            τ)) θ))) := by
  classical
  set L := IntermediateField.adjoin ℚ (Set.range τ) with w842274
  have w781119 : ∀ i, τ i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  let φ : MvPolynomial (Fin n) ℤ →+* L := (MvPolynomial.aeval (fun i => (⟨τ i,
      w781119 i⟩ : L))).toRingHom
  have hφ : (algebraMap L K).comp φ = (aeval τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  have w144036 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have w295639 : (W.map φ).Monic := hW.1.map φ
  have w257143 : IsIntegral L θ := ⟨W.map φ, w295639, w144036⟩
  have w795580 : (minpoly L θ).natDegree ≤ W.natDegree := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd L θ w144036) w295639.ne_zero
    rwa [hW.1.natDegree_map] at this
  have htop : IntermediateField.adjoin L {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top,
        eq_top_iff,
      ← hW.2.2.2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rcases o with _ | j
    · show θ ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_right : IntermediateField.adjoin ℚ {θ} ≤ L ⊔ _)
          (IntermediateField.mem_adjoin_simple_self ℚ θ)
    · show τ j ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_left : L ≤ L ⊔ _) (w781119 j)
  have hadj : Algebra.adjoin L {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w257143.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop w257143 hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen w257143 hadj
  have hdim : pb.dim = (minpoly L θ).natDegree := PowerBasis.ofAdjoinEqTop_dim w257143 hadj
  have : FiniteDimensional L K := pb.finite
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨minpoly.natDegree_pos w257143, w795580,
    (Algebra.IsSeparable.isSeparable L θ).aeval_derivative_ne_zero (minpoly.aeval L θ), fun x => ?_⟩
  conv_lhs => rw [← pb.basis.traceDual.sum_repr x]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply,
    PowerBasis.coe_basis, hgen, Algebra.smul_def, IntermediateField.algebraMap_apply]
  simp

theorem w408961 {n : ℕ} (τ : Fin n → K) : ∃ φ : MvPolynomial (Fin n) ℤ →+*
    IntermediateField.adjoin ℚ (Set.range τ),
    (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K).comp φ = (aeval τ).toRingHom := by
  have w781119 : ∀ i, τ i ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  refine ⟨(MvPolynomial.aeval (fun i => (⟨τ i,
      w781119 i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).toRingHom, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

theorem w667719 {σ A : Type} [CommRing A] (v : Option σ → A) (R : MvPolynomial (Option σ) ℤ) :
    aeval v R = Polynomial.eval₂ (aeval (v ∘ some)).toRingHom (v none) (optionEquivLeft ℤ σ R) := by
  have h : (aeval v).toRingHom =
      (Polynomial.eval₂RingHom (aeval (v ∘ some)).toRingHom (v none)).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (_ | s) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun f => f R) h

theorem w568469 {σ : Type} {τ : σ → K} {b : ℕ} (hb : 1 ≤ b) : w854558 b τ 0 :=
  ⟨X none, X_ne_zero _, w236634 hb (w034423 _), by simp⟩

theorem w344091 (N k : ℕ) : v992012 (N + 2 ^ N) (MvPolynomial.esymm (Fin N) ℤ k) := by
  classical
  rw [MvPolynomial.esymm]
  have h := (w721177 (g := N) (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t ht => by
      have := (w721177 (g := 1) t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => w034423 i).2
      refine w236634 ?_ this
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega).1
  refine w236634 ?_ h
  have : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card ≤ 2 ^ N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow N k
  omega

theorem w309411 {G : ℕ → ℕ} (w080602 : v074912.v602443 G) (hG : w767388 G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w153433 τ θ W) (w703229 : w596923 (G g) W) (j : ℕ) :
    w854558 (G^[4] g) τ ((minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff j : K) := by
  classical
  obtain ⟨hpos, w795580, -, -⟩ := v523684 hW
  obtain ⟨φ, hφ⟩ := w408961 τ
  have hN : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ G g :=
      w795580.trans w703229.1
  have h1 : 1 ≤ G^[4] g := by have := hG.w877084 4 g; omega
  by_cases hj : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]; simpa using w568469 (τ := τ) h1
  rw [not_lt] at hj
  have w188311 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  have w815787 := minpoly.monic w188311
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with w799076
  set N := P.natDegree with w902749
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let f : IntermediateField.adjoin ℚ (Set.range τ) →+* AlgebraicClosure K :=
    ι.comp (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K)
  have w257143 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have hdvd : P.map f ∣ (W.map φ).map f := Polynomial.map_dvd f (minpoly.dvd _ θ w257143)
  have w206206 : (P.map f).natDegree = N := Polynomial.natDegree_map f
  have hsplit : (P.map f).Splits := IsAlgClosed.splits _
  have hcard : (P.map f).roots.card = N :=
      by rw [← w206206]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hcoeff : (P.map f).coeff j = (-1) ^ (N - j) * (P.map f).roots.esymm (N - j) := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits hsplit (by rw [w206206]; exact hj), w206206,
      (w815787.map f).leadingCoeff, one_mul]
  let r : Fin (P.map f).roots.toList.length → AlgebraicClosure K := (P.map f).roots.toList.get
  have hr : Multiset.map r Finset.univ.val = (P.map f).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : (P.map f).roots.toList.length = N := by rw [Multiset.length_toList, hcard]
  have hcomp : f.comp φ = (aeval (ι ∘ τ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro i
      have := congrArg (fun h => ι (h (X i))) hφ
      simpa [f] using this
  have w432456 : ∀ i, W.eval₂ (aeval (ι ∘ τ)).toRingHom (r i) = 0 := fun i => by
    have hmem : r i ∈ (P.map f).roots := by rw [← Multiset.mem_toList]; exact List.get_mem _ _
    have h0 : Polynomial.eval (r i) (P.map f) = 0 :=
        (Polynomial.mem_roots (w815787.map f).ne_zero).1 hmem
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
    rwa [Polynomial.map_map, hcomp, Polynomial.eval_map] at h2
  have hb1 : 2 * G g + 1 ≤ G^[3] g := by
    have h2g : 2 ≤ G^[1] g := by
      have := hG.w188650 g; simp only [Function.iterate_one]; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.v904578 (i := 1) h2g le_rfl
    exact hG.v707039 h2 (by have := hG.w877084 2 g; omega)
  have hrs : ∀ i, w854558 (G^[3] g) (ι ∘ τ) (r i) := fun i => by
    refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
    · intro h; apply hW.1.ne_zero
      have := congrArg (optionEquivLeft ℤ (Fin n)) h
      simpa using this
    · refine w236634 hb1 ((w951798 (Fin n) (Fin n) (G g) (G g) 0
        0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_)
      rw [AlgEquiv.apply_symm_apply]; exact w703229
    · rw [w667719, AlgEquiv.apply_symm_apply]
      exact w432456 i
  have hind : AlgebraicIndependent ℚ (ι ∘ τ) :=
    hτ.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) (RingHom.injective _)
  let E' : w198150 := { K := AlgebraicClosure K, τ := Fin n, y := ι ∘ τ, indep := hind }
  have hbe : (P.map f).roots.toList.length + 2 ^ (P.map f).roots.toList.length ≤ G^[3] g := by
    rw [hlen]
    have h2 : 2 ^ N ≤ G^[2] g := hG.w089393 (i := 1) hN
    exact hG.v707039 (hG.up (i := 1) hN (by norm_num)) h2
  have hq := (w080602.2.1 E' (G^[3] g) (Fin (P.map f).roots.toList.length)).1 r (ι (P.coeff j : K))
      hrs
    ⟨C ((-1) ^ (N - j)) * MvPolynomial.esymm (Fin (P.map f).roots.toList.length) ℤ (N - j), 1, ?_,
        ?_,
      by simp, ?_⟩
  · rw [← Function.iterate_succ_apply' G 3 g] at hq
    exact w696035 ι hq
  · exact w236634 (by omega) (w108574 (w932599 (g := 0) ((-1) ^ (N - j)) (by simp [Int.natAbs_pow]))
      (w344091 _ (N - j)))
  · simpa using w932599 (σ := Fin (P.map f).roots.toList.length) (g := G^[3] g) 1
      (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · have : ι (P.coeff j : K) = (P.map f).coeff j := by rw [Polynomial.coeff_map]; rfl
    rw [map_one, one_mul, this, hcoeff, map_mul, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    simp

theorem w204273 {L : Type} [Field L] [Algebra L K] {θ : K} (hθ : IsIntegral L θ) (i :
    ℕ) :
    (minpolyDiv L θ).coeff i = ∑ m ∈ Finset.range ((minpoly L θ).natDegree - i),
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m := by
  suffices h : ∀ k i, (minpoly L θ).natDegree - i = k → (minpolyDiv L θ).coeff i =
      ∑ m ∈ Finset.range k,
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m from h _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Finset.sum_range_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := natDegree_minpolyDiv_lt (R := L) hθ
    omega
  | succ k ih =>
    intro i hi
    rw [coeff_minpolyDiv, ih (i + 1) (by omega), Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, show i + 1 + (m + 1) = i + 1 + 1 + m by omega]
    ring

theorem w600972 {L : Type} [Field L] [Algebra L K] {θ : K} (hpos : 0 < (minpoly L
    θ).natDegree) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly L θ)) =
        ∑ j ∈ Finset.range (minpoly L θ).natDegree,
      ((j : K) + 1) * algebraMap L K ((minpoly L θ).coeff (j + 1)) * θ ^ j := by
  rw [Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_derivative_lt (by omega))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul]
  simp only [map_add, map_natCast, map_one]
  ring

theorem w223354 {d g : ℕ} (X : w931289 d) (hy : X.w889322 g X.y) : w678714 g X.τ := by
  refine ⟨X.basis.1, ?_, d + 2, hy.1, X.y, hy.2, X.top⟩
  have hinj : Function.Injective X.T := fun a b h => X.basis.1.injective (by simp [h])
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem w916673 {n : ℕ} {z : Fin n →
    K} {O : ValuationSubring K} (hO : w032380 O z) {ρ : K}
    (hρ : IsIntegral (ring z) ρ) : ρ ∈ O := by
  let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := fun q => by simpa using hO.1 q }
  have hle : ring z ≤ S := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hO.2 j)
  let φ : ring z →+* O :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : IsIntegral O ρ := IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hρ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]
  exact y.2

theorem v410607 {S : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hS : ∀ j,
    p.coeff j ∈ S)
    {t : K} (ht : p.eval t = 0) : IsIntegral S t := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap S K)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hS j⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, ht]⟩

theorem w564060 {n : ℕ} (τ : Fin n → K) (l : Fin n) (P : MvPolynomial (Fin n) ℤ) (e : ℕ)
    (h : P.degreeOf l ≤ e) (hτ : τ l ≠ 0) :
    aeval τ P * (τ l)⁻¹ ^ e ∈ ring (Function.update τ l (τ l)⁻¹) := by
  classical
  have hmem : ∀ j, j ≠ l → τ j ∈ ring (Function.update τ l (τ l)⁻¹) := fun j hj => by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨j, rfl⟩
    rwa [Function.update_of_ne hj] at this
  have hinv : (τ l)⁻¹ ∈ ring (Function.update τ l (τ l)⁻¹) := by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨l, rfl⟩
    rwa [Function.update_self] at this
  rw [P.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  have w789970 : a l ≤ e := (monomial_le_degreeOf l ha).trans h
  rw [aeval_monomial, Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have h1 : (τ l)⁻¹ ^ e = (τ l)⁻¹ ^ (e - a l) * (τ l)⁻¹ ^ a l := by rw [← pow_add,
      Nat.sub_add_cancel w789970]
  have h2 : τ l ^ a l * (τ l)⁻¹ ^ a l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ, one_pow]
  have key : algebraMap ℤ K (P.coeff a) * (τ l ^ a l * ∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ e
      = algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
          (τ l)⁻¹ ^ (e - a l) := by
    rw [h1]
    linear_combination (algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ (e - a l)) * h2
  rw [key]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.pow_mem _ hinv _)
  · rw [eq_intCast]; exact intCast_mem _ _
  · exact Subalgebra.prod_mem _ fun j hj =>
      Subalgebra.pow_mem _ (hmem j (Finset.ne_of_mem_erase hj)) _

theorem w416916 {n : ℕ} {τ : Fin n →
    K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w153433 τ θ W) : IsIntegral (ring τ) θ := by
  refine v410607 (p := W.map (aeval τ).toRingHom) (hW.1.map _) (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]; exact w775209 τ _
  · rw [Polynomial.eval_map]; exact hW.2.1

theorem w340787 {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w153433 τ θ W) {D : ℕ} (hD : ∀ k,
        (W.coeff k).totalDegree ≤ D) (l : Fin n) (hτ : τ l ≠ 0) :
    IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D) := by
  have hm := hW.1.map (aeval τ).toRingHom
  refine v410607 (p := (W.map (aeval τ).toRingHom).scaleRoots ((τ l)⁻¹ ^ D))
    ((Polynomial.monic_scaleRoots_iff _).2 hm) (fun j => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots, hW.1.natDegree_map, Polynomial.coeff_map, ← pow_mul]
    refine w564060 τ l _ _ ?_ hτ
    by_cases hj : j < W.natDegree
    · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((hD j).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    · rcases (not_lt.mp hj).eq_or_lt with h | h
      · rw [← h, hW.1.coeff_natDegree]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  · have h0 : Polynomial.eval₂ (RingHom.id K) θ (W.map (aeval τ).toRingHom) = 0 := by
      rw [← Polynomial.eval, Polynomial.eval_map]; exact hW.2.1
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := (τ l)⁻¹ ^ D) h0
    rw [Polynomial.eval, mul_comm]; exact this

theorem w135155 (w758293 : w850248.w657585) {d : ℕ} (X : w931289 d) {x : X.K} (hx : IsIntegral
    (ring X.τ) x)
    (g : ℕ) (w937357 : ∀ l O, w900403 X.τ l O → x / X.τ l ^ g ∈ O) (l : Fin X.n) :
    IsIntegral (ring (Function.update X.τ l (X.τ l)⁻¹)) (x / X.τ l ^ g) := by
  classical
  set τ' := Function.update X.τ l (X.τ l)⁻¹ with hτ'
  have hind : AlgebraicIndependent ℚ τ' :=
    w439130.v875870.w677755.w312713 X.basis.1 l
  by_contra hni
  have w940227 : ¬ IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range τ')) (x / X.τ
      l ^ g) := by
    intro h; apply hni
    have : IsIntegral ((Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range
        τ')).restrictScalars ℚ)
      (x / X.τ l ^ g) := h
    rwa [w288847] at this
  have hfg := w717605 X.y X.top
  have hbasis := w331126 X.basis l
  obtain ⟨q, v, R, B, e, hq, w573381, w008990, hR, hB, -, w896707, -⟩ := w758293 X.K ⊥ hfg X.n τ' hbasis _ w940227
  have w551013 : ∀ r ∈ R, v r ≤ 1 := fun r hr => w896707 r ((hB r).2 (isIntegral_algebraMap (x := (⟨r,
      hr⟩ : R))))
  have w094685 : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have w724196 : ∀ p, v (MvPolynomial.aeval τ' p) ≤ 1 := fun p => w551013 _ ((hR _).2 ⟨p, 1, w094685,
      by simp⟩)
  have hunit : ∀ c, ¬ q ∣ c → v (MvPolynomial.aeval τ' c) = 1 := fun c hc => by
    have hc0 : MvPolynomial.aeval τ' c ≠ 0 := fun h0 => hc (by
      rw [hbasis.1 (h0.trans (map_zero _).symm)]; exact dvd_zero q)
    have h1 := w724196 c
    have h2 : v (MvPolynomial.aeval τ' c)⁻¹ ≤ 1 :=
      w551013 _ ((hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hc0]⟩)
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hc0))).1 h2)
  have hequiv := Valuation.isEquiv_valuation_valuationSubring v
  have hC : ∀ r : ℚ, (r : X.K) ∈ v.valuationSubring := fun r => by
    have := w724196 (MvPolynomial.C (algebraMap ℚ (⊥ : IntermediateField ℚ X.K) r))
    rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply, eq_ratCast] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have w760220 : ∀ j, τ' j ∈ v.valuationSubring := fun j => by
    have := w724196 (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have hρ : x / X.τ l ^ g ∈ v.valuationSubring := by
    by_cases w329053 : q ∣ MvPolynomial.X l
    · refine w937357 l _ fun h => ⟨⟨hC, w760220⟩, ?_, fun c _ hc => ?_⟩
      · obtain ⟨r, hr⟩ := w329053
        have h1 : v (τ' l) ≤ v (MvPolynomial.aeval τ' q) := by
          have : τ' l = MvPolynomial.aeval τ' q * MvPolynomial.aeval τ' r := by
            rw [← map_mul, ← hr, MvPolynomial.aeval_X]
          rw [this, map_mul]; exact mul_le_of_le_one_right' (w724196 r)
        exact hequiv.lt_one_iff_lt_one.1 (h1.trans_lt w008990)
      · obtain ⟨u, hu, w396826⟩ := MvPolynomial.dvd_X_iff_exists.1 w329053
        have hqX : q = u • MvPolynomial.X l := by
          rcases w396826 with h | h
          · exact absurd (h ▸ hu.map MvPolynomial.C) hq.not_isUnit
          · exact h
        have w984751 : (MvPolynomial.X l : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) ∣ q :=
          ⟨MvPolynomial.C u, by rw [hqX, MvPolynomial.smul_eq_C_mul, mul_comm]⟩
        have hnd : ¬ q ∣ MvPolynomial.map (algebraMap ℤ (⊥ : IntermediateField ℚ X.K)) c :=
          fun hd => hc (w555569 l c (dvd_trans w984751 hd))
        have := hunit _ hnd
        rw [MvPolynomial.aeval_map_algebraMap] at this
        exact hequiv.eq_one_iff_eq_one.1 this
    · have hl : v (τ' l) = 1 := by
        have := hunit (MvPolynomial.X l) w329053
        rwa [MvPolynomial.aeval_X] at this
      have w642605 : v (X.τ l) = 1 := by
        have : τ' l = (X.τ l)⁻¹ := Function.update_self _ _ _
        rw [this, map_inv₀] at hl; exact inv_eq_one.1 hl
      have w538510 : x ∈ v.valuationSubring := by
        refine w916673 (z := X.τ) ⟨hC, fun j => ?_⟩ hx
        by_cases hj : j = l
        · subst hj; exact (v.mem_valuationSubring_iff _).2 w642605.le
        · have : τ' j = X.τ j := Function.update_of_ne hj _ _
          rw [← this]; exact w760220 j
      rw [Valuation.mem_valuationSubring_iff] at w538510 ⊢
      rw [map_div₀, map_pow, w642605, one_pow, div_one]; exact w538510
  rw [Valuation.mem_valuationSubring_iff] at hρ
  exact absurd w573381 (not_lt.mpr hρ)

theorem w305807 {n : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) {x θ : K}
    (hx : IsIntegral (ring τ) x) (hθ : IsIntegral (ring τ) θ) {g D : ℕ}
    (hxl : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (x / τ l ^ g))
    (w567970 : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D)) (i : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℚ, aeval τ P =
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ i) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) ∧ ∀ l, P.degreeOf l ≤ g + i * D := by
  classical
  have w869306 : ∀ {z : Fin n → K} {ρ : K}, IsIntegral (ring z) ρ → ∀ O : ValuationSubring K,
      (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (∀ i, z i ∈ O) → ρ ∈ O :=
    fun hρ O h1 h2 => w916673 ⟨fun q => by simpa using h1 q, h2⟩ hρ
  have ht := w439130.v875870.w677755.w399840 hτ
    (L := IntermediateField.adjoin ℚ (Set.range τ)) rfl (w869306 (hx.mul (hθ.pow i)))
  rw [Algebra.adjoin_range_eq_range_aeval] at ht
  obtain ⟨P, hP⟩ := ht
  refine ⟨P, hP, fun l => ?_⟩
  apply w439130.v875870.w677755.w196575 hτ l
  have hL' : IntermediateField.adjoin ℚ (Set.range τ) =
      IntermediateField.adjoin ℚ (Set.range (Function.update τ l (τ l)⁻¹)) :=
    (w439130.v875870.w677755.w494704 τ l).symm
  have hc : (τ l)⁻¹ ^ (g + i * D) ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin ℚ (Set.range τ) (Set.mem_range_self l))) _
  have hf : (x / τ l ^ g) * (θ * (τ l)⁻¹ ^ D) ^ i =
      (⟨_, hc⟩ : IntermediateField.adjoin ℚ (Set.range τ)) • (x * θ ^ i) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, div_eq_mul_inv, ← inv_pow]
    ring
  have := w439130.v875870.w677755.w399840
    (w439130.v875870.w677755.w312713 hτ l) hL'
    (w869306 ((hxl l).mul ((w567970 l).pow i)))
  rw [hf, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at this
  exact this

theorem w136196 {G : ℕ → ℕ} (w080602 : v074912.v602443 G) (hG : w767388 G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w153433 τ θ W) (w703229 : w596923 (G g) W) (hθ : w854558 (G g) τ θ) :
    ∃ k ≤ G g, ∃ δ : Fin k → K, (∀ i, w854558 (G^[6] g) τ (δ i)) ∧ ∀ x, x = ∑ i : Fin k,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) * δ i := by
  classical
  obtain ⟨hpos, w795580, hD0, w354342⟩ := v523684 hW
  have w188311 : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with w799076
  set N := P.natDegree with w902749
  have hN : N ≤ G g := w795580.trans w703229.1
  refine ⟨N, hN, fun i => (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
    Polynomial.aeval θ (Polynomial.derivative P), fun i => ?_, w354342⟩
  let w : Option (Fin (N + 1)) → K := fun o =>
    o.elim θ fun j => algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff j)
  have w604278 : 4 * N + 1 ≤ G^[4] g := by
    have a1 : N + N ≤ G^[2] g := hG.v707039 (i := 1) hN hN
    have a2 : (N + N) + (N + N) ≤ G^[3] g := hG.v707039 a1 a1
    have a0 : 1 ≤ G^[3] g := by have := hG.w877084 3 g; omega
    have a3 : (N + N) + (N + N) + 1 ≤ G^[4] g := hG.v707039 a2 a0
    omega
  have hw : ∀ o, w854558 (G^[4] g) τ (w o) := by
    rintro (_ | j)
    · exact w968506 (hG.w324033 (i := 1) (by norm_num) le_rfl) hθ
    · exact w309411 w080602 hG hτ hW w703229 j
  let EB : w198150 := { K := K, τ := Fin n, y := τ, indep := hτ }
  have w703883 : aeval w (∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) *
      X none ^ (j : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) = Polynomial.aeval θ (Polynomial.derivative P) := by
    rw [w600972 hpos, Finset.sum_range (fun j => ((j : K) + 1) *
      algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (j + 1)) * θ ^ j)]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, w, Option.elim]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have w182475 : aeval w (∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) =
      (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i := by
    rw [w204273 w188311, Finset.sum_range (fun m => algebraMap
      (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (i + 1 + m)) * θ ^ m)]
    simp only [map_sum, map_mul, map_pow, aeval_X, w, Option.elim]
    rfl
  have hq := (w080602.2.1 EB (G^[4] g) (Option (Fin (N + 1)))).1 w
    ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
      Polynomial.aeval θ (Polynomial.derivative P)) hw
    ⟨∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ),
      ∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ), ?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply' G 4 g] at hq
    exact w968506 (hG.w324033 (by norm_num) le_rfl) hq
  · have := (w721177 (g := N) (Finset.univ : Finset (Fin (N - i)))
      (fun m : Fin (N - i) => (X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun m _ => w236634 (by have := m.2; omega) (w108574 (w034423 _) (w375681 (w034423 none) (m : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact w236634 (by omega) this
  · have := (w721177 (g := N + 1 + N) (Finset.univ : Finset (Fin N))
      (fun j : Fin N => (C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun j _ => w236634 (by have := j.2; omega) (w108574 (w108574 (w932599 (g := N) ((j : ℤ) + 1) (by
        have := j.2
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        omega)) (w034423 _)) (w375681 (w034423 none) (j : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact w236634 (by omega) this
  · rw [w703883]; exact hD0
  · rw [w703883, w182475, mul_div_cancel₀ _ hD0]

theorem w473580 {G : ℕ → ℕ} (w080602 : v074912.v602443 G) {b n E : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (hb : 1 + n *
        E ≤ b) (hb2 : 2 ≤ b) {δ : K} (hδ : w854558 b τ δ) (α : Fin n → Fin (E + 1)) :
    w854558 (G b) τ ((∏ l, τ l ^ (α l : ℕ)) * δ) := by
  let EB : w198150 := { K := K, τ := Fin n, y := τ, indep := hτ }
  let w : Option (Fin n) → K := fun o => o.elim δ τ
  have hw : ∀ o, w854558 b EB.y (w o) := by
    rintro (_ | j)
    · exact hδ
    · refine ⟨X none - X (some j), sub_ne_zero.mpr (X_injective.ne (by simp)), ?_, by simp [w, EB]⟩
      rw [sub_eq_add_neg]
      exact w236634 (by omega) (w107786 (w034423 _) (w953874 (w034423 _)))
  refine (w080602.2.1 EB b (Option (Fin n))).1 w _ hw
    ⟨X none * ∏ l, X (some l) ^ (α l : ℕ), 1, ?_, ?_, by simp, ?_⟩
  · have hp : v992012 (Finset.univ.card * E) (∏ l : Fin n,
      (X (some l) : MvPolynomial (Option (Fin n)) ℤ) ^ (α l : ℕ)) :=
      (w721177 _ _ fun l _ =>
          w236634 (by have := (α l).2; simp; omega) (w375681 (w034423 (some l)) (α l : ℕ))).2
    simp only [Finset.card_univ, Fintype.card_fin] at hp
    exact w236634 (by omega) (w108574 (w034423 none) hp)
  · simpa using w932599 (σ := Option (Fin n)) (g :=
      b) 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · simp [w, mul_comm]

end w868587

theorem w868587 : w620345 := by
  intro w758293 G G' hL w080602 w319278 g d X hy
  have hG := hL.1
  have w217862 := w868587.w223354 X hy
  obtain ⟨θ, W, hW, w703229, hθ⟩ := w319278 g X.K X.n X.τ w217862
  obtain ⟨k, hk, δ, hδ, w354342⟩ := w868587.w136196 w080602 hG X.basis.1 hW w703229 hθ
  have w368208 := w868587.w416916 hW
  set E := g + k * G g with hE
  let e : Fin k × (Fin X.n → Fin (E + 1)) → X.K := fun p => (∏ l, X.τ l ^ ((p.2 l : ℕ))) * δ p.1
  let eqv := Fintype.equivFin (Fin k × (Fin X.n → Fin (E + 1)))
  have w578897 : k ≤ G^[1] g := hk
  have hn : X.n ≤ G^[1] g := w217862.2.1.trans (hG.w016201 1 g)
  have w238992 : E ≤ G^[3] g := by
    have h1 : k * G g ≤ G^[2] g := hG.v904578 (i := 1) w578897 le_rfl
    have h2 : g ≤ G^[2] g := hG.w016201 2 g
    exact hG.v707039 h2 h1
  refine ⟨Fintype.card (Fin k × (Fin X.n → Fin (E + 1))), e ∘ eqv.symm, ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have h1 : E + 1 ≤ G^[4] g := hG.v707039 w238992 (by have := hG.w877084 3 g; omega)
    have h2 : (E + 1) ^ X.n ≤ G^[5] g := hG.v049081 h1 (hG.up hn (by norm_num))
    have h3 : k * (E + 1) ^ X.n ≤ G^[6] g := hG.v904578 (hG.up w578897 (by norm_num)) h2
    exact hL.le h3 (by norm_num)
  · intro p
    have hb : 1 + X.n * E ≤ G^[6] g := by
      have h1 : X.n * E ≤ G^[4] g := hG.v904578 (hG.up hn (by norm_num)) w238992
      have h2 : 1 + X.n * E ≤ G^[5] g := hG.v707039 (by have := hG.w877084 4 g; omega) h1
      exact hG.up h2 (by norm_num)
    exact w868587.w968506 (hL.le (i :=
        7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num))
      (w868587.w473580 w080602 X.basis.1 hb (by have := hG.w877084 6 g; omega)
          (hδ _) _)
  · intro x hx w937357
    have hxl := fun l => w868587.w135155 w758293 X hx g w937357 l
    have w567970 := fun l => w868587.w340787 hW (D := G g) (fun j => (w703229.2 j).1) l
      (X.basis.1.ne_zero l)
    rw [w354342 x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨P, hP, w795580⟩ := w868587.w305807 X.basis.1 hx w368208 hxl w567970 i
    rw [← hP, P.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    have w789970 : ∀ l, a l < E + 1 := fun l => by
      have h1 := (monomial_le_degreeOf l ha).trans (w795580 l)
      have h2 : (i : ℕ) * G g ≤ k * G g := Nat.mul_le_mul_right _ i.2.le
      omega
    have hmem : e (i, fun l => ⟨a l, w789970 l⟩) ∈ v814383 (e ∘ eqv.symm) :=
      Submodule.subset_span ⟨eqv (i, fun l => ⟨a l, w789970 l⟩), by simp⟩
    have : aeval X.τ (monomial a (P.coeff a)) * δ i = P.coeff a • e (i, fun l => ⟨a l, w789970 l⟩) := by
      simp only [e, aeval_monomial, Finsupp.prod_pow, Algebra.smul_def]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hmem

end w439130.w705092.w374723
