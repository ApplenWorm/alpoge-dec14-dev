import P.M68069
import P.M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425 IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def w746031 (v : w877358 k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.w961495 g 0 → v.w961495 (D a g) 0
theorem w746031.w570589 {v : w877358 k K} {D : ι → Derivation k K K} (h : w746031 v D) {g : K} (hg : v.w961495 g 0) : w022940 v D 0 0 g := by
  intro l
  have hl : v.w961495 (w107538 D l g) 0 := by
    induction l with
    | nil => simpa [w107538] using hg
    | cons a l ih => exact h a _ ih
  rcases v.w520643.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.v121985 (w107538 D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure w196953 (v : w877358 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.v121985 u = 1
  ge : ∀ a, v.w961495 (p a) 0
  ind : AlgebraicIndependent k fun a => v040221 v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem w812327 (v : w877358 k K) (x : K) (hx : x ∈ w770264 v) : v040221 v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold v040221
  split_ifs
  rfl

theorem w025779 (v : w877358 k K) (x y : K) (hx : x ∈ w770264 v) (hy : y ∈ w770264 v) :
    v040221 v (x + y) = v040221 v x + v040221 v y := by
  rw [w812327 v x hx, w812327 v y hy, w812327 v _ (add_mem hx hy), ← map_add]
  rfl

theorem w824787 (v : w877358 k K) (x y : K) (hx : x ∈ w770264 v) (hy : y ∈ w770264 v) :
    v040221 v (x * y) = v040221 v x * v040221 v y := by
  rw [w812327 v x hx, w812327 v y hy, w812327 v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem w863215 (v : w877358 k K) (x : K) (hx : v.w961495 x 0) (h : v040221 v x ≠ 0) : x ≠ 0 ∧ v.v121985 x = 0 := by
  have hm : x ∈ w770264 v := (v.w000389).1 hx
  rw [w812327 v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : w770264 v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : w770264 v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 := (((w⁻¹ : (w770264 v)ˣ) : w770264 v)).2
  have hx1 : v.val x ≤ 1 := hm
  have w107972 : v.val x * v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (w770264 v)ˣ) : w770264 v) : K) := w107972.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [w877358.v121985, hv1]

theorem w046949 (v : w877358 k K) (p : Fin t → K) (hp : ∀ a, v.w961495 (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ w770264 v ∧ v040221 v (aeval p F) = aeval (fun a => v040221 v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using w509576 v c, ?_⟩
    rw [aeval_C, aeval_C, w812327 v _ (w509576 v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [w025779 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ w770264 v := (v.w000389).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [w824787 v _ _ hf.1 hpa, hf.2]⟩

theorem w082993 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
    aeval (Fin.cons u p : Fin (t + 1) → K) F = Polynomial.eval₂ (aeval p).toRingHom u (finSuccEquiv k t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, (finSuccEquiv k t).commutes, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]; rfl
    | succ j => rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]; simp

theorem w351912 (v : w877358 k K) (u : K) (hu : v.v121985 u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.v121985 (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have w107972 : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.v121985 u)) := by
    intro j hj
    rw [v.v994837 (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.v232594 (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, w877358.v182947, zero_add]
  obtain ⟨m, hm, w159613⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.v121985 u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [w107972 j hjs, w107972 m hm, WithZero.exp_lt_exp]
    have h1 := w159613 j hjs
    have h2 : (m : ℤ) * v.v121985 u ≠ (j : ℤ) * v.v121985 u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have w713276 : v.val (a m * u ^ m) ≠ 0 := by rw [w107972 m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val w713276 hlt)
  rw [e, map_zero] at this
  exact w713276 this.symm

theorem w921933 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : w877358 k K} {u : K} {p : Fin t → K} (hu : v.v121985 u ≠ 0)
    (hp : ∀ a, v.w961495 (p a) 0) (hi : AlgebraicIndependent k fun a => v040221 v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra w713276
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact w713276 ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [w082993 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine w351912 v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := w046949 v p hp ((finSuccEquiv k t F).coeff j)
    refine w863215 v _ ((v.w000389).2 hm) ?_
    show v040221 v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem w809211 (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = (f.sum fun i a => x ^ i * D a) + f.derivative.eval x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add, map_add, hf, hg, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i a b => by rw [map_add, mul_add]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem w735379 (v : w877358 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : w196953 v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.w961495 x 0 ∧ ∀ a, v.w961495 (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.w520643.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.w520859
      · exact v.w874764 0
  | algebraMap r => exact ⟨v.w133803 r, fun a => by rw [Derivation.map_algebraMap]; exact v.w874764 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.w961495 (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem w034420 (v : w877358 k K) (y : K) (hy : y ∈ w770264 v) :
    IsLocalRing.residue (w770264 v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem w652027 (v : w877358 k K) (y : K) (hy : v.w961495 y 0) : y ∈ w770264 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hy)

theorem w964608 (v : w877358 k K) (a b : K) (ha : v.w961495 a 0) (hb : v.w961495 b 0) :
    v040221 v (a + b) = v040221 v a + v040221 v b := by
  have ha' := w652027 v a ha
  have hb' := w652027 v b hb
  simp only [v040221, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem w810153 (v : w877358 k K) (a b : K) (ha : v.w961495 a 0) (hb : v.w961495 b 0) :
    v040221 v (a * b) = v040221 v a * v040221 v b := by
  have ha' := w652027 v a ha
  have hb' := w652027 v b hb
  simp only [v040221, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem w833688 (v : w877358 k K) (c : k) : v040221 v (algebraMap k K c) = algebraMap k (v949032 v) c := by
  simp only [v040221, w509576 v c, ↓reduceDIte]; rfl

theorem w808129 (v : w877358 k K) (p : Fin t → K) (hp : ∀ a, v.w961495 (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.w961495 (MvPolynomial.aeval p c) 0 ∧ v040221 v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => v040221 v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.w133803 a, by simpa using w833688 v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [w964608 v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [w810153 v _ _ hf.1 (hp i), hf.2]

theorem w434806 (v : w877358 k K) (y : K) (hy : v.w961495 y 0) : v.w961495 y 1 ↔ v040221 v y = 0 := by
  have hy' := w652027 v y hy
  rw [v.w263539]
  simp only [v040221, hy', ↓reduceDIte]
  rw [w034420]

theorem w998286 (v : w877358 k K) (p : Fin t → K) (hp : ∀ a, v.w961495 (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.w961495 x 0) :
    v.w961495 ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      v040221 v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => v040221 v (p a)).toRingHom (v040221 v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [w964608 v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := w808129 v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.w961495 (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [w810153 v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (w833688 v 1)
    | succ m ih =>
      have hm : v.w961495 (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, w810153 v _ _ hm hx, ih hm, pow_succ]

theorem w297360 {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, w298432, hFn⟩ := Nat.find_spec hex
  refine ⟨F, w298432, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at w298432
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (w298432.trans (map_zero ψ).symm), map_zero]
  · have w579870 : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, w579870, hd, rfl⟩
    omega

theorem w002047 {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem w686502 [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
    FiniteDimensional (adjoin k (Set.range x)) K := by
  set E := adjoin k (Set.range x)
  have halg : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k K
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have htop : IntermediateField.adjoin E (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (⊤ : IntermediateField k K) := trivial
    rw [← hS] at hy
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin E (S : Set K)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin E _ hz
    exact hle hy
  have h2 : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w676629 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : w877358 k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : w196953 v u p D) : w764325 (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.w961495 u 0 := v.w520643.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.w961495 u 1 := v.w520643.2 (Or.inr (by rw [h.ord]))
  have w418967 : v040221 v u = 0 := (w434806 v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => v040221 v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => v040221 v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, w418967, eq_comm]
    have hadj : adjoin k (insert (0 : v949032 v) (Set.range fun a => v040221 v (p a))) =
        adjoin k (Set.range fun a => v040221 v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold v159054
    rw [hrange, hadj, w002047 _ h.ind, ht]
    norm_cast

theorem w248304 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : w877358 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : w196953 v u p D) :
    ∃ c : ℕ, ∀ a g, v.w961495 g 0 → v.w961495 (D a g) (-(c : ℤ)) := by
  have hb := w921933 ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := w686502 (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := w676629 ht v u p D h
  obtain ⟨Z, w512847⟩ := w917979 (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.v121985 z).natAbs + Finset.univ.sup fun a => (v.v121985 (D a z)).natAbs with w839225
  have hz : ∀ z ∈ Z, v.w961495 z (-(c : ℤ)) ∧ ∀ a, v.w961495 (D a z) (-(c : ℤ)) := by
    intro z w023101
    have h1 : (v.v121985 z).natAbs + (Finset.univ.sup fun a => (v.v121985 (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.v121985 z).natAbs + Finset.univ.sup fun a => (v.v121985 (D a z)).natAbs) w023101
    refine ⟨(v.w271392 z).mono ?_, fun a => (v.w271392 (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.v121985 z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.v121985 (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.v121985 (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.v121985 (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.v121985 (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.w961495 (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((w512847 g).1 hg)
    rw [← hf, map_sum]
    refine w877358.w961495.v078602 fun z w023101 => ?_
    have hr := w735379 v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z w023101).2 a)
    have e2 := (hz z w023101).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, w036812⟩ := w160464 (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ w036812 a
  have w599326 := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have w694113 : v.w961495 (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have w033666 := hg.mul w599326
    rw [zero_add] at w033666
    exact hsg.v121055 w033666
  refine w877358.w961495.v058612 w694113 ?_
  rw [zero_add, v.w263539, hs1]
  exact lt_irrefl 1

theorem w462733 (v : w877358 k K) (x : K) (hx : v.w961495 x 0) : x ∈ w770264 v := by
  rw [w877358.w000389] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem w939182 (v : w877358 k K) (x : K) (hx : x ∈ w770264 v) :
    v040221 v x = IsLocalRing.residue (w770264 v) ⟨x, hx⟩ := by
  simp [v040221, hx]

theorem w634153 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : w877358 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : w196953 v u p D) (x : K) (hx : v.w961495 x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => v040221 v (p a)).toRingHom (v040221 v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.w961495 u 1 := (v.w520643.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := w921933 ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := w686502 T hb
  have hH := w676629 ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] v949032 v := MvPolynomial.aeval fun a => v040221 v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have w058643 : ∀ a ∈ A, v.w961495 a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.w133803 c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ w770264 v := fun a => w462733 v a (w058643 a a.2)
  let f : A →+* w770264 v := (A.val.toRingHom).codRestrict (w770264 v) hmem
  let ρ : A →+* v949032 v := (IsLocalRing.residue (w770264 v)).comp f
  have hρ : ∀ a : A, ρ a = v040221 v a := fun a => (w939182 v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : v040221 v u = 0 := (w434806 v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [w939182 v _ (w509576 v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : v040221 v (a + b) = v040221 v a + v040221 v b := by
        rw [w939182 v _ (w462733 v _ (w058643 _ (A.add_mem ha' hb'))),
          w939182 v a (w462733 v _ (w058643 _ ha')),
          w939182 v b (w462733 v _ (w058643 _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : v040221 v (a * b) = v040221 v a * v040221 v b := by
        rw [w939182 v _ (w462733 v _ (w058643 _ (A.mul_mem ha' hb'))),
          w939182 v a (w462733 v _ (w058643 _ ha')),
          w939182 v b (w462733 v _ (w058643 _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.w961495 z 0 → IsIntegral A z → IsIntegral ψ.range (v040221 v z) := by
    intro z hz ⟨P, w022361, hP⟩
    have w172296 := w462733 v z hz
    refine ⟨P.map ρ', w022361.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (v949032 v)).comp ρ' = (IsLocalRing.residue (w770264 v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, w172296⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (w770264 v)) ⟨z, w172296⟩
      simp only [SubringClass.coe_subtype] at this
      have w694113 : (SubringClass.subtype (w770264 v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, w694113, hP]
      rfl
    rw [e1, w939182 v z w172296, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, w301586⟩ := w160464 T hH hx
  have hs0 : v.w961495 s 0 := v.w000389.2 (le_of_eq hs1)
  have w104336 : v.w961495 (s * x) 0 := by simpa using hs0.mul hx
  have hrs : v040221 v s ≠ 0 := by
    intro e
    have h1 := (w434806 v s hs0).2 e
    rw [v.w263539, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : v040221 v (s * x) = v040221 v s * v040221 v x := by
    rw [w939182 v _ (w462733 v _ w104336), w939182 v s (w462733 v _ hs0),
      w939182 v x (w462733 v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (v040221 v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ w104336 w301586).isAlgebraic)
  obtain ⟨G, w736210, w415612⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 w736210, ?_⟩
  rw [Polynomial.eval₂_map]
  have w033666 : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (v949032 v) := by
    ext w
    show ψ (e.symm w) = (w : v949032 v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [w033666, ← Polynomial.aeval_def, w415612]

theorem w166498 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : w877358 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : w196953 v u p D) (x : K) (hx : v.w961495 x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.w961495 (f.eval x) 1 ∧
      ¬ v.w961495 (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, w736210⟩ := w634153 ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => v040221 v (p a) : MvPolynomial (Fin t) k →ₐ[k] v949032 v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := w297360 (MvPolynomial.aeval fun a => v040221 v (p a)).toRingHom hinj _ G hG w736210
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := w998286 v p h.ge G' x hx
    exact (w434806 v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := w998286 v p h.ge (Polynomial.derivative G') x hx
    rw [w434806 v _ e1, e2]
    exact h2

theorem w186868 (v : w877358 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : w196953 v u p D) (hres : ∀ x, v.w961495 x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.w961495 (f.eval x) 1 ∧ ¬ v.w961495 (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.w961495 g 0 → v.w961495 (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.w961495 g 0 → v.w961495 (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, w639332, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.v511322] at this; exact zero_ne_one this
  have w416264 : ∀ i, v.w961495 (D a (f.coeff i)) 0 := fun i =>
    (w735379 v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (w639332 i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.w961495 y 0 := by
    refine w877358.w961495.v058612 (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.v364476 hu0, h.ord]; norm_num
  have hS : v.w961495 (f.sum fun i b => x ^ i * D a b) 0 := by
    refine w877358.w961495.v078602 fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.w961495 (x ^ i) 0).mul (w416264 i)
  have w575570 : v.w961495 (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.w520859
    · exact v.w874764 0
  have hDf : v.w961495 (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine w877358.w961495.add ?_ ((by simpa using hy0.mul w575570 : v.w961495 (y * D a u) 0).mono (by omega))
    have := (v.w271392 u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have w728137 : v.w961495 (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [w809211]; ring
    rw [e, zero_add]
    exact hDf.v121055 (hS.mono (by omega))
  exact w877358.w961495.v058612 w728137 (by simpa using h2)

theorem w196953.w990904 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : w877358 k K} {u : K}
    {p : Fin t → K} {D} (h : w196953 v u p D) : w746031 v D := by
  obtain ⟨c, hc⟩ := w248304 ht v u p D h
  have hres := w166498 ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.w961495 g 0 → v.w961495 (D a g) (-(n : ℤ))) → w746031 v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (w186868 v u p D h hres n hn)
  exact key c hc
theorem w474753 (V : Derivation k K K) (u : K) (hu : u ≠ 0) (w406998 : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, w406998]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, w406998]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem w246345 (v : w877358 k K) (a b : K) (ha : a ≠ 0) (ha0 : v.v121985 a = 0) (hb : v.w961495 b 1) :
    a + b ≠ 0 ∧ v.v121985 (a + b) = 0 := by
  have h1 : ¬ v.w961495 (a + b) 1 := by
    intro h
    have := h.v121055 hb
    rw [add_sub_cancel_right, v.v364476 ha] at this
    omega
  have w713276 : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.w874764 1)
  have h0 : v.w961495 (a + b) 0 := ((v.v364476 ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨w713276, ?_⟩
  rw [v.v364476 w713276] at h0 h1
  omega
theorem w115390 {v : w877358 k K} {V : Derivation k K K} (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) {u g : K} (hu : v.v121985 u = 1)
    (w406998 : V u = 1) (hg : v.v121985 g ≠ 0) : V g ≠ 0 ∧ v.v121985 (V g) = v.v121985 g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.v511322] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.v511322])
  set n := v.v121985 g with hn
  have w916552 : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 w916552
  have hwo : v.v121985 w = 0 := by
    rw [hw, v.w620740 hg0 w916552, v.w674486, hu]; ring
  have w731111 : g = u ^ n * w := by rw [hw]; field_simp
  have w134342 : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [w731111, Derivation.leibniz, w474753 V u hu0 w406998 n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have w941284 : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have w102895 : (n : K) * w ≠ 0 := mul_ne_zero w941284 hw0
  have w653346 : v.v121985 ((n : K) * w) = 0 := by
    rw [v.v232594 w941284 hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.w621130]; simp
  have hb : v.w961495 (u * V w) 1 := by
    have h1 : v.w961495 u 1 := by have := v.w271392 u; rwa [hu] at this
    have h2 : v.w961495 (V w) 0 := hV w ((v.v364476 hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, w734129⟩ := w246345 v _ _ w102895 w653346 hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [w134342]; exact mul_ne_zero hp hc0, ?_⟩
  rw [w134342, v.v232594 hp hc0, w734129, v.w674486, hu]; ring
theorem w557054 {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : v511422 D y = v511422 D s * v511422 D' y := by
  unfold v511422
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem w017009 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
    (p : A[X]) : E (aeval x p) = aeval x (derivative p) * E x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hE]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a h =>
    have e1 : aeval x (Polynomial.C a * Polynomial.X ^ (n + 1)) = (a : K) * x ^ (n + 1) := by simp
    rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hE]
    simp [derivative_C_mul_X_pow]
    ring

open Polynomial in
theorem w428376 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q w516914 w190203 w255491
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at w255491 w190203
        simp only [Polynomial.aeval_C] at w255491
        apply w190203
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [w255491, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← w516914]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := w017009 A E hE x q
      rw [w255491, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem w061043 {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : v511422 D s' ≠ 0 := by
  classical
  intro h0
  unfold v511422 at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hE : ∀ x, (∑ a, c a • D a) x = ∑ a, c a * D a x := by
    intro x
    have key : ∀ S : Finset (Fin τ), (∑ a ∈ S, c a • D a) x = ∑ a ∈ S, c a * D a x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
    exact key Finset.univ
  have w011573 : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact w011573 b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := w428376 _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem w196953.w825646 {v : w877358 k K} {u : K} {p : Fin t → K} {D} (h : w196953 v u p D) (x : K) :
    v511422 D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have w759487 : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold v511422
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, w759487]
  simp [h0]
theorem w043273 {v : w877358 k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.w961495 (M a b) 0) : v.w961495 M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (w770264 v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (hM a b))⟩
  have h1 : ((w770264 v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (w770264 v).subtype M'
  rw [h1] at h2
  rw [v.w000389, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem w196953.w146120 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : w877358 k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : w196953 v u p D) (hu : v.v121985 u' ≠ 0) (hp : ∀ a, v.w961495 (p' a) 0)
    (hi : AlgebraicIndependent k fun a => v040221 v (p' a)) :
    v511422 D (Fin.cons u' p') ≠ 0 ∧ v.v121985 (v511422 D (Fin.cons u' p')) = v.v121985 u' - 1 := by
  classical
  have hu1 : v.v121985 u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := w921933 ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := w921933 ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := w326537 hs'
  have h' : w196953 v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : w746031 v D := w196953.w990904 ht h
  have hK' : w746031 v D' := w196953.w990904 ht h'
  have e1 : v511422 D (Fin.cons u' p') = v511422 D (Fin.cons u p') * D' 0 u' := by
    rw [← w196953.w825646 h' u']
    exact w557054 (fun a x => (w390363 hs' hD').2 (D a) x) _
  have e2 : v511422 D' (Fin.cons u p') = v511422 D' (Fin.cons u p) * v511422 D (Fin.cons u p') :=
    w557054 (fun a x => (w390363 hs h.dual).2 (D' a) x) _
  have w694113 : v511422 D' (Fin.cons u p') = 1 := by
    rw [w196953.w825646 h' u]; simpa using hD' 0 0
  have hu0 : v.w961495 u 0 := v.w520643.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.w961495 ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.w961495 ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.w961495 (v511422 D (Fin.cons u p')) 0 := by
    unfold v511422
    exact w043273 _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.w961495 (v511422 D' (Fin.cons u p)) 0 := by
    unfold v511422
    exact w043273 _ fun a b => by simpa using hK' a _ (hy2 b)
  have w033666 : v511422 D' (Fin.cons u p) * v511422 D (Fin.cons u p') = 1 := e2.symm.trans w694113
  have hm0 : v511422 D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one w033666
  have w960645 : v511422 D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one w033666
  have w802905 := congrArg v.v121985 w033666
  rw [v.v232594 w960645 hm0, v.v976526] at w802905
  have w538570 := (v.v364476 hm0).1 g1
  have w179563 := (v.v364476 w960645).1 g2
  have hm : v.v121985 (v511422 D (Fin.cons u p')) = 0 := by omega
  have hd := w115390 (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.v232594 hm0 hd.1, hm, hd.2]; ring
theorem w374386 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (y : K) (hy : y ∈ adjoin k s) :
    y ∈ E ∧ V y ∈ E := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨hs hx, hV x hx⟩
  | algebraMap c => exact ⟨E.algebraMap_mem c, by rw [V.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, by rw [map_add]; exact add_mem h1.2 h2.2⟩
  | inv x _ h1 =>
    refine ⟨inv_mem h1.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem h1.1) 2)) h1.2
  | mul x y _ _ h1 h2 =>
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem h1.1 h2.2) (mul_mem h2.1 h1.2)

theorem w414676 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E)
    (q : Polynomial (adjoin k s)) :
    Polynomial.aeval x q ∈ E ∧
      V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x ∈ E := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have : V (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * V x
        = (V (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * V x)
          + (V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem hp.2 hq.2
  | monomial n a =>
    have ha := w374386 E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have w694113 : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [w694113]; exact mul_mem (pow_mem hx n) ha.2

theorem w993916 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := w414676 E s hs V hV x hx p
  have hQ := (w414676 E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem w520211 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => w993916 E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem w298600 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem w431769 (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
    (x : K) (q : Polynomial F) :
    V (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * V x := by
  induction q using Polynomial.induction_on' with
  | add p q h1 h2 => simp only [map_add, h1, h2, add_mul]
  | monomial n a =>
    have ha : V (algebraMap F K a) = 0 := hF _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha, smul_zero, add_zero]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem w741920 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => w298600 s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := w431769 F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem w063634 (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem w717426 (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * w107538 D l g ∈ B := by
  induction l with
  | nil => simpa [w107538] using hg
  | cons a l ih =>
    have e : w107538 D (a :: l) g = D a (w107538 D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, w063634]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem w948092 {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * w107538 D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : w611616 t i => w107538 D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → w611616 t i → K := fun g α => w107538 D α.1.toMultiset.toList g with hΦ
  by_contra w713276
  obtain ⟨x, hx⟩ : ∃ x : w611616 t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact w713276 (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : w611616 t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : w611616 t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : w611616 t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : w611616 t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * w107538 D α.toMultiset.toList g) = f (Φ g) := by
    intro g
    rw [ha, Finsupp.sum_mapDomain_index_inj he, Finsupp.sum_fintype _ _ (by simp), hfc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc']
  have hsupp : ∀ α ∈ a.support, α.degree ≤ i := by
    intro α hα
    have := Finsupp.mapDomain_support hα
    simp only [Finset.mem_image] at this
    obtain ⟨β, -, rfl⟩ := this
    exact β.2
  have hV : ∀ g ∈ V, (a.sum fun α r => r * w107538 D α.toMultiset.toList g) = 0 := by
    intro g hg
    rw [hsum]
    have : f (Φ g) ∈ Submodule.map f (Submodule.span K (Φ '' V)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot K).1 this
  have h0 := h a hsupp hV
  have hc0 : c = 0 := by
    have h1 : c' = 0 := by
      apply Finsupp.mapDomain_injective he
      rw [← ha, h0, Finsupp.mapDomain_zero]
    funext α
    rw [← hc', h1]
    rfl
  apply hfx
  rw [hfc]
  simp [hc0]

theorem w059911 {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * w107538 D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : w611616 t i → K, (∀ β, g β ∈ V) ∧ w942977 D g ≠ 0 := by
  classical
  have w477261 := w948092 D V h
  set Φ : K → w611616 t i → K := fun g α => w107538 D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, w847326, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → w611616 t i → K)) := by
    rw [Subtype.range_coe, w847326, w477261]
  let B := Module.Basis.mk hli htop
  let e : b ≃ w611616 t i := B.indexEquiv (Pi.basisFun K (w611616 t i))
  have hmem : ∀ β : w611616 t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV w988825 using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : w611616 t i → K)) ∘ e.symm := by
      funext β
      exact w988825 β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold w942977
  have hu : IsUnit (Matrix.of fun α β : w611616 t i => w107538 D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end w955610
