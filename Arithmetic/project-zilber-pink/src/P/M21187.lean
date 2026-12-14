import P.M75305
import P.M13043
import P.M36025
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.H.w933133
open MvPolynomial w810138.w250134.w036596 w810138.w527224.w497977
open w810138.w250134 hiding w497977 w482091 w311250 w013606
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem w472603 (f : MvPolynomial τ ℤ) : ∃ Y, v071449 f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (w418758.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((w172116 a (Nat.le_add_right x y)).add (w172116 b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, w234773 a (w913296 i)⟩
theorem w259692 {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : w153745 p Y) (l : Y ≤ Y') : w153745 p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => w172116 (h.2.2 k) l⟩
theorem w354424 {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ w455416 T) : ∃ p Y, w153745 p Y ∧ ∀ i, p.eval₂ (w059768 T) (a i) = 0 := by
  choose q w087246 w105579 using fun i => w925199.1 (h i)
  choose Y hY using fun k => w472603 ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => w087246 i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact w172116 (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using w587355 (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (w105579 i)
theorem w051885 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, w253539, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 w253539, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem w557606 (g : MvPolynomial σ ℤ) : w482091 T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (w482091 T).comp (map (Int.castRingHom ℚ))) (g := w059768 T) (RingHom.ext_int _ _)
    fun i => by simp [w059768]) g
theorem w984189 {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem w478668 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * w482091 T f ∈ (w059768 T).range :=
  (w051885 f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((w557606 g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem w783022 {a : L} (h : a ∈ w377109 T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ w455416 T := by
  obtain ⟨p, hp, e⟩ := w021587.1 h
  obtain ⟨M, M0, hM⟩ := w984189 (Finset.range p.natDegree) _ fun k => w478668 (T := T) (p.coeff k)
  refine ⟨M, M0, w691011 (p := (p.map (w482091 T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (w713358 _ (w237514 T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem v602423 [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (w632775.v750528 σ L T hT F).1 t
  obtain ⟨j, e⟩ := w599980 hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (w113124 T i)).trans (h i)⟩
theorem w971975 {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (w810138.F.w094303 (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure w141995 (κ : Type) where
  n : ℕ
  K : Type
  [w379032 : Field K]
  [w684624 : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ w455416 x
  w455305 : ∀ i, M * x i ∈ (w059768 ξ).range
attribute [instance] w141995.w379032 w141995.w684624 w141995.ac

theorem w427502 {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : w141995 κ, RingHom.ker (w482091 G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := w444260 ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := w632775.w015263 _ _ K g.toRingHom (w482091 x) g2 g1 hx.1
  have inj := w744467 g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (w810138.F.w094303 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := v602423 hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : w482091 (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := v849161 fun i => w146092 i
  obtain ⟨M, M0, hM⟩ := w984189 Finset.univ _ fun i => w783022 (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (w021587.2 (hψ ▸ w353934 ψ (g2 _)))
  obtain ⟨M', w064955, hM'⟩ := w984189 (a := x) Finset.univ (w059768 fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : w482091 (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← w146092 (T := x) i, ← hψ]; rfl
    exact this ▸ w478668 f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 w064955, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (w482091 fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem w141995.w564880 {κ : Type} (G : w141995 κ) (i : κ) : G.ξ i ∈ w377109 G.x := w090558 G.pos (w727165 (G.int i))
theorem w141995.v749107 {κ : Type} (G : w141995 κ) {s : κ → ℂ} (h : RingHom.ker (w482091 G.ξ) ≤ RingHom.ker (w482091 s)) :
    ∃ p : w377109 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := w632775.ext _ (w377109 G.x) ℂ ((w482091 G.ξ).codRestrict _ (w013606 _ G.w564880 (w058158 _))) (w482091 s) (fun a =>
    w520026 (i := (w377109 G.x).subtype) Subtype.val_injective ((w912447 (w482091 G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => w943288 (T := G.ξ) q ▸ hO _
      refine w160371.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.w455305 i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ w713358 O (fun i => w146092 (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [w273828 p (G.w564880 i), ← w146092 (T := s) i, ← hp]; exact congrArg p (Subtype.ext (w146092 i).symm)⟩

theorem w566256 (w853816 : w273120) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (w042600 : ∀ s ∈ 𝒮, s o = ζ)
    (h : w141995 κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (w141995 κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : w377109 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : w141995 κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (w482091 G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (w427502 ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := w427502 P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := w971975 hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, w042600 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : w141995 κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((w557606 _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((w557606 _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := w853816 _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (w482091 s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((w557606 _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).v749107 (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem w126904 (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[v436134 T] L) i, g (x i) ∈ R) :
    Module.finrank (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := w115248 (K := v436134 T) x
  rw [← AlgHom.card (v436134 T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (w386903 _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem w723964 (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[v436134 T] L, g a ∈ R) : v957260 T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := w126904 hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem w059429 [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[v436134 T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : w153745 p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[v436134 T] L) a, p.eval₂ (w059768 w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (w059768 w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : w059768 (fun i => g (w i)) = (g : L →+* L).comp (w059768 w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w059768]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem w061137 (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : w153745 p Y) (w095620 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, w134706 T (ν * w i) Y) {a : L} (e : p.eval₂ (w059768 w) a = 0) : w134706 T (ν ^ Y * a) (w022064 Y) := by
  simpa using w938261 w172155.v527400 v783589.v480583 hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 w095620 hν hw w120593 (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem w196817 (Y : ℕ) : Y ≤ w022064 Y := Nat.le_add_left _ _
theorem w245160 (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : w153745 p Y)
    (hq : w153745 q Y) (w095620 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, w134706 T (t i) Y ∧ t i ∈ v436134 T) (hu : ∀ i, q.eval₂ (w059768 t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (w059768 u) a = 0 → ν ^ w022064 Y * a ∈ w455416 T ∧
      ∀ b, p.eval₂ (w059768 u) b = 0 → w134706 T (ν ^ w022064 Y * (a - b)) (w022064 (w022064 Y) + 1) ∧ ∀ g : L ≃ₐ[v436134 T] L, g (ν ^ w022064 Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, w247127, w187560⟩ := w059429 (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := w059429 (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, w187560 g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 w095620.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (w059768 u) a = 0 → w134706 T (ν ^ w022064 Y * a) (w022064 (w022064 Y)) := fun a => w061137 hT (w259692 hp (w196817 Y)) w095620
    (w579304 hν (w196817 Y)) fun i => by
      simpa using w061137 hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ w022064 Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ w022064 Y : L) a b ▸ ((z a e).v121055 (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (w247127.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end w581521.H.w933133
