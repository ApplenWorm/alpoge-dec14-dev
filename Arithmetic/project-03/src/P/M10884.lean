module
public import P.M36898
import P.M06849

@[expose] public section

noncomputable section

namespace w439130.w611278.w462866

open MvPolynomial NumberField Height Module w950109

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma w896689 (w456816 : L) :
    Polynomial.aeval w456816 (Polynomial.derivative (minpoly ℚ w456816)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ w456816).aeval_derivative_ne_zero (minpoly.aeval ℚ w456816)

lemma w209589 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : w368743 S z ≤ Real.log |(z : ℝ)| := by
  have hdvd : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∏ q ∈ T, q ^ padicValNat q z.natAbs ∣ z.natAbs := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ pow_padicValNat_dvd (ih hT')
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hT' q hq)).mpr ?_)
      rintro rfl
      exact hp hq
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := hdvd S hS
  have hle : ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have w072975 : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have w463900 : w368743 S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold w368743
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [w463900, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log w072975 hle

lemma w112061 (S : Finset ℕ) (z : ℤ) :
    w368743 S z = w368743 S (z.natAbs : ℤ) := by
  unfold w368743
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma w584828 (S : Finset ℕ) : w368743 S (-1) = 0 := by
  unfold w368743
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma w488113 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {w456816 : L}
    (w125360 : IntermediateField.adjoin ℚ {w456816} = ⊤)
    (hint : ∃ θ : 𝓞 L, w456816 = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    w368743 S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval w456816 (Polynomial.derivative (minpoly ℚ w456816))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := w896689 _
  have w595136 : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have w125541 : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [w125541, w867465 hS w595136]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have w061138 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have w805253 : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let w857411 := IntermediateField.adjoin.powerBasis w061138
  let pb : PowerBasis ℚ L :=
    w857411.map ((IntermediateField.equivOfEq w125360).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, w857411, IntermediateField.adjoin.powerBasis_gen]
  have w317820 : pb.dim = finrank ℚ L := pb.finrank.symm
  have w162505 : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank w061138
    rw [w125360, IntermediateField.finrank_top'] at hfin
    rw [w317820, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L w805253]
    exact ((minpoly.monic w805253).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, w317820]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' w805253).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr w162505)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr w162505).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have w912086 : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let w656049 : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have w898619 : ∀ i, w656049 i = ((B i : 𝓞 L) : L) := fun i => by
    simp [w656049, Basis.localizationLocalization_apply]
  have w619250 : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul w656049 ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, w898619, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have w064947 : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [w619250, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have w462571 := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, w064947] at w462571
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [w462571, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have w090100 : (P.det : ℚ) ≠ 0 := by
    intro h
    apply w595136
    rw [hnorm, h]
    ring
  have w997474 : w368743 S ((-1) ^ k) = 0 := by
    rw [w867465 hS (by norm_num), w584828, mul_zero]
  rw [hnorm, w546764 hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ w090100) hD0),
    w997474, zero_add, w546764 hS (pow_ne_zero _ w090100) hD0, w867465 hS w090100]
  have w874786 : P.det ≠ 0 := by exact_mod_cast w090100
  have w556428 : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, w912086]
    exact Int.natAbs_pos.mpr w874786
  have hI : w368743 S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, w912086]
    rw [w112061, e]
    refine w679580 hS (by exact_mod_cast w556428) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have w785565 := w209589 hS (discr_ne_zero L)
  push_cast at hI w785565 ⊢
  linarith

lemma w167123 {C : ℝ} (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, Real.exp (-C) ≤ ‖z - a‖) :
    Real.exp (-(Multiset.card s : ℝ) * C) ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : Real.exp (-((Multiset.card s + 1 : ℕ) : ℝ) * C) =
        Real.exp (-C) * Real.exp (-(Multiset.card s : ℝ) * C) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)

omit [NumberField L'] in
lemma w229675 {C : ℝ} (hC : 0 ≤ C) {w456816 : L}
    (w125360 : IntermediateField.adjoin ℚ {w456816} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ w456816 - ψ w456816‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval w456816 (Polynomial.derivative (minpoly ℚ w456816))))) := by
  classical
  have hint : IsIntegral ℚ w456816 := Algebra.IsIntegral.isIntegral w456816
  set P := minpoly ℚ w456816 with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ w456816) p = ψ (Polynomial.aeval w456816 p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom w456816 p
  have w573381 : v (algebraMap L L' (Polynomial.aeval w456816 (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ w456816) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have w713276 : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have w432456 : ψ w456816 ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots w713276, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have w622330 : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ w456816))
  rw [w573381, hsplit.eval_root_derivative hmonic w432456]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ w456816), Real.exp (-C) ≤ ‖ψ w456816 - a‖ := by
    intro a ha
    rw [w622330.mem_erase_iff] at ha
    obtain ⟨hane, w870350⟩ := ha
    have w835976 : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots w713276, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at w870350
      exact w870350
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, w835976⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq w125360).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' w456816 = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f w456816) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := w167123 (ψ w456816) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ w456816)).map (ψ w456816 - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ w456816)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le w456816)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ w456816)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma w946248 (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.w346830 s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.w071940 t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.w346830 s t y = fun v => c ^ w v * 𝒞.w071940 t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.w346830, Cone.w071940, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.w945878 f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have w728137 : (m.prod fun i k => (c ^ w i * 𝒞.w071940 t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.w071940 t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [w728137]
  ring

lemma w637235 {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← w439130.w056416.w469177 (L' := L') (s • t)]
  rfl

end Field

end w439130.w611278.w462866
