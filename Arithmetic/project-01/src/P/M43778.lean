module
public import P.M70458
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual
namespace w135282

open MvPolynomial

section w318348
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M] {g : ℕ}

theorem w890030 (a : Matrix (Fin g) (Fin g) F) (v : Fin g → M) :
    exteriorPower.ιMulti F g (fun i => ∑ j, a i j • v j) = a.det • exteriorPower.ιMulti F g v := by
  classical
  let G : (Fin g → F) [⋀^Fin g]→ₗ[F] ⋀[F]^g M :=
    (exteriorPower.ιMulti F g).compLinearMap (Fintype.linearCombination F v)
  let H : (Fin g → F) [⋀^Fin g]→ₗ[F] ⋀[F]^g M :=
    Matrix.detRowAlternating.smulRight (exteriorPower.ιMulti F g v)
  have hGH : G = H := by
    refine (Pi.basisFun F (Fin g)).ext_alternating fun σ hσ => ?_
    let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have h1 : (fun i => Fintype.linearCombination F v (Pi.basisFun F (Fin g) (σ i))) = v ∘ e := by
      funext i
      simp [Fintype.linearCombination_apply, Pi.single_apply, e]
    have h2 : (fun i => Pi.basisFun F (Fin g) (σ i)) = (1 : Matrix (Fin g) (Fin g) F).submatrix e id := by
      funext i j
      simp [Pi.single_apply, Matrix.one_apply, e, eq_comm]
    show exteriorPower.ιMulti F g (fun i => Fintype.linearCombination F v (Pi.basisFun F (Fin g) (σ i))) =
      Matrix.detRowAlternating (fun i => Pi.basisFun F (Fin g) (σ i)) • exteriorPower.ιMulti F g v
    rw [h1, h2, AlternatingMap.map_perm]
    change _ = Matrix.det _ • _
    rw [Matrix.det_permute, Matrix.det_one, mul_one, Units.smul_def, ← Int.cast_smul_eq_zsmul F]
  have h3 := congrArg (fun f => f a) hGH
  change exteriorPower.ιMulti F g (fun i => Fintype.linearCombination F v (a i)) =
    Matrix.detRowAlternating a • exteriorPower.ιMulti F g v at h3
  simp only [Fintype.linearCombination_apply] at h3
  exact h3

theorem w641584 (v : Fin g → M) (ℓ : Fin g → M →ₗ[F] F)
    (h : ∀ i j, ℓ j (v i) = if i = j then 1 else 0) : exteriorPower.ιMulti F g v ≠ 0 := by
  classical
  intro h0
  let f : M [⋀^Fin g]→ₗ[F] F := Matrix.detRowAlternating.compLinearMap (LinearMap.pi ℓ)
  have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv f) h0
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h2
  have h1 : (fun i => LinearMap.pi ℓ (v i)) = (1 : Matrix (Fin g) (Fin g) F) := by
    funext i j
    simp [h, Matrix.one_apply]
  have h3 : f v = Matrix.det (1 : Matrix (Fin g) (Fin g) F) := by
    change Matrix.detRowAlternating (fun i => LinearMap.pi ℓ (v i)) = _
    rw [h1]; rfl
  rw [h3, Matrix.det_one] at h2
  exact one_ne_zero h2

end w318348

section Relations
variable {L K ι : Type} [Field L] [Field K] [Algebra L K]

private theorem w936188 {M : Type} [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower L K M]
    [Fintype ι] (δ : Derivation L K M) (T : ι → K) (P : MvPolynomial ι L) :
    δ (aeval T P) = ∑ i, aeval T (pderiv i P) • δ (T i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [δ.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval T (pderiv i (p * X n)) =
        aeval T (pderiv i p) * T n + if n = i then aeval T p else 0 := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : n = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, h]
    simp only [h1, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [map_mul, aeval_X, δ.leibniz, hp, Finset.smul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private theorem w559362 [CharZero L] (P : MvPolynomial ι L) (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra H
      push_neg at H
      exact hm (Finsupp.ext fun i => (H i).symm)
    have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h2
    exact (mul_eq_zero.mp h2).resolve_right (Nat.cast_add_one_ne_zero _)

private theorem w585398 (P : MvPolynomial ι L) (i : ι) {n : ℕ} (hP : P.totalDegree ≤ n + 1) :
    (pderiv i P).totalDegree ≤ n := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h := (le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h
  omega

theorem w008842 [CharZero L] [Fintype ι] (T : ι → K) (hT : ¬AlgebraicIndependent L T) :
    ¬LinearIndependent K (fun i => KaehlerDifferential.D L K (T i)) := by
  classical
  have hex : ∃ n, ∃ P : MvPolynomial ι L, P ≠ 0 ∧ aeval T P = 0 ∧ P.totalDegree = n := by
    rw [algebraicIndependent_iff] at hT
    push_neg at hT
    obtain ⟨P, w790002, hP0⟩ := hT
    exact ⟨_, P, hP0, w790002, rfl⟩
  obtain ⟨P, hP0, w790002, w773064⟩ := Nat.find_spec hex
  have w159613 : ∀ Q : MvPolynomial ι L, Q.totalDegree < Nat.find hex → aeval T Q = 0 → Q = 0 :=
    fun Q hQ w869645 => by
      by_contra w307765
      exact Nat.find_min hex hQ ⟨Q, w307765, w869645, rfl⟩
  have hconst : ¬(P = C (P.coeff 0)) := by
    intro hC
    rw [hC, aeval_C, map_eq_zero_iff _ (algebraMap L K).injective] at w790002
    exact hP0 (by rw [hC, w790002, map_zero])
  obtain ⟨i, hi⟩ : ∃ i, pderiv i P ≠ 0 := by
    by_contra H
    push_neg at H
    exact hconst (w559362 P H)
  have w795580 : (pderiv i P).totalDegree < Nat.find hex := by
    rcases hd : P.totalDegree with _ | m
    · exact absurd (totalDegree_eq_zero_iff_eq_C.mp hd) hconst
    · have := w585398 P i (le_of_eq hd)
      omega
  have w713276 : aeval T (pderiv i P) ≠ 0 := fun h => hi (w159613 _ w795580 h)
  have hrel : ∑ j, aeval T (pderiv j P) • KaehlerDifferential.D L K (T j) = 0 := by
    rw [← w936188, w790002, map_zero]
  exact Fintype.not_linearIndependent_iff.mpr ⟨_, hrel, i, w713276⟩

end Relations

section Bases
variable {L F : Type} [Field L] [Field F] [Algebra L F]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w416647 {g : ℕ} {T : Fin g → F} (hT : v359387 L T) :
    IsTranscendenceBasis L T := by
  obtain ⟨hind, hfin⟩ := hT
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.trans (Algebra.adjoin L (Set.range T)) (IntermediateField.adjoin L (Set.range T)) F

def w453405 (hK : w495811) [CharZero L] {ι : Type} {x : ι → F}
    (hx : IsTranscendenceBasis L x) : Module.Basis ι F Ω[F⁄L] :=
  Module.Basis.mk (hK L F ι x hx).1 (hK L F ι x hx).2.ge

theorem w651991 (hK : w495811) [CharZero L] {ι : Type} {x : ι → F}
    (hx : IsTranscendenceBasis L x) (i : ι) : w453405 hK hx i = KaehlerDifferential.D L F (x i) :=
  Module.Basis.mk_apply _ _ _

theorem w152410 (hK : w495811) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : AlgebraicIndependent L T) : v489398 L 1 T ≠ 0 := by
  classical
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_superset (R := L) (s := Set.range T) hT.to_subtype_range
  let b := w453405 hK ht
  let τ : Fin g → t := fun j => ⟨T j, w082701 ⟨j, rfl⟩⟩
  simp only [v489398, one_smul]
  refine w641584 _ (fun j => b.coord (τ j)) fun i j => ?_
  have hb : KaehlerDifferential.D L F (T i) = b (τ i) := (w651991 hK ht (τ i)).symm
  rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have : τ i = τ j ↔ i = j := ⟨fun h => hT.injective (congrArg Subtype.val h), fun h => h ▸ rfl⟩
  simp only [this]

theorem w273714 (hK : w495811) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : v359387 L T) (ω : ⋀[F]^g Ω[F⁄L]) : ∃! ψ, ω = v489398 L ψ T := by
  classical
  have w802162 := w416647 hT
  let b := w453405 hK w802162
  have hb : ∀ j, b j = KaehlerDifferential.D L F (T j) := w651991 hK w802162
  have w713276 := w152410 hK hT.1
  simp only [v489398, one_smul] at w713276
  refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => smul_left_injective F w713276 (hp.symm.trans hq)
  have hmem : ω ∈ Submodule.span F (Set.range (exteriorPower.ιMulti F g (M := Ω[F⁄L]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨Matrix.det (fun i j => b.repr (v i) j), ?_⟩
    have w573381 : ∀ i, v i = ∑ j, b.repr (v i) j • KaehlerDifferential.D L F (T j) := fun i => by
      conv_lhs => rw [← b.sum_repr (v i)]
      simp only [hb]
    calc exteriorPower.ιMulti F g v
        = exteriorPower.ιMulti F g (fun i => ∑ j, b.repr (v i) j • KaehlerDifferential.D L F (T j)) :=
          congrArg _ (funext w573381)
      _ = _ := w890030 _ _
  | zero => exact ⟨0, by simp [v489398]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by simp [v489398, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c * p, by simp [v489398, mul_smul]⟩

theorem w272403 {g : ℕ} {T T' : Fin g → F} (hT : v359387 L T)
    (hT' : AlgebraicIndependent L T') : v359387 L T' := by
  classical
  have w802162 := w416647 hT
  have htb' : IsTranscendenceBasis L T' :=
    hT'.isTranscendenceBasis_of_trdeg_le_of_finite w802162.cardinalMk_eq_trdeg.ge
  refine ⟨hT', ?_⟩
  haveI : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) F := hT.2
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range T')) F := htb'.isAlgebraic_field
  let K := IntermediateField.adjoin L (Set.range T)
  let K' := IntermediateField.adjoin L (Set.range T')
  let b := Module.finBasis K F
  let S : Set F := Set.range T ∪ Set.range (fun k => (b k : F))
  have hle : K ≤ (IntermediateField.adjoin K' S).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun z hz => IntermediateField.subset_adjoin K' S (Or.inl hz)
  have hS : IntermediateField.adjoin K' S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← b.sum_repr y]
    refine IntermediateField.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact IntermediateField.mul_mem _ (hle (b.repr y k).2)
      (IntermediateField.subset_adjoin K' S (Or.inr ⟨k, rfl⟩))
  haveI : Finite S := ((Set.finite_range T).union (Set.finite_range _)).to_subtype
  have hfd : FiniteDimensional K' (IntermediateField.adjoin K' S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [hS] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

theorem w084470 (hK : w495811) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : v359387 L T) : ∃ D : Fin g → Derivation L F F,
      ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j) := by
  have w802162 := w416647 hT
  refine ⟨fun j => ((w453405 hK w802162).coord j).compDer (KaehlerDifferential.D L F), fun f => ?_⟩
  conv_lhs => rw [← (w453405 hK w802162).sum_repr (KaehlerDifferential.D L F f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w651991]
  rfl

end Bases

theorem w562622 (hK : w495811) : w036140 := by
  unfold w036140 w135282
  intro L F _ _ _ _ g T
  refine ⟨fun φ f a h => ?_, ⟨fun hT => w152410 hK hT, fun h => ?_⟩,
    fun hT => ⟨w273714 hK hT, fun T' hT' => w272403 hT hT',
      w084470 hK hT⟩⟩
  · simp only [v489398]
    rw [show (fun i => KaehlerDifferential.D L F (f i)) = fun i => ∑ j, a i j • KaehlerDifferential.D L F (T j)
      from funext h, w890030, smul_smul]
  · by_contra hT
    apply h
    simp only [v489398, one_smul]
    exact AlternatingMap.map_linearDependent _ _ (w008842 T hT)

end w135282

public theorem w426880 : w036140 :=
  w135282.w562622 w135282.w173441

end w439130.w611278.Dual
