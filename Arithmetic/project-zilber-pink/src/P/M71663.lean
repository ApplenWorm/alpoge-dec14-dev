import Mathlib
import P.M62595
import P.M54936
import P.M04592
import P.M03001
import P.M90652
import P.M11879
import P.M56658
import P.M58626
import P.M60410
import P.M14833
import P.M97975
import P.M40863
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w100673

open w099071 (w528275 w974330 w687955 w340002)

noncomputable section

def w252928 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial w340002)) : MvPolynomial (Fin n) w340002 :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (w099071.C.w238573.w280127 (r := 0) Ψ)

theorem w305222 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial w340002)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (w252928 i k Ψ) =
      Polynomial.evalEval (v i) (v k) (w099071.C.w211169 w340002 Ψ) := by
  unfold w252928
  rw [MvPolynomial.aeval_rename, w099071.C.w238573.w470427]
  rfl

theorem w728827 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) w340002, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap w340002 ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : w528275 N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ w687955 q) :
    w528275 N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (w099071.w684496 _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := w099071.C.w345289 N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (w252928 i k (Ψ j)) (by rw [w305222]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, w305222] at h2
  exact h2

theorem w032472 : w211692.Z.w293061 := by
  intro n q _ x hx hgen
  have w881154 : ∀ (N : ℕ) (i k : Fin n), w528275 N (x i) (x k) → ∀ y ∈ w687955 q, w528275 N (y i) (y k) :=
    fun N i k hN y hy => w728827 q x hgen N i k hN y hy
  refine ⟨w881154, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, w144612⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact w144612 x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, w144612⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := w144612 x (Set.mem_singleton x)
      obtain ⟨N, hN2, w291209⟩ := (w099071.J.w128835 c).1 hc
      have w645461 : c ∈ algebraicClosure ℚ ℂ := w099071.C.w340488 N hN2 c w291209
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, w645461⟩ : w340002)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => w881154 N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071 (w528275 w974330 w687955 w340002)

noncomputable section

theorem w218385 {σ : Type} {K0 w456038 : IntermediateField ℚ ℂ} (h : K0 ≤ w456038) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* w456038) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem w326542 {σ : Type} {K0 w456038 : IntermediateField ℚ ℂ} (h : K0 ≤ w456038)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap w456038 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* w456038) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem w674982 {ι : Type} {K0 w456038 : IntermediateField ℚ ℂ} (h : K0 ≤ w456038) {y : ι → ℂ}
    (hy : AlgebraicIndependent w456038 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [w218385 h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem w039295 {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem w906685 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (w250134 : Type) (_ : Finite w250134) (g : w250134 → Fin n), Nat.card w250134 = w211692.w455328 q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← w039295, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨w250134, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite w250134 := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : w211692.w455328 q = Nat.card w250134 := by
    unfold w211692.w455328
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : w250134 → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : w250134 → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨w250134, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem w691511 {n : ℕ} (w456038 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {w250134 : Type} (g : w250134 → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent w456038 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap w456038 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap w456038 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [w039295, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap w456038 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, w039295]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have w911673 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [w911673, map_zero])

theorem w254264 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (w573381 : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, w573381 c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem w995784 (h3a : w574342) (w233372 : w617873) (w456038 : IntermediateField ℚ ℂ) (w578897 : Countable w456038)
    {L : Type} [Field L] [Algebra w456038 L] {n : ℕ} (w229205 : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin w456038 (Set.range w229205)) L] {w250134 : Type} (g : w250134 → Fin n)
    (hu : AlgebraicIndependent w456038 (fun s => w229205 (g s))) :
    ∃ ι : L →ₐ[w456038] ℂ, AlgebraicIndependent w456038 (fun s => ι (w229205 (g s))) := by
  classical
  obtain ⟨u, w905690, hut, w108786⟩ := exists_isTranscendenceBasis_between (R := w456038)
    (Set.range (fun s => w229205 (g s))) (Set.range w229205) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range w229205).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent w456038 b := w108786.1.comp e.symm e.symm.injective
  have w877478 : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have w723798 : Algebra.IsAlgebraic (IntermediateField.adjoin w456038 (Set.range b)) L := by
    rw [w877478]
    exact w108786.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a w456038 w578897 (Nat.card u)
  obtain ⟨ι, hι⟩ := w233372 w456038 L (Nat.card u) b hb w723798 t ht
  have hmem : ∀ s, w229205 (g s) ∈ u := fun s => w905690 ⟨s, rfl⟩
  let φ : w250134 → Fin (Nat.card u) := fun s => e ⟨w229205 (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : w229205 (g s) = w229205 (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (w229205 (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = w229205 (g s) := by
      show ((e.symm (e ⟨w229205 (g s), hmem s⟩) : u) : L) = w229205 (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (w229205 (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem w485809 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem w750958 {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem w431891 (h3a : w574342) (w233372 : w617873) {n : ℕ} (w456038 : IntermediateField ℚ ℂ)
    (w578897 : Countable w456038) (p : Ideal (MvPolynomial (Fin n) w456038)) [p.IsPrime]
    {w250134 : Type} (g : w250134 → Fin n)
    (hind : AlgebraicIndependent w456038 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) w456038, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent w456038 (fun s => x (g s)) := by
  classical
  haveI := w254264 (K := w456038) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← w039295, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := w485809 (K := w456038) _ hind
  obtain ⟨ι, hι⟩ := w995784 h3a w233372 w456038 w578897
    (fun i => algebraMap (MvPolynomial (Fin n) w456038 ⧸ p) (FractionRing (MvPolynomial (Fin n) w456038 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) w456038,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) w456038 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) w456038 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) w456038 ⧸ p) (FractionRing (MvPolynomial (Fin n) w456038 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [w750958, w039295]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) w456038 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) w456038 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) w456038 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem v950857 (h3a : w574342) (w233372 : w617873) {n : ℕ} (w456038 : IntermediateField ℚ ℂ)
    (w578897 : Countable w456038) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (w648733 : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (w648733 : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ w648733, g ∈ Set.range (MvPolynomial.map (algebraMap w456038 ℂ))) :
    ∃ x ∈ w687955 q, (∃ (w250134 : Type) (_ : Finite w250134) (y : w250134 → Fin n), Nat.card w250134 = w211692.w455328 q ∧
        AlgebraicIndependent w456038 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) w456038, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap w456038 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap w456038 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨w250134, hfin, g, hcard, hC⟩ := w906685 q
  obtain ⟨x, hrel, w307406, hind⟩ :=
    w431891 h3a w233372 w456038 w578897 (q.comap (MvPolynomial.map (algebraMap w456038 ℂ))) g (w691511 w456038 q g hC)
  refine ⟨x, ?_, ⟨w250134, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (w648733 : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap w456038 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact w307406 G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem w395954 (h3a : w574342) (w233372 : w617873) : w921263 := by
  intro n q hq K0 hK0
  classical
  obtain ⟨w648733, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let w779472 : Finset ℂ := w648733.biUnion (fun g => g.coeffs)
  let w421579 : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (w779472 : Set ℂ)
  let w456038 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ w421579
  have w935674 : w421579.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union w779472.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (w099071.C.w238573.w555196 z hz).isAlgebraic)
  have w578897 : Countable w456038 := by
    have e : (w456038 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ w421579) : Set ℂ) := by
      show ((w456038.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ w421579)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ w421579) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union w935674)
    have h3 : ((w456038 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have w668878 : K0 ≤ w456038 := fun z hz => IntermediateField.subset_adjoin ℚ w421579 (Or.inl (Or.inl hz))
  have w305288 : algebraicClosure ℚ ℂ ≤ w456038 :=
    fun z hz => IntermediateField.subset_adjoin ℚ w421579 (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ w648733, g ∈ Set.range (MvPolynomial.map (algebraMap w456038 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ w456038 :=
      IntermediateField.subset_adjoin ℚ w421579 (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨w250134, _, y, hcard, hind⟩, hrel⟩ := v950857 h3a w233372 w456038 w578897 q hq w648733 hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have w128787 : AlgebraicIndependent K0 (fun s => x (y s)) := w674982 w668878 hind
    unfold w211692.v857391
    rw [← hcard]
    calc ((Nat.card w250134 : ℕ) : ℕ∞) = ENat.card w250134 := (ENat.card_eq_coe_natCard w250134).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := w128787.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact w128787.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion w305288 : _ →+* w456038) F)
      (by rw [w218385 w305288]; exact hF)
    rwa [w326542] at h1

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071.P

noncomputable section

def w385053 : ℂ →+* v129527 where
  toFun := v129527.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem w671313 (c : ℂ) : ev (w385053 c) = c := rfl

theorem w974166 : ev.comp w385053 = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem w940261 {f : v129527} (hf : ev f ≠ 0) : IsUnit f := by
  have w029106 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := w099071.P.w423271.2.1 f w029106
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, w921244, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem w016355 {w450000 σ : Type} [Field w450000] [Algebra w450000 ℂ] (Y : σ → v129527) (F : MvPolynomial σ w450000) :
    ev (MvPolynomial.eval₂ (w385053.comp (algebraMap w450000 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem w544951 (w450000 : Type) [Field w450000] [Algebra w450000 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent w450000 (fun i : I => x0 i))
    (Y : I → v129527) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ w425015 : IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n))) →+* v129527,
      (∀ a, ev (w425015 a) = a) ∧
      (∀ i : I, w425015 ⟨x0 i, IntermediateField.subset_adjoin w450000 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : w450000, w425015 (algebraMap w450000 _ c) = w385053 (algebraMap w450000 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin w450000 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I w450000) ≃ₐ[w450000] IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I w450000,
      ((E (algebraMap (MvPolynomial I w450000) (FractionRing (MvPolynomial I w450000)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I w450000 →+* v129527 := MvPolynomial.eval₂Hom (w385053.comp (algebraMap w450000 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [w016355]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I w450000), IsUnit (ψ y) := by
    intro y
    apply w940261
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I w450000) →+* v129527 :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I w450000)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have w000881 : ev.comp lift = (algebraMap (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I w450000) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I w450000))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I w450000)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun w000881 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin w450000 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I w450000) (FractionRing (MvPolynomial I w450000)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply w450000 (MvPolynomial I w450000) (FractionRing (MvPolynomial I w450000)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071.P

noncomputable section

theorem w952524 {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (w425015 : K1 →+* v129527) (w018247 : ∀ a, ev (w425015 a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* v129527, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = w425015 a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 v129527 := w425015.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have w565780 : ((minpoly K1 pb.gen).map w425015).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext w018247
  have w432456 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have w713276 : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have w098827 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos w713276).2 w432456
    omega
  obtain ⟨y, hy0, hyr⟩ := w099071.P.w386771 ((minpoly K1 pb.gen).map w425015) (pb.gen : ℂ)
    (by rw [w565780]; exact w098827)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let w588466 : v129527 →ₐ[K1] ℂ := { ev with commutes' := fun a => w018247 a }
  have w855606 : w588466.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun w855606 z

theorem w962062 (w450000 : Type) [Field w450000] [Algebra w450000 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent w450000 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → v129527) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → v129527, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) w450000, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (w385053.comp (algebraMap w450000 ℂ)) Z F = 0 := by
  classical
  obtain ⟨w425015, w772505, w126268, hφc⟩ := w544951 w450000 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, w573060, w528013⟩ := w952524 L w425015 w772505
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → v129527 := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => w573060 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin w450000 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, w528013, w126268]
  · let ρ : MvPolynomial (Fin n) w450000 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap w450000 (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (w385053.comp (algebraMap w450000 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show w385053 (algebraMap w450000 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap w450000 (IntermediateField.adjoin w450000 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, w528013, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071.P Filter Topology

noncomputable section

theorem w513606 {z : ℂ} (hz : 0 < z.im) : w211692.w478872 z = w099071.w478872 z := by
  unfold w211692.w478872 w099071.w478872
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem w529030 {z0 : ℂ} (w333658 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => w211692.w478872 (z0 + s)) 0 := by
  have h := w099071.P.w171634.w406814 (z0 := z0) w333658
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((w099071.A.w567072.w755986).mem_nhds w333658)] with s hs
  exact (w513606 hs).symm

theorem w152903 {w450000 σ : Type} [Field w450000] [Algebra w450000 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ w450000) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : w400965) =
      MvPolynomial.eval₂ ((v129527.subtype.comp w385053).comp (algebraMap w450000 ℂ))
        (fun k => ((H k : ℂ → ℂ) : w400965)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem w009814 {w450000 σ : Type} [Field w450000] [Algebra w450000 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ w450000) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem w247577 {z0 : ℂ} (w333658 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => w211692.w478872 (z0 + s) - x) 0) :
    w686204.w401006 (fun s => w211692.w478872 (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => w211692.w478872 (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := w686204.w638082 _ A
    rw [h0] at h2
    have h3 : v688623 (0 : v129527) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (w559492 (0 : v129527))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, w099071.w478872 w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (w099071.A.w567072.w755986).mem_nhds w333658] with w hw w648883
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← w513606 w648883]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ w099071.w478872 w099071.v017302 := by
    intro z hz
    have h4 := w099071.P.w171634.w406814 hz
    have h5 : AnalyticAt ℂ (fun w => w099071.w478872 (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have w214820 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    w099071.A.w567072.w495770 w333658 h3
  obtain ⟨w, hw, w713276⟩ := w099071.P.w171634.w367404 w099071.J.w191729 x
  exact w713276 (w214820 hw)

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071.P Filter Topology

noncomputable section

theorem w822504 {z0 : ℂ} (w333658 : 0 < z0.im) (x : ℂ) (hx : w211692.w478872 z0 = x) (w493300 : v129527)
    (w512847 : ev w493300 = x) (H : ℂ → ℂ) (hH : v688623 w493300 =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (w364495 : ℂ → ℂ), AnalyticAt ℂ w364495 0 ∧ w364495 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, w211692.w478872 (z0 + w364495 u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => w211692.w478872 (z0 + s) - x) 0 :=
    (w529030 w333658).sub analyticAt_const
  let h := w686204.w401006 (fun s => w211692.w478872 (z0 + s) - x) hA
  let y := w493300 - w385053 x
  have w767044 : h ≠ 0 := w247577 w333658 x hA
  have w842898 : ev h = 0 := by
    show w211692.w478872 (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have w550728 : ev y = 0 := by
    show ev (w493300 - w385053 x) = 0
    rw [map_sub, w512847, w671313, sub_self]
  obtain ⟨m, ψ, w774950, hcomp⟩ := w099071.P.w365976 h y w767044 w842898 w550728
  obtain ⟨w364495, w233456, w525059, w408999⟩ := w686204.v153612 ψ
  refine ⟨m, w364495, w233456, w408999.trans w774950, ?_⟩
  have h1 : v688623 h =ᶠ[𝓝 0] (fun s => w211692.w478872 (z0 + s) - x) := w686204.w638082 _ _
  have hT : Tendsto w364495 (𝓝 0) (𝓝 0) := by
    have h2 := w233456.continuousAt.tendsto
    rwa [w408999, w774950] at h2
  have w286934 : Tendsto (v688623 ψ) (𝓝 0) (𝓝 0) := hT.congr' w525059.symm
  have h2 : ∀ᶠ s in 𝓝 0, v688623 h (v688623 ψ s) = w211692.w478872 (z0 + v688623 ψ s) - x := w286934.eventually h1
  have h3 : v688623 (w444202 m y) =ᶠ[𝓝 0] fun s => v688623 y (s ^ (m : ℕ)) := w686204.w991199 m y
  have h4 : v688623 y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [w559492]
    show ((w493300 : w400965) - ((w385053 x : v129527) : w400965)) = _
    rw [← w559492 w493300, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, v688623 y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (w322321 m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, w525059] with s a b c d e'
  have w911673 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at w911673
  exact sub_left_injective w911673

end

end w211692.Z.w100673

namespace w211692.Z.w100673

open w099071.P Filter Topology

noncomputable section

theorem w495273 : w211692.Z.w074002 := by
  intro w450000 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => w099071.J.w124687 (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have w333658 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have w571073 : ∀ i, w211692.w478872 (z0 i) = x0 i := by
    intro i
    show w211692.w478872 (τ i : ℂ) = x0 i
    rw [w513606 (τ i).coe_im_pos, w099071.w018188]
    exact hτ i
  let Y : I → v129527 := fun i => w686204.w401006 (fun s => w211692.w478872 (z0 i + s)) (w529030 (w333658 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show w211692.w478872 (z0 i + 0) = x0 i
    rw [add_zero, w571073]
  obtain ⟨Z, w655231, w027708, w398161⟩ := w962062 w450000 x0 I hind halg Y hY
  choose H w249842 w248543 w152520 using fun k => w686204.v153612 (Z k)
  have w270241 : ∀ k : Fin n, ∃ (m : ℕ+) (w364495 : ℂ → ℂ), AnalyticAt ℂ w364495 0 ∧ w364495 0 = 0 ∧
      (k ∈ I → m = 1 ∧ w364495 = id) ∧ ∀ᶠ u in 𝓝 0, w211692.w478872 (z0 k + w364495 u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : v688623 (Z k) =ᶠ[𝓝 0] fun s => w211692.w478872 (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from w655231 ⟨k, hk⟩]
        exact w686204.w638082 _ _
      filter_upwards [h1.symm.trans (w248543 k)] with u hu
      simpa using hu
    · obtain ⟨m, w364495, hg, hg0, w000881⟩ :=
        w822504 (w333658 k) (x0 k) (w571073 k) (Z k) (w027708 k) (H k) (w248543 k)
      exact ⟨m, w364495, hg, hg0, fun h => absurd h hk, w000881⟩
  choose m w364495 w233456 w408999 hI w000881 using w270241
  let e : ℕ := ∏ k, (m k : ℕ)
  have w049095 : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let w770129 : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, w770129 k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (w049095 k)
  have w190203 : ∀ k, 0 < w770129 k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (w049095 k)) (m k).pos
  let w101007 : Fin n → ℂ → ℂ := fun k s => z0 k + w364495 k (s ^ w770129 k)
  have w750698 : ∀ k ∈ I, ∀ s, w101007 k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : w770129 k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + w364495 k (s ^ w770129 k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ w770129 k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (w770129 k)).tendsto (0 : ℂ)
    rwa [zero_pow (w190203 k).ne'] at h1
  have w461878 : ∀ k, AnalyticAt ℂ (w101007 k) 0 := fun k =>
    analyticAt_const.add ((w233456 k).comp_of_eq (analyticAt_id.pow _) (by simp [(w190203 k).ne']))
  have w019127 : ∀ k, w101007 k 0 = z0 k := fun k => by simp [w101007, zero_pow (w190203 k).ne', w408999 k]
  have w186698 : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), w211692.w478872 (w101007 k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (w000881 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (w101007 k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (w101007 k 0), 0 < w.im :=
      (w099071.A.w567072.w755986).mem_nhds (by rw [w019127]; exact w333658 k)
    exact (w461878 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, w993752⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (w249842 k).eventually_analyticAt))
  have w694705 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have w706548 : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact w706548.eventually (Metric.ball_mem_nhds 0 hr)
  have w264725 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (w211692.w478872 (w101007 k s) = H k (s ^ e) ∧ 0 < (w101007 k s).im ∧ AnalyticAt ℂ (w101007 k) s) :=
    w694705.and (Filter.eventually_all.2 fun k =>
      (w186698 k).and ((hIm k).and (w461878 k).eventually_analyticAt))
  obtain ⟨δ, hδ, w430600⟩ := Metric.eventually_nhds_iff_ball.1 w264725
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → w091487 → ℂ := fun k t => w101007 k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) w450000) (t : w091487),
      MvPolynomial.aeval (fun i => w211692.w478872 (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := w430600 _ (hball t t.2)
    have h2 : (fun i => w211692.w478872 (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((w430600 _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => w101007 k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (w101007 k) ((ρ * t : ℝ) : ℂ) := ((w430600 _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := w101007 k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (w009814 H 0 (fun k => w249842 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have w660186 : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have w096747 : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have w568790 : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont w660186 w096747
    have w736210 : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := w568790.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [w096747]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [w152520 k, w027708 k]
      rw [h4]
    rw [← h3]
    exact w736210
  · have w732136 : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : w400965) =
        ((0 : ℂ → ℂ) : w400965) := by
      rw [w152903]
      have h1 : (fun k => ((H k : ℂ → ℂ) : w400965)) = fun k => ((Z k : v129527) : w400965) := by
        funext k
        rw [← w559492 (Z k)]
        exact (Germ.coe_eq.2 (w248543 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left v129527.subtype (w385053.comp (algebraMap w450000 ℂ)) Z F
      rw [w398161 F hF, map_zero] at h2
      exact h2.symm
    have w579418 : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 w732136
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => w009814 H u (fun k => w993752 u hu k) F
    have w214820 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) w579418
    intro t
    rw [hQ F t]
    exact w214820 (w430600 _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show w101007 i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ w101007 i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [w750698 i hi, w750698 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show w101007 i _ - w101007 i' _ = _
    rw [w750698 i hi, w750698 i' hi']
    ring

end

end w211692.Z.w100673

namespace w211692.Z.w100673

theorem w314484 : w211692.Z.w921263 := w395954 w211692.Z.w197219.w891605 w211692.Z.w197219.w479984

end w211692.Z.w100673
