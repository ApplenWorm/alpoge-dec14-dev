module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module Polynomial IntermediateField Finset w439130.V

namespace w772305

section Homogeneous
variable {L : Type} [Field L]

def w475112 {A : Type} [CommRing A] [Algebra L A] (G : L[X][X]) (N : ℕ) (a b v w : A) : A :=
  ∑ i ∈ range (N + 1), ∑ l ∈ range (N + 1),
    algebraMap L A ((G.coeff i).coeff l) * a ^ l * b ^ (N - l) * v ^ i * w ^ (N - i)

theorem w907348 {A B : Type} [CommRing A] [Algebra L A] [CommRing B] [Algebra L B] (f : A →ₐ[L] B)
    (G : L[X][X]) (N : ℕ) (a b v w : A) : f (w475112 G N a b v w) = w475112 G N (f a) (f b) (f v) (f w) := by
  simp [w475112, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem eval₂_eq_sum {F : Type} [Field F] [Algebra L F] {G : L[X][X]} {N : ℕ} (hG : w027929 G N) (x y : F) :
    G.eval₂ (aeval x).toRingHom y =
      ∑ i ∈ range (N + 1), ∑ l ∈ range (N + 1), algebraMap L F ((G.coeff i).coeff l) * x ^ l * y ^ i := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hG.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range' (Nat.lt_succ_of_le (hG.2 i)), sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]

theorem w825666 {F : Type} [Field F] [Algebra L F] {G : L[X][X]} {N : ℕ} (hG : w027929 G N) (a v : F) {b w : F}
    (hb : b ≠ 0) (hw : w ≠ 0) : w475112 G N a b v w = b ^ N * w ^ N * G.eval₂ (aeval (a / b)).toRingHom (v / w) := by
  rw [eval₂_eq_sum hG, mul_sum]
  unfold w475112
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hl' : l ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hb' : b ^ N = b ^ l * b ^ (N - l) := by rw [← pow_add, Nat.add_sub_cancel' hl']
  have hw' : w ^ N = w ^ i * w ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [div_pow, div_pow, hb', hw']
  field_simp

theorem w435120 (G : L[X][X]) (x y : L) : G.evalEval x y = G.eval₂ (aeval x).toRingHom y := by
  have h : (aeval x : L[X] →ₐ[L] L).toRingHom = evalRingHom x := by ext p <;> simp
  rw [h, evalEval, ← coe_evalRingHom, eval, hom_eval₂]
  simp

end Homogeneous

section Constants
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def v996365 (d : Derivation k F F) : Subfield F where
  carrier := {x | d x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := d.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := d.map_zero
  neg_mem' {a} ha := by simp_all
  inv_mem' a ha := by simp_all [Derivation.leibniz_inv]

theorem w115715 {n : Type} [Fintype n] [DecidableEq n] (d : Derivation k F F) (N : Matrix n n F)
    (h : ∀ a b, d (N a b) = 0) (a b : n) : d (N⁻¹ a b) = 0 := by
  let S := v996365 d
  let N₀ : Matrix n n S := fun a b => ⟨N a b, h a b⟩
  have hN : N = S.subtype.mapMatrix N₀ := rfl
  show N⁻¹ a b ∈ S
  rw [hN, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul]
  exact S.mul_mem (S.inv_mem (SetLike.coe_mem _)) (SetLike.coe_mem _)
end Constants

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)

theorem w696095 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.v185394) : P.pd (.inr i) (w006719 P j a b) = 0 :=
  w115715 _ _ (fun b' c => by
    simp only [Matrix.of_apply, v821038, P.w981607]
    exact ite_eq_right_iff.mpr fun h => (hi ⟨c, (Sum.inr_injective h).symm⟩).elim) a b

theorem w314573 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.v185394) :
    P.pd (.inr i) (w495069 P j a i) = ∑ b, w006719 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp [w495069, Derivation.leibniz, w696095 P j hi, v821038, P.w981607]

theorem w889556 {i o : M} (hi : i ∉ Set.range j) (ho : i ≠ o) (a : 𝓑.v185394) :
    P.pd (.inr i) (w495069 P j a o) = 0 := by
  simp [w495069, Derivation.leibniz, w696095 P j hi, v821038, P.w981607, ho]
end Values

section Extension
variable {k K L E : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Field E] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E] (y : K →ₐ[k] E)

omit [Algebra k L] [IsScalarTower k L E] in
theorem w429599
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    {ι : Type} {f : ι → K} (hf : LinearIndependent k f) : LinearIndependent L (y ∘ f) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := s.equivFin
  exact (linearIndependent_equiv e.symm).mp (hy _ _ (hf.comp _ (Subtype.val_injective.comp e.symm.injective)))

abbrev toExt : TensorProduct k L K →ₐ[L] E := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L E) y

theorem w697702
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) :
    Function.Injective (toExt (L := L) y) := by
  let b := Module.Basis.ofVectorSpace k K
  let bL := Algebra.TensorProduct.basis L b
  have h : (toExt (L := L) y).toLinearMap = bL.constr L (y ∘ b) :=
    bL.ext fun i => by rw [Module.Basis.constr_basis]; simp [bL, Algebra.TensorProduct.basis_apply]
  have := bL.injective_constr_of_linearIndependent (R₂ := L) (w429599 y hy b.linearIndependent)
  rw [← h] at this
  exact this

theorem w036655 {t s : K} (h : v024771 k t s) :
    y s • KaehlerDifferential.D L E (y t) ∈ w097822 L E := by
  let _ : Algebra K E := y.toRingHom.toAlgebra
  have _ : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun c => (y.commutes c).symm
  let μ := KaehlerDifferential.map k L K E
  have hμ : ∀ c u : K, μ (c • KaehlerDifferential.D k K u) = y c • KaehlerDifferential.D L E (y u) := fun c u => by
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E c]
    rfl
  unfold v024771 w097822 at h
  unfold w097822
  rw [Submodule.mem_iInf] at h ⊢
  intro O
  rw [Submodule.mem_iInf]
  intro hO
  have w494166 : ∀ c : k, algebraMap k K c ∈ O.comap y.toRingHom := fun c => by
    show y (algebraMap k K c) ∈ O
    rw [y.commutes, IsScalarTower.algebraMap_apply k L E]
    exact hO _
  have h' := Submodule.mem_iInf _ |>.mp (h (O.comap y.toRingHom)) w494166
  rw [← hμ]
  refine Submodule.span_induction (p := fun x _ => μ x ∈ Submodule.span L _) ?_ ?_ ?_ ?_ h'
  · rintro _ ⟨c, hc, u, hu, rfl⟩
    exact Submodule.subset_span ⟨y c, hc, y u, hu, hμ c u⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    have : μ (c • a) = algebraMap k L c • μ a := by
      rw [← algebraMap_smul K c a, map_smul, ← algebraMap_smul E (algebraMap k K c) (μ a),
        ← algebraMap_smul E (algebraMap k L c) (μ a)]
      congr 1
      exact (y.commutes c).trans (IsScalarTower.algebraMap_apply k L E c)
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem w923840 (t : K) (d : Derivation k K K)
    (hK : ∀ g : K, KaehlerDifferential.D k K g = d g • KaehlerDifferential.D k K t)
    (hE : adjoin L (Set.range y) = ⊤) (D : Derivation k E E) (hD : ∀ c, D (algebraMap L E c) = 0)
    (w215061 : ∀ f, D (y f) = y (d f)) (f : E) :
    KaehlerDifferential.D L E f = D f • KaehlerDifferential.D L E (y t) := by
  let _ : Algebra K E := y.toRingHom.toAlgebra
  have _ : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun c => (y.commutes c).symm
  let ω := KaehlerDifferential.D L E (y t)
  let S : IntermediateField L E :=
    { carrier := {f | KaehlerDifferential.D L E f = D f • ω}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        simp only [Derivation.leibniz, ha, hb, smul_smul, smul_eq_mul, add_smul]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        simp [ha, hb, add_smul]
      zero_mem' := by simp
      algebraMap_mem' := fun c => by simp [hD]
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Derivation.leibniz_inv, Derivation.leibniz_inv, ha, smul_smul, smul_eq_mul] }
  have hsub : Set.range y ⊆ S := by
    rintro _ ⟨g, rfl⟩
    show KaehlerDifferential.D L E (y g) = D (y g) • ω
    have := congrArg (KaehlerDifferential.map k L K E) (hK g)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E (d g)] at this
    rw [w215061]
    exact this
  have := adjoin_le_iff.mpr hsub
  rw [hE] at this
  exact this (mem_top : f ∈ (⊤ : IntermediateField L E))
end Extension


section Model
variable {k K L E : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Field E] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E] (y : K →ₐ[k] E)

omit [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E] in
theorem w546874 {t u : K} {G : k[X][X]} (h : w887255 G t u) (A : ℕ) :
    LinearIndependent k fun p : Fin A × Fin G.natDegree => t ^ (p.1 : ℕ) * u ^ (p.2 : ℕ) := by
  have hfin : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)
  have htop : k⟮t⟯⟮u⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact h.adjoin_eq
  have hint : IsIntegral k⟮t⟯ u := .of_finite _ _
  have w795580 : (minpoly k⟮t⟯ u).natDegree = G.natDegree := by
    rw [← adjoin.finrank hint, h.natDegree_eq]
    exact (congrArg (fun S : IntermediateField k⟮t⟯ K => finrank k⟮t⟯ S) htop).trans finrank_top'
  have hc : LinearIndependent k⟮t⟯ fun b : Fin G.natDegree => u ^ (b : ℕ) :=
    (linearIndependent_equiv (finCongr w795580)).mp (linearIndependent_pow (K := k⟮t⟯) u)
  have ht : LinearIndependent k fun a : Fin A => t ^ (a : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hp0 : aeval t (∑ a : Fin A, monomial (a : ℕ) (g a)) = 0 := by
      simpa [map_sum, aeval_monomial, Algebra.smul_def] using hg
    have hp : (∑ a : Fin A, monomial (a : ℕ) (g a)) = 0 := by
      by_contra hp
      exact h.transcendental ⟨_, hp, hp0⟩
    have := congrArg (coeff · (a : ℕ)) hp
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using this
  have hb : LinearIndependent k fun a : Fin A => (AdjoinSimple.gen k t) ^ (a : ℕ) :=
    LinearIndependent.of_comp (k⟮t⟯.val.toLinearMap) (by simpa [Function.comp_def] using ht)
  convert linearIndependent_smul hb hc using 1
  funext p
  simp [Algebra.smul_def]


omit [IsScalarTower k L E] in
theorem v596929 (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    {G : k[X][X]} {t u : K} (h : w887255 G t u) (w592256 : Transcendental L (y t)) (hadj : L⟮y t, y u⟯ = ⊤)
    (w432456 : G.eval₂ ((aeval (y t) : L[X] →ₐ[L] E).toRingHom.comp (mapRingHom (algebraMap k L))) (y u) = 0) :
    finrank L⟮y t⟯ E = G.natDegree := by
  set T := y t
  set U := y u
  let w298886 : k[X] →+* L⟮T⟯ := (aeval (AdjoinSimple.gen L T)).toRingHom.comp (mapRingHom (algebraMap k L))
  have w167635 : ∀ p, algebraMap L⟮T⟯ E (w298886 p) = aeval T (p.map (algebraMap k L)) := fun p => by
    simp only [w298886, RingHom.comp_apply, coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have w860469 : (algebraMap L⟮T⟯ E).comp w298886 = (aeval T : L[X] →ₐ[L] E).toRingHom.comp (mapRingHom (algebraMap k L)) :=
    RingHom.ext w167635
  have hinj : Function.Injective w298886 := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : aeval T (p.map (algebraMap k L)) = 0 := by rw [← w167635 p, hp, map_zero]
    have h2 : p.map (algebraMap k L) = 0 := by
      by_contra h2
      exact w592256 ⟨_, h2, h1⟩
    exact (Polynomial.map_eq_zero_iff (algebraMap k L).injective).mp h2
  have w382668 : (G.map w298886).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj _
  have w307765 : G.map w298886 ≠ 0 := fun h0 => by
    have := h.natDegree_pos
    rw [← w382668, h0, natDegree_zero] at this
    exact lt_irrefl _ this
  have w513898 : aeval U (G.map w298886) = 0 := by
    rw [aeval_def, eval₂_map, w860469]
    exact w432456
  have hint : IsIntegral L⟮T⟯ U := IsAlgebraic.isIntegral ⟨_, w307765, w513898⟩
  have htop : L⟮T⟯⟮U⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hadj
  have hrank : finrank L⟮T⟯ E = (minpoly L⟮T⟯ U).natDegree := by
    rw [← adjoin.finrank hint]
    exact ((congrArg (fun S : IntermediateField L⟮T⟯ E => finrank L⟮T⟯ S) htop).trans finrank_top').symm
  have hfd : FiniteDimensional L⟮T⟯ E :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact minpoly.natDegree_pos hint)
  refine le_antisymm ?_ ?_
  · rw [hrank, ← w382668]
    exact natDegree_le_of_dvd (minpoly.dvd _ U w513898) w307765
  have hli : LinearIndependent L⟮T⟯ fun b : Fin G.natDegree => U ^ (b : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b₀
    have hmem : ∀ b, ∃ r s : L[X], aeval T s ≠ 0 ∧ (g b : E) * aeval T s = aeval T r := fun b => by
      obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff L (g b : E)).mp (g b).2
      by_cases hs : aeval T s = 0
      · refine ⟨0, 1, by simp, ?_⟩
        rw [hrs, hs, div_zero]
        simp
      · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
    choose r s hs hrs using hmem
    let P : Fin G.natDegree → L[X] := fun b => r b * ∏ b' ∈ univ.erase b, s b'
    have hP : ∀ b, aeval T (P b) = (g b : E) * ∏ b', aeval T (s b') := fun b => by
      simp only [P, map_mul, map_prod]
      rw [← hrs b, ← mul_prod_erase univ (fun b' => aeval T (s b')) (mem_univ b)]
      ring
    have hg' : ∑ b, (g b : E) * U ^ (b : ℕ) = 0 := by simpa [Algebra.smul_def] using hg
    have hsum : ∑ b, aeval T (P b) * U ^ (b : ℕ) = 0 := by
      simp_rw [hP]
      calc ∑ b, (g b : E) * (∏ b', aeval T (s b')) * U ^ (b : ℕ)
          = (∏ b', aeval T (s b')) * ∑ b, (g b : E) * U ^ (b : ℕ) := by
            rw [mul_sum]
            exact sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hg', mul_zero]
    let A := ∑ b, (P b).natDegree + 1
    have hA : ∀ b, (P b).natDegree < A := fun b =>
      Nat.lt_succ_of_le (single_le_sum (f := fun b => (P b).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ b))
    have w745081 := w429599 y hy (w546874 h A)
    rw [Fintype.linearIndependent_iff] at w745081
    have key : ∀ b : Fin G.natDegree, ∑ a : Fin A, (P b).coeff a • y (t ^ (a : ℕ) * u ^ (b : ℕ)) =
        aeval T (P b) * U ^ (b : ℕ) := fun b => by
      rw [aeval_eq_sum_range' (hA b), sum_mul,
        ← Fin.sum_univ_eq_sum_range (fun i => (P b).coeff i • T ^ i * U ^ (b : ℕ))]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul, map_pow, map_pow, smul_mul_assoc]
    have w579418 := w745081 (fun p => (P p.2).coeff p.1) (by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [Function.comp_apply]
      rw [← hsum]
      exact sum_congr rfl fun b _ => key b)
    have hPb : P b₀ = 0 := by
      ext a
      rw [coeff_zero]
      by_cases ha : a < A
      · exact w579418 (⟨a, ha⟩, b₀)
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hA b₀) (not_lt.mp ha))
    have w728137 : ∏ b', aeval T (s b') ≠ 0 := prod_ne_zero_iff.mpr fun b' _ => hs b'
    have := hP b₀
    rw [hPb, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right w728137)
  simpa using hli.fintype_card_le_finrank

theorem w717149 (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (w941219 : w030724 L E) (hE : adjoin L (Set.range y) = ⊤) (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = 0) (d : Derivation k K K) (w215061 : ∀ f, D (y f) = y (d f)) {G : k[X][X]}
    {t u : K} (hdt : d t = 1) (h : w887255 G t u) : w887255 (G.map (mapRingHom (algebraMap k L))) (y t) (y u) := by
  have w592256 : Transcendental L (y t) := fun halg => by
    obtain ⟨c, hc⟩ := w941219.2 _ halg
    have := congrArg D hc
    rw [hD, w215061, hdt, map_one] at this
    exact zero_ne_one this
  let f : k[X] →+* E := (aeval (y t) : L[X] →ₐ[L] E).toRingHom.comp (mapRingHom (algebraMap k L))
  have hf : f = (y : K →+* E).comp (aeval t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f, IsScalarTower.algebraMap_apply k L E]
    · simp [f]
  have w432456 : G.eval₂ f (y u) = 0 := by
    have := congrArg (y : K →+* E) h.root
    rw [hom_eval₂, map_zero] at this
    rw [hf]
    exact this
  have hinj : Function.Injective (mapRingHom (algebraMap k L)) := map_injective _ (algebraMap k L).injective
  have w795580 : (G.map (mapRingHom (algebraMap k L))).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj _
  have hadj : L⟮y t, y u⟯ = ⊤ := by
    rw [eq_top_iff, ← hE, adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ k⟮t, u⟯ := h.adjoin_eq ▸ mem_top
    have w428092 : (k⟮t, u⟯).map y ≤ (L⟮y t, y u⟯).restrictScalars k := by
      rw [adjoin_map, adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl
      · exact subset_adjoin L _ (by simp)
      · exact subset_adjoin L _ (by simp)
    exact w428092 ⟨g, hg, rfl⟩
  refine ⟨w592256, hadj, by rw [eval₂_map]; exact w432456, w795580 ▸ h.natDegree_pos, ?_⟩
  rw [w795580]
  exact (v596929 y hy h w592256 hadj w432456).symm
end Model


section Misc
variable {k F : Type} [Field k] [Field F]

theorem w698637 [Algebra k F] (z : v294081 k F) (hz : ∀ c, z.val c = algebraMap k F c) (G : k[X][X]) :
    spec z G = G.map (mapRingHom (algebraMap k F)) := by
  have h1 : ∀ B : k[X], w972464 z B = B.map (algebraMap k F) := fun B => by
    ext n
    rw [w972464, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, map_zero]

theorem w997115 {K : Type} [Field K] [Algebra F K] {G : F[X][X]} {t y : K} (h : w887255 G t y) {c : F}
    (hc : c ≠ 0) : w887255 (C (C c) * G) t y := by
  have w795580 : (C (C c) * G).natDegree = G.natDegree := natDegree_C_mul (C_ne_zero.mpr hc)
  refine ⟨h.transcendental, h.adjoin_eq, ?_, w795580 ▸ h.natDegree_pos, w795580 ▸ h.natDegree_eq⟩
  rw [eval₂_mul, h.root, mul_zero]

theorem w077585 {G : F[X][X]} {n : ℕ} (h : w027929 G n) (c : F) : w027929 (C (C c) * G) n :=
  ⟨(natDegree_C_mul_le _ _).trans h.1, fun i => by
    rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans (h.2 i)⟩
end Misc

end w772305
end w387988.w897473
