module
public import P.M30898
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open AlgebraicGeometry Module IsLocalRing w439130.V.w052580 w667230

namespace w440298

private theorem w459919 {k : Type} [Field k] {V : w667230 k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem w233353 {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem w040661 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (v511422 δ' u) = v511422 δ fun i => ρ (u i) := by
  unfold v511422
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem w835024 {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem w950479 {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem w721980 {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : w685947 O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW w570906
  by_contra hxW
  obtain ⟨f, w784762, w390425⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', w570906⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (w784762 h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at w390425
  obtain ⟨e, he⟩ := w390425
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have w573381 := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at w573381
  exact not_le.2 hlt w573381

private theorem w174445 {k : Type} [Field k] {V : w667230 k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ w943580 Y x') :
    f ∈ w943580 Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem w326537 {k : Type} [Field k] {V : w667230 k}
    (w990074 : Module.rank V.K Ω[V.K⁄k] = V.dim) (w158503 : w486553) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (w721131 : ∀ f, w078076 x f → ∃ c : Fin V.dim → V.K, (∀ l, w078076 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, w078076 x f → w078076 x (d l f)) ∧ ∀ w, v633096 w = v511422 d w • v633096 v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq w990074
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat w990074
  have w477261 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli w477261.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := w721131 f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := w158503 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have w573381 : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [w573381, b.det_self, smul_eq_mul, mul_one] at hL
    have w083319 : v511422 d w = s := by
      rw [← hL, b.det_apply, v511422, ← Matrix.det_transpose]
      congr 1
    rw [w083319]
    exact hs

private theorem w911203 {k : Type} [Field k] [NumberField k] {V : w667230 k}
    (w109318 : w914881) (w889232 : w851153) (w874694 : w562526)
    (w990074 : w893318) (w158503 : w486553) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : w462873 U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (w141687 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : w685947 O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, w078076 x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : w303648 x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : w184522 z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • v633096 u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with w782590
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have w494166 : ∀ f, w078076 x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have w525770 : ∀ y ∈ U.1, ∀ j, w078076 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, w721131⟩ := w109318 k V U s t x ht hxU
  obtain ⟨w287158, -, -, w523778, w788691⟩ := w326537 (w990074 k V) w158503 hli w721131
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have w507174 : ∑ a, c a • v633096 (w a) = (∑ a, c a * v511422 w287158 (w a)) • v633096 (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w788691 (w a), smul_smul]
  have w981019 : ∑ a, c a * v511422 w287158 (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (w835024 O.toSubring _ fun i j => hreg _ (w523778 _ _ (hw a i)))
  obtain ⟨I', w382661, w846698⟩ := w109318 k V U s t x' ht hx'U
  obtain ⟨d, hdt, w745081, w005546, w959680⟩ := w326537 (w990074 k V) w158503 w382661 w846698
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : v511422 d (fun l => t (I l)) ∈ O :=
    w835024 O.toSubring _ fun i j => w494166 _ (w005546 _ _ (w525770 x' hx'U _))
  choose d' hd' using fun l => w233353 ρ hρ (d l) fun a => w005546 l _ ⟨a, rfl⟩
  choose y hy using fun i => w525770 x' hx'U (I' i)
  have w590547 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, w786047, w440239⟩ := w889232 k V x' w141687
  have hunit : IsUnit (v511422 d' p) := by
    choose e he hed using fun i => w440239 (t (I' i)) (w525770 x' hx'U (I' i))
    choose e' w681963 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have w908846 : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (w745081 (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have w802460 : ρ ((Matrix.of e').det * v511422 d' p) = 1 := by
      unfold v511422
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← w681963] at w908846
      exact w908846 i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (w802460.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := w874694 (V.X.presheaf.stalk x') V.dim m d' p z w786047 hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have w994895 : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have w783783 : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have w083319 : v511422 d' u' = v511422 (d' ∘ l) z := by
    unfold v511422
    rw [w950479 l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, w994895]
    · intro a ha b
      simp only [Matrix.of_apply, w783783 a ha, w590547]
  have w454381 : IsUnit (v511422 d' u') := by
    rw [w083319]
    exact hl
  obtain ⟨J, w513829⟩ := w454381
  have hJK : v511422 d (fun a => ρ (u' a)) = ρ J := by rw [w513829, w040661 ρ d' d hd' u']
  have w632629 : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have w481282 : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * v511422 w287158 (w a)) * v511422 d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem w981019 hJx) w481282, fun a => hle (hdom.1 _), fun a h0 => w632629 ?_, ?_,
    fun i => congrArg ρ (w994895 i)⟩
  · rw [← hJK]
    unfold v511422
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [w507174, w959680 (fun l => t (I l)), w959680 (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ w632629]

end w440298

open w440298 in
theorem w844616 : w440298 := by
  unfold w440298 w212865 w950519 w959603
  intro w471497 w889232 w505907 w109318 w158503 w874694 w990074 _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, w310719⟩ := w459919 x₀
    obtain ⟨x, -, w551736, -⟩ := w471497 k V U ⊤ ⟨x₀, w310719⟩ fun _ _ => trivial
    obtain ⟨z, hz, w153730⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) w551736
    have w333658 : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', w181987, a, ha, w741467⟩ := w153730 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply w860346 x
      rw [← w741467]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [w333658]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := w459919 x
    obtain ⟨s, t, ht⟩ := w505907 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, w141687, O', hle, hdom⟩ :=
      w471497 k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have w217862 : x ⤳ x' := w721980 U hxU hx'U hle hmax hdom
    have w759742 : j ∈ O := by
      obtain ⟨U', w181987, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases w364623 : x ∈ Y.support
    · obtain ⟨z, hz, w153730⟩ := hY x' (w217862.mem_closed Y.support.isClosed w364623) w141687
      obtain ⟨u, σ, l, hσ, w204069, hu0, w052094, hul⟩ :=
        w911203 w109318 w889232 w874694 w990074 w158503 ht hxU hx'U w141687 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have w767044 : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, w174445 w217862 (w153730 i₀), w767044, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact w052094
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem w759742 (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w767044)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (w204069 a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at w364623
      push Not at w364623
      obtain ⟨a, ha, hxa⟩ := w364623
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have w382363 : w784698 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        w151150.2 hxa
      obtain ⟨u, σ, -, hσ, w204069, hu0, w052094, -⟩ :=
        w911203 w109318 w889232 w874694 w990074 w158503 ht hxU hx'U w141687 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, w382363.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact w052094
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem w759742 (mul_mem hσ (prod_mem fun a _ => w204069 a)))
          (pow_mem (hreg _ w382363.2.2) _)

end w439130.v875870.w604267
