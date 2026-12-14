module
public import P.M69096
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Module IsLocalRing w439130.V.w052580 w667230

namespace w380311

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

private theorem w752483 {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (w761390 δ' L h) = w761390 δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [w761390, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem w040661 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (v511422 δ' u) = v511422 δ fun i => ρ (u i) := by
  unfold v511422
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem w289440 {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem v621831 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem w752168 {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : w204718 h) : w204718 (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, w387345, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, w387345, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end w380311

open w380311

theorem w748312 : w380311 := by
  unfold w380311 w921072
  intro w422377 w471497 w109318 w889232 w990074 w158503 k _ _ V U s t w227138 D ω κ h O hU ht w821226 hκ hD hh hO
  have w257862 : ∀ c : k, algebraMap k V.K c ∈ O := v621831 O hO.1
  have w683070 : ∀ f, (∀ x ∈ U.1, w078076 x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact w257862 r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, w551736, O', w658611, hdom⟩ := w471497 k V U O hU w683070
  obtain ⟨I, hli, w721131⟩ := w109318 k V U s t x ht hxU
  obtain ⟨p, w786047, w440239⟩ := w889232 k V x w551736
  obtain ⟨hx0, w966496, w947686⟩ := hD x w551736
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with w782590
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (w990074 k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (w990074 k V)
  have w477261 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli w477261.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := w721131 (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => w233353 ρ hρ (d l) (hreg l)
  have w525770 : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => w525770 (I i)
  have w590547 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (v511422 d' p) := by
    choose e he hed using fun i => w440239 (t (I i)) (w525770 (I i))
    choose e' w681963 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have w908846 : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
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
    have h1 := hρ (w802460.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨w713276, ⟨e, he⟩, ⟨e', w681963⟩⟩ := hh x hxU
  obtain ⟨w613789, w156215⟩ := div_ne_zero_iff.1 w713276
  have w415525 : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, w681963, mul_inv_cancel₀ w713276, map_one]
  have w178376 : ρ (e * hx0) = h := by
    rw [map_mul, he, w966496, div_mul_cancel₀ _ w156215]
  obtain ⟨u, hu, w083319, w107972⟩ := w422377 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom w590547 w786047 hunit (by rw [w178376]; exact w613789) (w752168 w415525 w947686)
  have w780625 : ρ (v511422 d' u) = v511422 d fun i => ρ (u i) := w040661 ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, w561509⟩ := hκ x hxU
    have w365541 : w303648 x (κ⁻¹ • ω) :=
      (w821226.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact w561509)
    obtain ⟨T, c, z, hc, hz, w748487⟩ := w365541
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := w721131 (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := w158503 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, w658611 (hdom.1 s0), ?_⟩
    rw [← w782590] at hs0
    simp only [hy] at hs0
    rw [w748487]
    have w492527 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', w492527, v633096, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, w752483 ρ d' d hd', w178376]⟩
  · apply w289440 w658611
    rw [w780625] at w083319 w107972
    rw [w178376] at w107972
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply w083319
      unfold v511422
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end w439130.v875870
