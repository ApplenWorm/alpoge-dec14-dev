module
public import P.M32997
public import P.M35996
public import P.M27932
public import P.M04155
public import P.M85850
public import P.M83234
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065.w194035
open w351061 NumberField MvPolynomial Module w439130.V.w618655
open Fintype (card)

theorem w962402 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem w803655 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : w854558 g y x) : w854558 g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, w962402, he, map_zero]

theorem w101362 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : w854558 g (fun i => f (y i)) (f x)) : w854558 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, w962402] at he
  rw [he, map_zero]

theorem w863339 {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : w854558 g y' x) :
    w854558 g y x := by
  obtain ⟨H, hH, hb, w000881⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact w439130.V.w618655.w798481.w998252.w903527 (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact w000881

theorem w385598 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : w854558 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, w450958.w996726 (w450958.w721313 _)
    (w450958.w480969 (w450958.w721313 _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, w450958.w996726 (w450958.w721313 _)
    (w450958.w191211 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem w110889 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : w693344 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold w693344
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem w762166 {G : ℕ → ℕ} (hG : w767388 G) (w571516 : v074912.w353828 G) (hR : v074912.v801307 G) (E : w198150)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, w854558 g E.y (A m j)) (hb : ∀ m, w854558 g E.y (b m))
    (w050337 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, w854558 (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := w050337
  obtain ⟨r, f, e, w557112, w477261⟩ := v074912.w199437.w486278 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' w058584
    by_contra w713276
    exact w557112 (Matrix.det_zero_of_column_eq w713276 fun i => by simp [M, w058584])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have w908846 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ w557112]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have w795981 : ∀ k₁ k₂, w854558 g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, w854558 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact w795981 k₁ k₂
      have w107972 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [w107972]
      have hd := (hR E g (Fin r)).2 M hcard w795981
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (w571516 E (G g) _ _ hd hd).2.2.2.1
      have hn' := v074912.w199437.w968506 (v074912.w199437.v190449 hG (G g)) hn
      exact (w571516 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact v074912.w199437.w568469 _ (by have := hG.w188650 (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (w477261 m)
    have w745081 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [w745081, ← hc', w745081]
    simp only [w908846, hc']

theorem w255056 {G : ℕ → ℕ} (hG : w767388 G) (hD : v074912.v834387 G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, w854558 g y (y' j)) {f : K} (hf : w854558 (G g) y' f) : w854558 (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have w451066 : ∀ v ∈ t, w854558 g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact v074912.w196431.w968506 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (w385598 y i)
  obtain ⟨u, w905690, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v w573381
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have w627888 : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨w627888, Set.insert_subset w573381 hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := v074912.w196431.w627061 hy hind fun v =>
    v074912.w196431.w592472 hy (w451066 v (hut v.2))
  let w860522 : w198150 := { K := K, τ := τ, y := y, indep := hy }
  let w774165 : w198150 := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have w003997 : ∀ i, w854558 (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD w860522 g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact w451066 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact w451066 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : w854558 (G g) ((↑) : u → K) f :=
    w863339 (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, w905690 ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have w839725 : g ≤ G g := by have := hG.w188650 g; omega
  refine hD w774165 (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact w003997 i
  · have hle := v074912.w196431.w627061 hind hi fun o => by
      cases o with
      | none => exact v074912.w196431.w592472 hind hfu
      | some i => exact v074912.w196431.w592472 hind (w003997 i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end w439130.V.w214750.v879065.w194035

namespace w439130.V.w214750.v879065
open w351061 NumberField Module MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828.v879065 w194035
open w439130.V.w564828.v879065.w446897 (w626183 w488978 v768555 w630642
  w808663 w666204)
open Fintype (card)

theorem w202719 : w446897 := by
  intro dual ext compare G G' hL w947525 hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n w107538 B _ u hX w257393 hgen hcard
    hxs hus hjs
  classical
  obtain ⟨w571516, hR, w531083, -, w362630, -, -, w188932, -, -, -, -⟩ := w947525
  have hG : w767388 G := hL.1
  have w399561 : ∀ b, b ≤ G b := fun b => by have := hG.w188650 b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have w649543 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i w573381 hi => hL.le w573381 hi
  have hXs : v686540 g X.tov386368 X.y X.c X.w := hX
  have w247210 := hXs.card_le
  set w279962 : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with w597482
  have w350127 : AlgebraicIndependent ℚ w279962 :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let w870515 : w198150 := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := w279962, indep := w350127 }
  have hcs : ∀ k, w854558 g w279962 (algebraMap X.K K₁ (X.c k)) := fun k =>
    w803655 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let w234395 : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let w448475 : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have w904438 : IntermediateField.adjoin ℚ (Set.range (Sum.elim w234395 w448475)) = ⊤ := by
    have w428092 : (IntermediateField.adjoin ℚ (Set.range (Sum.elim w234395 w448475))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have w573381 : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim w234395 w448475))).map M.val := by
      rw [w428092]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp w573381
    rwa [show w = v from Subtype.ext hwv] at hw
  let w347427 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range w234395)
  have w498806 : IntermediateField.adjoin w347427 (Set.range w448475) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, w904438]
  have : Algebra.IsAlgebraic (Algebra.adjoin w347427 (Set.range w448475)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, w498806, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨w014643, htS, w418262⟩ := exists_isTranscendenceBasis_subset (R := w347427) (Set.range w448475)
  have : Finite w014643 := ((Set.finite_range w448475).subset htS).to_subtype
  let n' := Nat.card w014643
  let w459056 : Fin n' ≃ w014643 := (Finite.equivFin w014643).symm
  have hpre : ∀ k, ∃ l, w448475 l = (w459056 k : M) := fun k => htS (w459056 k).2
  choose t w256465 using hpre
  let YT : Fin n' → M := fun k => w448475 (t k)
  have w492727 : IsTranscendenceBasis w347427 YT := by
    have h := w418262.comp_equiv w459056
    convert h using 1
    funext k
    exact w256465 k
  have w017279 : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => w492727.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim w234395 w448475))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, w904438, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨w393421, htY, w098717⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim w234395 w448475))
  have w977171 : w393421.Finite := (Set.finite_range _).subset htY
  let _ : Fintype w393421 := w977171.fintype
  have w308968 : card w393421 ≤ card X.γ + card μ := by
    have w686428 : ∀ v : w393421, ∃ q, Sum.elim w234395 w448475 q = v := fun v => htY v.2
    choose σ hσ using w686428
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have w223527 : ∀ v ∈ Set.range (Sum.elim w234395 w448475), w854558 g w279962 (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let w122185 : w393421 → K₁ := fun v => ((v : M) : K₁)
  have w176504 : AlgebraicIndependent ℚ w122185 := w098717.1.map' (f := M.val) Subtype.val_injective
  have hA1 := w399561 g
  have hA2 := w399561 (G g)
  have hB1 := h4 g
  have w347809 := h4 (G g)
  have w724529 : ∀ v : M, w854558 (G g) w279962 (v : K₁) → w854558 (G (G g)) ((↑) : w393421 → M) v := by
    intro v w573381
    refine w101362 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine w531083 w870515 (G g) (Option w393421) (fun o => o.elim (v : K₁) w122185)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact w573381
      · exact v074912.w196431.w968506 hA1 (w223527 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option w393421 => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := w098717.isAlgebraic
      exact (w098717.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨w957154, w482259, w879496⟩ := dual M w347427 n' YT w492727
  let Y : v386368 :=
    { K := M, κ := w347427, w775708 := IntermediateField.fg_adjoin_of_finite (Set.finite_range w234395)
      fg := ⟨Finset.univ.image w448475, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact w498806⟩
      s := n', T := YT, basis := w492727, D := w957154, vertical := w482259, dual := w879496 }
  have w406222 : v686540 (G (G g)) Y ((↑) : w393421 → M) w234395 w448475 :=
    { indep := w098717.1
      base := rfl
      top := w904438
      card_le := by show card w393421 + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => w724529 _ (v074912.w196431.w968506 hA1 (hcs k)),
        fun l => w724529 _ (v074912.w196431.w968506 hA1 (hxs l)),
        fun k => w724529 _ (v074912.w196431.w968506 hA1 (hxs (t k)))⟩ }
  have w976501 : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := v768555 (algebraMap M K₁) ι fun p => ⟨⟨ι p, w976501 p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have w799783 : ∀ a i, w854558 (G (G g)) ((↑) : w393421 → M) (ι' (u a i)) := fun a i =>
    w724529 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                  exact v074912.w196431.w968506 hA1 (hus a i))
  have w655721 : ∀ a, w693344 w107538 (u a) ≠ 0 ∧ w854558 (G (G g)) ((↑) : w393421 → M) (ι' (w693344 w107538 (u a))) := fun a =>
    ⟨(hjs a).1, w724529 _ (by rw [show ((ι' (w693344 w107538 (u a)) : M) : K₁) = ι (w693344 w107538 (u a)) from hι' _]
                              exact v074912.w196431.w968506 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, w146114, w580810, hC⟩ := hcon (G (G g)) Y w393421 X.γ μ ((↑) : w393421 → M) w234395 w448475 w406222 K₀ hfg ι' n w107538
    (x ∘ t) hT B u (by omega) w799783 w655721
  have w427030 := w399561 (G (G g))
  have w848249 := w399561 (G (G (G g)))
  have w133273 := w399561 (G (G (G (G g))))
  have w643740 : ∀ f ∈ 𝒢, w854558 (G (G (G (G g)))) w279962 (f : K₁) := by
    intro f hf
    have h1 : w854558 (G (G (G g))) w122185 (f : K₁) := w803655 (algebraMap M K₁) (h𝒢.2 f hf)
    exact w255056 hG w531083 w350127 w176504 (g := G (G g)) (by omega)
      (fun v => v074912.w196431.w968506 (by omega) (w223527 _ (htY v.2))) h1
  have w560222 : w347427.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [w257393.1, hXs.base]
    simp only [w347427, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have w444956 : ∀ c ∈ w347427, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ w347427.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [w560222] at h
    exact (IntermediateField.mem_map _).mp h
  have w490905 : ∀ a, ∀ c ∈ w347427, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := w444956 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (w957154 l v) :=
    fun a v => w626183 ext (algebraMap M K₁) w347427 YT w492727 w957154 w482259 w879496 (𝒯.D a) (w490905 a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := w630642 (algebraMap M K₁) w347427 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := w444956 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← w560222] at hc
        exact (IntermediateField.mem_map _).mp hc) w492727.1
    have w990265 : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [w990265] at hind
    exact w488978 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // w693344 w957154 (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let w056814 : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (w957154 l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have w557112 : ∀ p : B', (w056814 p).det = algebraMap M K₁ (w693344 w957154 (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [w693344, RingHom.map_det]
    rfl
  have w907896 : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * w056814 p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w056814, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have w215061 : ∀ a, w870515.w889322 (G g) (fun i => 𝒯.D a (w870515.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [w257393.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (w870515.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact v074912.w199437.w568469 _ (by omega)
    · have h1 : 𝒯.D a (w870515.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [w257393.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact v074912.w196431.w968506 (by omega) (w354289 _)
      · exact v074912.w199437.w568469 _ (by omega)
  have hderiv : ∀ a v, w854558 (G g) w279962 v → w854558 (G (G g)) w279962 (𝒯.D a v) := fun a v w573381 =>
    w188932 w870515 (G g) (𝒯.D a) v (w215061 a) w573381
  have w588766 : ∀ (p : B') k l, w854558 (G (G (G (G (G (G g)))))) w279962 (w056814 p l k) := by
    intro p k
    have hu0 : w854558 g w279962 (u'' p k) := hus _ _
    have hb : ∀ a, w854558 (G (G (G g))) w279962 (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (v074912.w196431.w968506 hA1 hu0)
      have h2 := (w571516 w870515 g _ _ hu0 hu0).2.2.2.1
      exact (w571516 w870515 (G (G g)) _ _ h1 (v074912.w196431.w968506 hA2 h2)).2.1
    have hN : ∀ a l, w854558 (G (G (G g))) w279962 (𝒯.D a (ι (x (t l)))) := fun a l =>
      v074912.w196431.w968506 w427030 (hderiv a _ (v074912.w196431.w968506 hA1 (hxs _)))
    obtain ⟨c, w890547, w655626⟩ := w762166 hG w571516 hR w870515 (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => w056814 p l k, fun a => (w907896 p k a).symm⟩
    have heq : ∀ l, w056814 p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => w056814 p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, w056814 p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * w056814 p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (w907896 p k a).symm.trans (w655626 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact w890547 l
  refine ⟨n', B', inferInstance, t, u'', w056814, w017279, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => w907896 p k a⟩⟩, ?_⟩
  · rw [w557112]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (w110889 (hjs p.1.1).1 _)
  · exact v074912.w196431.w968506 (w649543 6 le_rfl (by norm_num)) (w588766 p k l)
  intro F _ _ z hz a b
  have w338755 : ∀ v, w854558 (G' g) w279962 v → v ∈ z.A := fun v w573381 => hz v w573381
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → w854558 k w279962 v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v w961853 w573381 hk
    have hinv := (w571516 w870515 k v v w573381 w573381).2.2.2.1
    have hmem := w338755 v (v074912.w196431.w968506 ((w399561 k).trans hk) w573381)
    exact ⟨hmem, (w798481.w998252.v122144 z hmem (w338755 _ (v074912.w196431.w968506 hk hinv)) w961853).1⟩
  have w799595 : G g ≤ G' g := w649543 1 le_rfl (by norm_num)
  let w966821 := w808663 (algebraMap M K₁) z
  have w150293 : ∀ v, w966821.val v = z.val (algebraMap M K₁ v) := w666204 _ z
  have w051176 : ∀ f ∈ 𝒢, f ∈ w966821.A := fun f hf =>
    w338755 _ (v074912.w196431.w968506 (w649543 4 le_rfl (by norm_num)) (w643740 f hf))
  obtain ⟨hψ, w137697⟩ := hC F w966821 w051176
  have hj : ∀ β, z.val (ι (w693344 w107538 (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 w799595).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (w110889 (hjs β).1 i)) (hus β i) w799595).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (w693344 w107538 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (w056814 β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (w966821.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (w966821.val c) ≤ m := fun c hc => by
        rw [w150293]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, w441559⟩ := w137697 w m hm hS β
      have w713276 : w693344 w957154 (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact w446897.v767216 w966821)
      have w083319 : w966821.val (ι' (w693344 w107538 (u β))) = z.val (ι (w693344 w107538 (u β))) := by rw [w150293, hι']
      have hdet' : w966821.val (w693344 w957154 (ι' ∘ u β ∘ e)) = z.val (w056814 ⟨(β, e), w713276⟩).det := by
        rw [w150293, w557112]
      refine ⟨⟨(β, e), w713276⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [w083319, hdet'] at he1
        exact he1
      · have h2 := w441559 hw
        rw [w083319, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with w890153
  have w863007 : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w395796 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    w338755 _ (v074912.w196431.w968506 (hA1.trans w799595) (hcs k))
  have w774704 : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have w579075 := w643740 c (w580810 hc)
    have w742930 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ w347427.map M.val := (IntermediateField.mem_map _).mpr ⟨c, w146114 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, w190203, hpq⟩ := w362630 w870515 (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => v074912.w196431.w968506 (by omega) (hcs k)⟩ w579075 w742930
    have w783838 : w854558 (G (G (G (G (G (G g)))))) w279962 (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR w870515 (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => v074912.w196431.w968506 (by omega) (hcs k))
        ⟨q, 1, hq, w798481.w998252.w002415 _, by simp, by simp⟩
    obtain ⟨w004919, hqv⟩ := hnz _ _ w190203 w783838 (w649543 7 le_rfl (by norm_num))
    have w970366 : (c : K₁) ∈ z.A := w338755 _ (v074912.w196431.w968506 (w649543 4 le_rfl (by norm_num)) w579075)
    obtain ⟨-, w953574⟩ := w798481.w998252.w921950 z _ w395796 q
    obtain ⟨-, w622698⟩ := w798481.w998252.w921950 z _ w395796 p
    have w585990 : w913216 (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← w953574]; exact hqv, ?_⟩
      rw [← w953574, ← w622698, ← w798481.w998252.v939105 z w004919 w970366, hpq]
    exact hquot _ F X.γ _ _ w585990
  have w560680 : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card w580810).trans h𝒢.1
  have w152520 : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ w774704
  have w083233 : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have w911673 : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.v904578 h3 w911673
    exact w649543 8 (hG.v707039 (hG.up h3 (by norm_num)) hm) (by norm_num)
  have w036682 : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right w560680 w152520))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast w083233) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left w036682 (Nat.cast_nonneg _))

end w439130.V.w214750.v879065
