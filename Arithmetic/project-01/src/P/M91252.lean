import P.M54935
import P.M97488
import P.M34868
import P.M73787
import P.M85736
import P.M01610

namespace w439130.w733592.w259096

open Matrix

noncomputable def v478784 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem w104820 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    v478784 φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem w135169 {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (w341762 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, w341762, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem w768429 {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem w009897 (hR : w111525) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ v882934 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (v882934 D z) ≤ O.valuation (v882934 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (v882934 D z) < O.valuation (v882934 D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨w720879, w764786⟩ := v883496 (L := L) O
  have w394241 : ∀ a : k, algebraMap k L a ∈ w720879 := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (w764786 _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ w720879 := fun q => by simpa using w394241 (q : k)
  have w375737 : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have w045815 : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have w922674 : ∀ x : K, w720879.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key w720879 _ (w045815 x hx), key O _ hx, ← map_inv₀, w764786]
  have hv1 : ∀ x : K, w720879.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, w720879.valuation_le_one_iff, O.valuation_le_one_iff, w764786, w922674]
  have w775088 : ∀ q : ℚ, q ≠ 0 → w720879.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((w720879.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key w720879 _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, w088305, w855723, w308160⟩ : ∃ l : L → ℚ, w030926 w720879 l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, w716559, hy0, hy1⟩ := h
      obtain ⟨l, hl, w331628⟩ := w553231 w720879 (w045815 y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, w716559, hy0, fun _ => w331628⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set w575776 : Fin p → L := fun a => ι (τ a : K) with w781119
  have w320675 : AlgebraicIndependent k w575776 :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨w764856, hDL⟩ := w183720 w575776 w320675
  set w760503 : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with w974015
  have w096913 : ∀ y, y ∈ w760503 ↔ ∃ x ∈ E, ι x = y := fun y => by simp [w974015, hι]
  set g : L → Fin p → L := fun y a => w764856 a y / y with hg
  have w354342 : ∀ y ∈ w760503, w628129 k y = ∑ a, g y a • KaehlerDifferential.D k L (w575776 a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (w096913 y).mp hy
    rw [w628129, w135169 w575776 w764856 hDL (w079379 E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, w367731⟩ := hR k L w720879 l w760503 (T.image ι) w394241 hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 w760503.one_mem c
  set w642718 := T.filter (· ≠ 0) with w270907
  obtain ⟨w279962, w597482, w058999⟩ := w694260 w720879 l w760503
    (w642718.image fun z => r (w628129 k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, w270907, Finset.mem_filter]
      rintro _ ⟨z, ⟨w650175, w333658⟩, rfl⟩
      exact w367731 _ (Finset.mem_image_of_mem _ w650175) (w045815 z w333658))
  set Y : Finset L := w279962 ∪ Finset.univ.image w575776 ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ w760503 ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact w597482 hy
    · exact ⟨(w096913 _).mpr ⟨_, (τ a).2, rfl⟩, w320675.ne_zero a⟩
    · exact ⟨(w096913 _).mpr ⟨_, w088305, rfl⟩, w045815 _ w855723⟩
  have w044691 : (Matrix.of fun a i => g (w575776 i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (w575776 i) a) = Matrix.diagonal fun i => (w575776 i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (w320675.ne_zero i)
  obtain ⟨w977210, w789167, w413371, w652731⟩ := w569689 w720879 Y g
    ⟨w575776, fun i => by simp [hY], w044691⟩
  choose! e he w112245 using w652731
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (w977210 i) a with hG
  have w633919 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr w413371)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (w764856 a).liftKaehlerDifferential with hκ
  have w958848 : ∀ i y, κ i (w628129 k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, w628129, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have w982766 : ∀ i j, κ i (w628129 k (w977210 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [w958848]
    have := congrFun (congrFun w633919 i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have w715798 : ∀ y ∈ Y, ∀ i, κ i (w628129 k y) = e y i := by
    intro y hy i
    rw [w958848, w112245 y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (w977210 j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, w633919, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, w628129 k y = ∑ i, e y i • w628129 k (w977210 i) := by
    intro y hy
    have hu : ∀ i, w628129 k (w977210 i) = ∑ a, g (w977210 i) a • KaehlerDifferential.D k L (w575776 a) :=
      fun i => w354342 _ (hYE _ (w789167 i)).1
    rw [w354342 y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (w112245 y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, w720879.valuation (∑ i, e y i * (l (w977210 i) : L) - l y) < 1 := by
    intro y hy
    have := w070258 hR w720879 l w394241 hl (ι := Option (Fin p)) (fun o => o.elim y w977210)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (w789167 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, w720879.neg_mem _ w720879.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have w044889 : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (w628129 k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have w021025 : ∀ y ∈ w760503, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have w137811 : ∀ i j, ℓ i (KaehlerDifferential.D k L (w977210 j)) = if i = j then w977210 j else 0 := by
    intro i j
    rw [w021025 _ (hYE _ (w789167 j)).1]
    have hD : KaehlerDifferential.D k L (w977210 j) = w977210 j • w628129 k (w977210 j) := by
      rw [w628129, smul_smul, mul_inv_cancel₀ (hYE _ (w789167 j)).2, one_smul]
    rw [hD, map_smul, w982766, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ w756942 k w720879 l (↑w279962 : Set L), (∀ i, κ i w.1 ∈ w720879) ∧ w.2 ∈ w720879 ∧
      w720879.valuation (∑ i, κ i w.1 * (l (w977210 i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨w315501, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have w347165 : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp w315501))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [w715798 y w347165 i]; exact he y w347165 i
        · simp only [w715798 y w347165]; exact hV y w347165
      · refine ⟨fun i => by simp, (w720879.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (w977210 i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (w977210 i) - w₁.2) + (∑ i, κ i w₂.1 * l (w977210 i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (w977210 i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (w977210 i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w720879.valuation_le_one_iff _).mpr a.2)) h.2.2
  have w888880 : ∀ z i, ℓ i (w628129 k (ι z)) = κ i (r (w628129 k (ι z), (l (ι z) : L))).1 -
      s * κ i (w628129 k (ι u0)) * ((r (w628129 k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have w505982 : r (w628129 k (ι z), 0) = r (w628129 k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, w505982]
  have w830813 : ∀ z ∈ w642718, (∀ i, κ i (r (w628129 k (ι z), (l (ι z) : L))).1 ∈ w720879) ∧
      (r (w628129 k (ι z), (l (ι z) : L))).2 ∈ w720879 ∧
      w720879.valuation (∑ i, κ i (r (w628129 k (ι z), (l (ι z) : L))).1 * (l (w977210 i) : L) -
        (r (w628129 k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (w058999 _ (Finset.mem_image_of_mem _ hz))
  have w437887 : ∀ z ∈ w642718, ∀ i, ℓ i (w628129 k (ι z)) ∈ w720879 := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := w830813 z hz
    rw [w888880]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [w715798 _ w044889]; exact he _ w044889 i
  have w003680 : l (ι u0) ≠ 0 → ∀ z ∈ w642718,
      w720879.valuation (∑ i, ℓ i (w628129 k (ι z)) * (l (w977210 i) : L) - l (ι z)) < 1 := by
    intro w911238 z hz
    obtain ⟨h1, h2, h3⟩ := w830813 z hz
    set x := r (w628129 k (ι z), (l (ι z) : L)) with hx
    have w721173 : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast w911238)
    have w759487 : ∑ i, ℓ i (w628129 k (ι z)) * (l (w977210 i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (w977210 i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (w977210 i) - l (ι u0)) := by
      simp only [w888880, w715798 _ w044889, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (w977210 i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (w977210 i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * w721173
    rw [w759487]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ w044889)
    exact (w720879.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := w642718.biUnion fun z => insert (∑ i, ℓ i (w628129 k (ι z)) * (l (w977210 i) : L))
    (Finset.univ.image fun i => ℓ i (w628129 k (ι z))) with hS
  obtain ⟨φ, hφ1, w511682⟩ := w195591 O w720879 w764786 S
  have w028548 : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set w063846 : Fin p → Derivation k K K := fun i => v478784 φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with w378312
  set D₀ : Fin p → Derivation k K K := fun a => v478784 φ (w764856 a) with w341762
  have hu : ∀ j, ∃ x ∈ E, ι x = w977210 j := fun j => (w096913 _).mp (hYE _ (w789167 j)).1
  choose u w281942 w576364 using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (w789167 j)).2 (by rw [← w576364, h, map_zero])
  have w033744 : ∀ i j, w063846 i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [w378312, w104820, w768429, ← hι, w576364, w137811]
    split_ifs
    · rw [← w576364, w028548]
    · simp
  have w384425 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [w341762, w104820, ← hι]
    have := hDL a b
    simp only [w781119] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have w217862 := w079379 (L := K) E τ hτ (w281942 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at w217862
    have h2 := congrArg Δ.liftKaehlerDifferential (w135169 (fun a => (τ a : K)) D₀ w384425 w217862)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, w512329, w575570, hDz⟩ := w043263 (fun a => (τ a : K)) D₀ u hu0 hE w063846 w033744
  have w020864 : ∀ z ∈ w642718, ∀ i, w063846 i z / z = φ (ℓ i (w628129 k (ι z))) := by
    intro z hz i
    have w333658 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [w378312, w104820, w768429, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • w628129 k (ι z) := by
      rw [w628129, smul_smul, mul_inv_cancel₀ (w045815 z w333658), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ w333658]
  refine ⟨u, D, w281942, w512329, w575570, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => w063846 a (z i) / z i with hA
  have w279884 : v882934 w063846 z = A.det := rfl
  have w287946 : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have w650175 : z i ∈ w642718 := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, w020864 _ w650175]
      refine (w511682 _ ?_).1 (w437887 _ w650175 a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, w650175, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (v882934 D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w575570)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (w279884 ▸ w835024 O A w287946)), fun hui hzu => ?_⟩
  obtain ⟨i0, w802658⟩ := hui
  have w911238 : l (ι u0) ≠ 0 := w308160 ⟨u i0, w281942 i0, hu0 i0, w802658⟩
  have hq : (fun i => l (w977210 i)) ≠ 0 := by
    intro h0
    have := hV _ w044889
    simp only [show ∀ i, l (w977210 i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [w775088 _ w911238] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [w279884]
  refine w801215 O w375737 A w287946 (fun i => l (w977210 i)) hq fun j => ?_
  have w333658 : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have w650175 : z j ∈ w642718 := Finset.mem_filter.mpr ⟨hz j, w333658⟩
  have hsum : ∑ i, (l (w977210 i) : K) * A i j = φ (∑ i, ℓ i (w628129 k (ι (z j))) * (l (w977210 i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, w020864 _ w650175]
    rw [mul_comm _ ((l (w977210 i) : ℚ) : L), show ((l (w977210 i) : ℚ) : L) = ι ((l (w977210 i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (w511682 _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, w650175, Or.inl rfl⟩
  · have := w003680 w911238 (z j) w650175
    have w475613 : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [w475613] using this

end w439130.w733592.w259096
