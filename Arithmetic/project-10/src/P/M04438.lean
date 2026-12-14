module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840.v661921
open w850248 Matrix Filter

theorem w144858 {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing R] (X : Matrix n m R) (C : Matrix m n R) :
    (X * C).det = ∑ B : n → m, (∏ a, X a (B a)) * (C.submatrix B id).det := by
  simp only [det_apply', mul_apply, submatrix_apply, id, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl m)) _ _ fun p => ?_
  have h := (Equiv.prod_comp σ (fun a => X a (p (σ.symm a)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

theorem w838423 {K : Type} [Field K] (σ : w267866 K) {f g : K} (hf : f ∈ σ.z.A) (hg : g ∈ σ.z.A) :
    σ.size (f * g) = σ.size f * σ.size g := by
  simp only [w267866.size, v294081.val, dif_pos hf, dif_pos hg, dif_pos (σ.z.A.mul_mem hf hg)]
  rw [← map_mul σ.w, ← map_mul σ.z.φ]
  rfl

theorem w065116 {K : Type} [Field K] (σ : w267866 K) (g : K) : 0 ≤ σ.size g :=
  σ.w.nonneg _

theorem w714121 {K : Type} [Field K] (σ : w267866 K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) : σ.size g * σ.size g⁻¹ = 1 := by
  rw [← w838423 σ hg hg', mul_inv_cancel₀ h0]
  simp only [w267866.size, v294081.val, dif_pos σ.z.A.one_mem]
  rw [show (⟨1, σ.z.A.one_mem⟩ : σ.z.A) = 1 from rfl, map_one, map_one]

theorem w380497 {K : Type} [Field K] (σ : w267866 K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) {n₀ n : ℕ} (hle : σ.size g⁻¹ ≤ σ.μ ^ n₀) (hn : n₀ ≤ n) : 1 ≤ σ.μ ^ n * σ.size g := by
  have hs := w065116 σ g
  calc (1 : ℝ) = σ.size g * σ.size g⁻¹ := (w714121 σ hg hg' h0).symm
    _ ≤ σ.size g * σ.μ ^ n₀ := mul_le_mul_of_nonneg_left hle hs
    _ ≤ σ.size g * σ.μ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ σ.one_le hn) hs
    _ = σ.μ ^ n * σ.size g := mul_comm _ _

section Valuation
variable {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ]

theorem w562339 (v : Valuation M Γ) {x : M} (h : 1 ≤ v x) : v x⁻¹ ≤ 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_le.2 zero_lt_one h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x⁻¹ := not_le.1 hc
      _ = 1 * v x⁻¹ := (one_mul _).symm
      _ ≤ v x * v x⁻¹ := by gcongr
  exact this.ne' hm

theorem w870455 (v : Valuation M Γ) {x : M} (h : 1 < v x) : v x⁻¹ < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt.2 zero_le' h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x := h
      _ = v x * 1 := (mul_one _).symm
      _ ≤ v x * v x⁻¹ := by gcongr; exact not_lt.1 hc
  exact this.ne' hm

theorem w770301 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) ≤ 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 ≤ v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hp i)).trans_lt (not_le.1 fun h' => hc ⟨i, h'⟩)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w486108 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) < 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 < v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (not_lt.1 fun h' => hc ⟨i, h'⟩)).trans_lt (hp i)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

end Valuation

end w439130.V.v651840.v661921

namespace w439130.V.v651840
open w850248 Matrix Filter w439130.V.v651840.v661921

theorem w928118 : w457943 := by
  intro dual ext lift limit w814347 top K _ _ κ s t ξ E T hξ hE hT
  classical
  by_contra w713276
  have hce : ∀ q : Finset (Fin t → K) × Finset K × Finset K × ℕ, ∃ σ : w267866 K,
      σ.w077896 q.2.2.1 (q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K))) ∧ ∀ τ ∈ q.1,
      (∀ a, τ a ∈ w603589 κ T) → ∀ B : Fin t → Fin s,
      ¬ (1 ≤ σ.μ ^ q.2.2.2 * σ.size (w693344 (E ∘ B) τ) ∧ (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) →
        1 < σ.size (w693344 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro q
    by_contra h
    refine w713276 ⟨q.1.filter (fun τ => ∀ a, τ a ∈ w603589 κ T), q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K)),
      q.2.2.1, q.2.2.2, fun τ hτ => (Finset.mem_filter.1 hτ).2, fun c hc => (Finset.mem_filter.1 hc).2,
      fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ w951511 B hB => h' ⟨τ, Finset.mem_filter.2 ⟨hτ, w951511⟩, B, hB⟩⟩
  choose σ w604799 w373821 using hce
  let U : Ultrafilter (Finset (Fin t → K) × Finset K × Finset K × ℕ) := Ultrafilter.of atTop
  have w000881 : ∀ (w763775 : Finset (Fin t → K)) (S₀ G₀ : Finset K) (n₀ : ℕ),
      ∀ᶠ q in U.toFilter, w763775 ⊆ q.1 ∧ S₀ ⊆ q.2.1 ∧ G₀ ⊆ q.2.2.1 ∧ n₀ ≤ q.2.2.2 := by
    intro w763775 S₀ G₀ n₀
    refine (show ∀ᶠ q in U.toFilter, (w763775, S₀, G₀, n₀) ≤ q from
      Ultrafilter.of_le atTop (eventually_ge_atTop (w763775, S₀, G₀, n₀))).mono fun q hq => ?_
    rw [Prod.le_def, Prod.le_def, Prod.le_def] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hA : ∀ g : K, ∀ᶠ q in U.toFilter, g ∈ (σ q).z.A := fun g =>
    (w000881 ∅ ∅ {g} 0).mono fun q hq => (w604799 q).1 g (hq.2.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ U σ hA
  let M := AlgebraicClosure K
  have hQ : ∀ r : ℚ, (r : M) ∈ O := by
    intro r
    rw [← map_ratCast (algebraMap K M) r, (hO (r : K)).1]
    refine ⟨1, (w000881 ∅ {(r : K)} ∅ 0).mono fun q hq => ?_⟩
    rw [pow_one]
    exact (w604799 q).2 _ (Finset.mem_filter.2 ⟨hq.2.1 (Finset.mem_singleton_self _),
      IntermediateField.mem_bot.2 ⟨r, eq_ratCast _ r⟩⟩)
  obtain ⟨bs, hsub, hbs⟩ := exists_isTranscendenceBasis_superset (hT.to_subtype_range)
  obtain ⟨D₀, w341762⟩ := dual K κ bs ((↑) : bs → K) hbs
  let w516666 : Fin t → Derivation ℚ K K := fun a => D₀ ⟨T a, hsub ⟨a, rfl⟩⟩
  have w034317 : ∀ a, ∀ y ∈ κ, w516666 a y = 0 := fun a => w341762.1 _
  have w105667 : ∀ a b, w516666 a (T b) = if a = b then 1 else 0 := by
    intro a b
    refine (w341762.2 ⟨T a, hsub ⟨a, rfl⟩⟩ ⟨T b, hsub ⟨b, rfl⟩⟩).trans ?_
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (hT.injective (congrArg Subtype.val h'))
  choose w806956 w074131 using fun a => lift K (w516666 a)
  have w866059 : ∀ a (g : K), w806956 a (algebraMap K M g) = algebraMap K M (w516666 a g) := w074131
  have w404670 : ∀ b, T b ≠ 0 := hT.ne_zero
  let K₀ : IntermediateField ℚ M := (w603589 κ T).map (IsScalarTower.toAlgHom ℚ K M)
  have hK₀ : ∀ y ∈ w603589 κ T, algebraMap K M y ∈ K₀ := fun y hy => (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have w560628 : ∀ b, T b ∈ w603589 κ T := fun b =>
    (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ w603589 κ T)
      (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩)
  have w261754 : ∀ y ∈ κ, y ∈ w603589 κ T := fun y hy => (le_sup_left : κ ≤ w603589 κ T) hy
  obtain ⟨w457383, w929725, w891201⟩ := top M O hQ K₀ (Finset.univ.image fun j => algebraMap K M (ξ j))
    fun g _ => IntermediateField.mem_top
  have hJ₀ : w693344 w806956 (fun a => algebraMap K M (T a)) ≠ 0 := by
    have w841431 : w693344 w806956 (fun a => algebraMap K M (T a)) = ∏ i, (algebraMap K M (T i))⁻¹ := by
      rw [← Matrix.det_diagonal]
      simp only [w693344]
      congr 1
      ext a i
      simp only [Matrix.of_apply, w866059, w105667, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [w841431]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((map_ne_zero _).2 (w404670 i))
  obtain ⟨τ, D', w798861, w735763, hD', w493937⟩ := w814347 M O t w806956 (w457383 ∪ Finset.univ.image fun a => algebraMap K M (T a)) _
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hJ₀
  have w691730 : ∀ a, τ a ∈ K₀ := by
    intro a
    rcases Finset.mem_union.1 (w798861 a) with h | h
    · exact w929725 _ h
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rw [← hb]
      exact hK₀ _ (w560628 b)
  have hpre : ∀ a, ∃ y ∈ w603589 κ T, algebraMap K M y = τ a := fun a => by
    obtain ⟨y, hy, h⟩ := (IntermediateField.mem_map _).1 (w691730 a)
    exact ⟨y, hy, h⟩
  choose w786875 w200289 w855932 using hpre
  have w551961 : ∀ i, τ i ≠ 0 := by
    intro i h
    apply w735763
    simp only [w693344]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h]
  have w956287 : ∀ a, w786875 a ≠ 0 := fun a h => w551961 a (by rw [← w855932, h, map_zero])
  have w393101 : ∀ a i, D' a (τ i) = if a = i then τ i else 0 := by
    intro a i
    have h := hD' a (τ i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self w735763] at h
      rw [if_pos rfl]
      exact (div_eq_one_iff_eq (w551961 a)).1 h
    · have hz : w693344 w806956 (Function.update τ a (τ i)) = 0 := by
        simp only [w693344]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [if_neg hai]
      exact h.resolve_right (w551961 i)
  have w963106 : ∀ a, ∀ y ∈ κ, D' a (algebraMap K M y) = 0 := by
    intro a y hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, map_zero]
    have h := hD' a (algebraMap K M y)
    have hz : w693344 w806956 (Function.update τ a (algebraMap K M y)) = 0 := by
      simp only [w693344]
      exact Matrix.det_eq_zero_of_column_eq_zero a fun k => by simp [w866059, w034317 k y hy]
    rw [hz, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right ((map_ne_zero _).2 hy0)
  choose D'' w506732 w159263 using fun a =>
    w891201 (O.valuation (τ a) ≠ 1) (D' a) fun g hg => w493937 a g (Finset.mem_union_left _ hg)
  let x : Fin t → Fin s → M := fun a j => D'' a (algebraMap K M (ξ j)) / algebraMap K M (ξ j)
  have hxB : ∀ a j, w352120 O (O.valuation (τ a) ≠ 1) (D'' a) (algebraMap K M (ξ j)) :=
    fun a j => w159263 a _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have w218222 : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have w241063 : ∀ j k, E j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hE.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (w218222 k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (w218222 k)
  have w005190 : ∀ (f : Fin s → Derivation ℚ K M) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have w354342 : ∀ a (y : K), D'' a (algebraMap K M y) = ∑ j, x a j * algebraMap K M (E j y) := by
    intro a
    have happ : ∀ y, (Derivation.compAlgebraMap K (D'' a) -
        ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) y =
        D'' a (algebraMap K M y) - ∑ j, x a j * algebraMap K M (E j y) := fun y => by
      rw [Derivation.sub_apply, w005190]
      rfl
    have h0 := ext K κ M (Fin s) ξ hξ
      (Derivation.compAlgebraMap K (D'' a) - ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) ?_ ?_
    · intro y
      have := happ y
      rw [h0, Derivation.zero_apply] at this
      exact (sub_eq_zero.1 this.symm)
    · intro y hy
      rw [happ, w506732 a _ (hK₀ _ (w261754 y hy)), w963106 a y hy]
      simp [hE.1 _ y hy]
    · intro k
      rw [happ]
      simp only [w241063, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, x]
      rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (w218222 k)), sub_self]
  let C : Matrix (Fin s) (Fin t) M := Matrix.of fun j i => algebraMap K M (E j (w786875 i) / w786875 i)
  have hXC : Matrix.of x * C = 1 := by
    ext a i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := w354342 a (w786875 i)
    rw [w855932, w506732 a _ (w691730 i), w393101] at h1
    simp only [Matrix.of_apply, C, map_div₀, w855932]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h1]
    split_ifs with h
    · subst h; exact div_self (w551961 _)
    · exact zero_div _
  have w346771 : ∀ B : Fin t → Fin s, (C.submatrix B id).det = algebraMap K M (w693344 (E ∘ B) w786875) := by
    intro B
    simp only [w693344]
    rw [RingHom.map_det]
    congr 1
  have hsum : ∑ B : Fin t → Fin s, (∏ a, x a (B a)) * algebraMap K M (w693344 (E ∘ B) w786875) = 1 := by
    calc _ = ∑ B : Fin t → Fin s, (∏ a, Matrix.of x a (B a)) * (C.submatrix B id).det := by
          simp only [w346771, Matrix.of_apply]
      _ = 1 := by rw [← w144858, hXC, Matrix.det_one]
  have hx1 : ∀ a j, O.valuation (x a j) ≤ 1 := fun a j => (hxB a j).1
  obtain ⟨B₁, hB₁⟩ := w770301 O.valuation Finset.univ _ _
    (fun B => by rw [map_prod]; exact Finset.prod_le_one' fun a _ => hx1 a (B a)) hsum
  have hc₁ : w693344 (E ∘ B₁) w786875 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₁
    exact not_le.2 zero_lt_one hB₁
  have w850091 : algebraMap K M (w693344 (E ∘ B₁) w786875)⁻¹ ∈ O := by
    rw [map_inv₀]
    exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact w562339 _ hB₁)
  obtain ⟨n₀, hn₀⟩ := ((hO _).1).1 w850091
  have w619423 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 ∧ (∀ j, (σ q).size (ξ j) = 1) ∧
      ∃ a, (σ q).size (w786875 a) ≠ 1 := by
    filter_upwards [w000881 {w786875} ∅ ∅ n₀, hA (w693344 (E ∘ B₁) w786875), hA (w693344 (E ∘ B₁) w786875)⁻¹, hn₀]
      with q hq h1 h2 h3
    have h := w373821 q w786875 (hq.1 (Finset.mem_singleton_self _)) w200289 B₁
    have hle := w380497 (σ q) h1 h2 hc₁ h3 hq.2.2.2
    by_contra hn
    exact h ⟨hle, fun hμ w512697 => Or.inr fun a => by
      by_contra ha
      exact hn ⟨hμ, w512697, a, ha⟩⟩
  have hμ1 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 := w619423.mono fun q h => h.1
  have w056956 : ∀ j, O.valuation (algebraMap K M (ξ j)) = 1 := by
    intro j
    have hle : O.valuation (algebraMap K M (ξ j)) ≤ 1 := (O.valuation_le_one_iff _).2
      ((hO _).1.2 ⟨0, w619423.mono fun q h => (h.2.1 j).le.trans (pow_zero _).ge⟩)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨q, h1, h2⟩ := (((hO _).2.1 hlt 0).and w619423).exists
    rw [pow_zero, one_mul, h2.2.1 j] at h1
    exact lt_irrefl _ h1
  obtain ⟨a₀, ha₀⟩ : ∃ a, ∀ᶠ q in U.toFilter, (σ q).size (w786875 a) ≠ 1 := by
    by_contra hno
    have w264725 : ∀ᶠ q in U.toFilter, ∀ a, (σ q).size (w786875 a) = 1 := by
      rw [Filter.eventually_all]
      intro a
      exact (Ultrafilter.eventually_not.2 fun h => hno ⟨a, h⟩).mono fun q hq => not_not.1 hq
    obtain ⟨q, h1, h2⟩ := (w619423.and w264725).exists
    obtain ⟨a, ha⟩ := h1.2.2
    exact ha (h2 a)
  have w326702 : O.valuation (τ a₀) ≠ 1 := by
    intro h1
    rw [← w855932] at h1
    have hm : algebraMap K M (w786875 a₀) ∈ O := (O.valuation_le_one_iff _).1 h1.le
    have hm' : algebraMap K M (w786875 a₀)⁻¹ ∈ O := by
      rw [map_inv₀]
      exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    obtain ⟨n₁, hn₁⟩ := (hO _).1.1 hm
    obtain ⟨n₂, hn₂⟩ := (hO _).1.1 hm'
    obtain ⟨q, hμ, h2, h3, h4, h5, w911673⟩ :=
      (hμ1.and (hn₁.and (hn₂.and ((hA (w786875 a₀)).and ((hA (w786875 a₀)⁻¹).and ha₀))))).exists
    rw [hμ, one_pow] at h2 h3
    have hp := w714121 (σ q) h4 h5 (w956287 a₀)
    have hs := w065116 (σ q) (w786875 a₀)
    have hs' := w065116 (σ q) (w786875 a₀)⁻¹
    exact w911673 (le_antisymm h2 (by nlinarith))
  have w908846 : ∀ j, O.valuation (x a₀ j) < 1 := fun j => (hxB a₀ j).2 w326702 (w056956 j)
  obtain ⟨B₂, hB₂⟩ := w486108 O.valuation Finset.univ _ _
    (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun a _ => hx1 a (B a))).trans_lt (w908846 _)) hsum
  have hc₂ : w693344 (E ∘ B₂) w786875 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₂
    exact not_lt.2 zero_le' hB₂
  have w114177 : O.valuation (algebraMap K M (w693344 (E ∘ B₂) w786875)⁻¹) < 1 := by
    rw [map_inv₀]
    exact w870455 _ hB₂
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := (((hO _).2.1 w114177 0).and (hμ1.and ((hA (w693344 (E ∘ B₂) w786875)).and
    ((hA (w693344 (E ∘ B₂) w786875)⁻¹).and (w000881 {w786875} ∅ ∅ 0))))).exists
  rw [pow_zero, one_mul] at h1
  have hp := w714121 (σ q) h3 h4 hc₂
  have hs := w065116 (σ q) (w693344 (E ∘ B₂) w786875)
  have hs' := w065116 (σ q) (w693344 (E ∘ B₂) w786875)⁻¹
  have hgt : 1 < (σ q).size (w693344 (E ∘ B₂) w786875) := by nlinarith
  exact w373821 q w786875 (h5.1 (Finset.mem_singleton_self _)) w200289 B₂
    ⟨by rw [h2, one_pow, one_mul]; exact hgt.le, fun _ _ => Or.inl hgt⟩

end w439130.V.v651840
