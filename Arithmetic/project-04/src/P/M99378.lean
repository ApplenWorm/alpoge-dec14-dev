module
public import P.M90978
public import P.M56335
public import P.M68194
public import P.M30291

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open w351061 w439130.V w439130.V.w618655 w439130.V.w214750.v518328 w713173

private theorem w150949 {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem w103703 : w713173 := by
  classical
  intro dual ext pole G G' hL w727006 w810432 alg model g P T s nb e t b hP hT he ht hb w055743 w157548 O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set w586492 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ w586492 := fun i hi => w496146 hG g hi
  have w044020 : G (G w586492) ≤ G' g := (w496146 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
  have hgA : w586492 ≤ G w586492 := (hG.v269580 _).le
  obtain ⟨hn, hM⟩ := v815322 hP
  have hng : g ≤ w586492 := lv 0 (by norm_num)
  set E₀ := w639059 P T hP.2.1
  have w882551 : Fintype.card E₀.τ ≤ G (G w586492) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.v269580 _).le))
  obtain ⟨w704948, -⟩ := w810432 E₀ (G (G w586492)) w882551
  have w721131 : ∀ c, w854558 w586492 (P.x ∘ T) (P.x (T c)) ∧ w854558 w586492 (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨w329409.w461013.w968506 (w059422 w727006 hP c).1 (lv 1 (by norm_num)),
      w329409.w461013.w968506 (w059422 w727006 hP c).2 (lv 2 (by norm_num))⟩
  have w438600 : ∀ c, P.x (T c) ∈ {a : P.K | w854558 (G (G w586492)) (P.x ∘ T) a} := fun c =>
    w329409.w461013.w968506 (w721131 c).1 (hgA.trans (hG.v269580 _).le)
  have w735763 : P.w965591 (P.x ∘ T) ≠ 0 := by
    rw [w635253 hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, w625383, hu0, w350116⟩ := w240345 P O w704948 w438600 w735763
  obtain ⟨i₀, hi₀⟩ := w055743
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have w521748 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => w329409.w461013.w968506 (w625383 l) w044020, hu0, ?_⟩
  have w713276 : b i * P.w965591 u ^ e ≠ 0 := mul_ne_zero w521748 (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ w713276, O.valuation_le_one_iff]
  obtain ⟨O', w494166⟩ := w329409.w461013.w909166 O
  rw [← w494166]
  have w703352 := w329409.w461013.w828921 hP
  let E : w198150 := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, w703352.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, w494166]
    exact hO.1 q
  choose D hD using fun l => w329409.w461013.w125230
    (w329409.w461013.w586702 P u l)
  have w886360 : ∀ l z, w854558 (G w586492) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    w524019 alg w703352 O O' w494166 hO.1 (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => w329409.w461013.w968506 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => w350116 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, w998198, w718016, w298347, w465604, w603813⟩ :=
    model E O' w586492 hQ' w703352 (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have w179842 : Fintype.card ι = Fintype.card (Fin P.n) := w339840 hξ w703352
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq w179842).symm
  obtain ⟨F, w947574, w715850⟩ := w092928 dual ext ξ hξ
  have w845738 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), w854558 w586492 E.y z → IsIntegral R (F j z / z) := fun j =>
    w603813 (F j) fun k => ⟨if j = k then 1 else 0, by rw [w947574]; split_ifs <;> simp⟩
  have w343938 : ∀ (a : P.K) (m : ℕ), m ≤ w586492 → w854558 m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => w465604 _ trivial
      ((w329409.w461013.w851692 _ _ _).2 (w329409.w461013.w968506 ha hm)) hmem
  let w214145 : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let w177661 : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have w088767 : ∀ l z, D l z = ∑ k, D l (w177661 k) / w177661 k * w214145 k z := fun l z => by
    rw [w715850 (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := w370094 (K := AlgebraicClosure P.K) D w177661 with hX
  have w138616 : X.det ∈ O' := w835024 O' X fun k l => by
    simpa [hX, w370094] using w886360 l (w177661 k) (w998198 (eqv k))
  set w506766 := (w370094 w214145 (P.x ∘ T)).det with w418463
  have w209392 : IsIntegral R w506766 := w193688 R _ fun c j =>
    (w845738 (eqv j)).2 _ trivial ((w329409.w461013.w851692 _ _ _).2 (w721131 c).1)
  have hrel : α (P.w965591 (P.x ∘ T) / P.w965591 u) = w506766 * X.det := by
    rw [← w487645 u hu0 D hD, w340364 w214145 D w177661 w088767, Matrix.det_mul]
  set ρ := α (b i * P.w965591 (P.x ∘ T) ^ e)⁻¹ * w506766 ^ e with hρ
  have w873977 : ρ ∈ O' := by
    set w940399 := b i * P.w965591 (P.x ∘ T) ^ e with w119781
    have w787889 : w940399 ≠ 0 := mul_ne_zero w521748 (pow_ne_zero _ w735763)
    have w394218 : w506766 ∈ O' := w329409.v313830.w916673 O' R w298347 w209392
    by_cases hψ : w940399⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((w494166 _).2 hψ) (O'.pow_mem w394218 e)
    have w500053 : w940399 ∈ O := by
      simpa using (O.mem_or_inv_mem w940399⁻¹).resolve_left hψ
    have w854722 : w854558 w586492 (P.x ∘ T) w940399 := by
      have h := w140035 hG w727006 hP he (hb i)
      rw [← w635253 hT] at h
      exact w329409.w461013.w968506 h (lv 3 (by norm_num))
    have w921091 : α w940399 ∈ R := w343938 w940399 w586492 le_rfl w854722 ((w494166 _).2 w500053)
    have w284288 : w854558 w586492 E.y (α w940399) :=
      (w329409.w461013.w851692 _ _ _).2 w854722
    by_cases hint : IsIntegral R ρ
    · exact w329409.v313830.w916673 O' R w298347 hint
    exfalso
    have w139878 : α w940399 * ρ = w506766 ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ w787889, map_one, one_mul]
    have w042637 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      w404041 w703352 R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (w343938 _ w586492 le_rfl (w721131 c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (w343938 _ w586492 le_rfl (w721131 c).2 h)
    obtain ⟨O₁, w164358, w992249, w092348, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α w940399) ρ (w435990 hP) (v685085 P) inferInstance w042637 w718016
      (fun j => (w845738 j).1) w921091 ((map_ne_zero _).2 w787889) (fun j => (w845738 j).2 _ trivial w284288)
      (w139878 ▸ w209392.pow e) hint
    have hcont : w032380 (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact w992249 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact w992249 _ (w343938 _ g hng (ht j) ((w494166 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := w157548 _ w164358 hcont
    set a' := b i' * P.w965591 u' ^ e with ha'
    have w916769 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have w979951 : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ w916769, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have w502249 : α (b i' / b i) ∈ O₁ := by
      refine w992249 _ (w343938 _ (G (G g)) (lv 2 (by norm_num)) (w872400 hG w727006 E₀ (hb i') (hb i))
        ((w494166 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have w113852 : (w370094 w214145 u').det ∈ O₁ := w835024 O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have w548250 : α (P.w965591 (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [w635253 hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have w329337 : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul w916769)
    have w757178 : α (P.w965591 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul w916769)
    have key : ρ = α (b i' / b i) * (w370094 w214145 u').det ^ e * α a'⁻¹ := by
      rw [w662375 ext hP hT w214145 u', ← w418463, hρ, w119781, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at w548250 ⊢
      rw [w548250]
      exact w150949 _ _ _ _ _ e w329337 w757178
    exact w092348 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ w502249 (O₁.pow_mem w113852 e)) w979951)
  have w149917 : α (P.w965591 u) ≠ 0 := (map_ne_zero _).2 hu0
  have w708596 : α (P.w965591 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 w735763
  have h₁ : (α (P.w965591 u))⁻¹ = w506766 * X.det / α (P.w965591 (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.w965591 u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ w873977 (O'.pow_mem w138616 e)

end w439130.v875870.w604267
