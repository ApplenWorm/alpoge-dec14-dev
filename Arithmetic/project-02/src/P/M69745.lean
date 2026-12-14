import P.M88207
import P.M99378

noncomputable section

namespace w439130.w705092.w374723
open w351061 w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870.w604267.w713173

theorem w115301 (dual : w850248.w248227) (ext : w850248.w469660)
    (pole : v875870.w604267.w651519) {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) (w810432 : w242247 G)
    (alg : v518328.w281902 G) (model : w329409.w363371 G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hT : w798481.w360299 P T) (he : e ≤ g) {f b : P.K}
    (hb : w854558 g (P.x ∘ T) b) (w521748 : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | w854558 g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (w157548 : ∀ O₁, w556954 P.n O₁ → (∀ a ∈ O, w854558 g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.w965591 u) ^ e) :
    ∃ u, (∀ l, w854558 (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.w965591 u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set w586492 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ w586492 := fun i hi => w496146 hG g hi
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
  refine ⟨u, w625383, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', w494166⟩ := w329409.w461013.w909166 O
  rw [← w494166]
  have w703352 := w329409.w461013.w828921 hP
  let E : w198150 := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, w703352.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, w494166]
    exact hO q
  choose D hD using fun l => w329409.w461013.w125230
    (w329409.w461013.w586702 P u l)
  have w886360 : ∀ l z, w854558 (G w586492) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    w524019 alg w703352 O O' w494166 hO (hn.trans (hng.trans hgA))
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
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => w343938 a g hng ha.1 ((w494166 _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have w708596 : α (P.w965591 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 w735763
  have hb' : α b ≠ 0 := (map_ne_zero _).2 w521748
  set ρ := α (f * b) * α (b * P.w965591 (P.x ∘ T) ^ e)⁻¹ * w506766 ^ e with hρ
  have w873977 : ρ ∈ O' := by
    set w940399 := b * P.w965591 (P.x ∘ T) ^ e with w119781
    have w787889 : w940399 ≠ 0 := mul_ne_zero w521748 (pow_ne_zero _ w735763)
    have w394218 : w506766 ∈ O' := w329409.v313830.w916673 O' R w298347 w209392
    by_cases hψ : w940399⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (w298347 _ hcR) ((w494166 _).2 hψ)) (O'.pow_mem w394218 e)
    have w500053 : w940399 ∈ O := by
      simpa using (O.mem_or_inv_mem w940399⁻¹).resolve_left hψ
    have w854722 : w854558 w586492 (P.x ∘ T) w940399 := by
      have h := w140035 hG w727006 hP he hb
      rw [← w635253 hT] at h
      exact w329409.w461013.w968506 h (lv 3 (by norm_num))
    have w921091 : α w940399 ∈ R := w343938 w940399 w586492 le_rfl w854722 ((w494166 _).2 w500053)
    have w284288 : w854558 w586492 E.y (α w940399) := (w329409.w461013.w851692 _ _ _).2 w854722
    by_cases hint : IsIntegral R ρ
    · exact w329409.v313830.w916673 O' R w298347 hint
    exfalso
    have w139878 : α w940399 * ρ = α (f * b) * w506766 ^ e := by
      have : α w940399 ≠ 0 := (map_ne_zero _).2 w787889
      rw [hρ, map_inv₀]
      field_simp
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
      (w139878 ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (w209392.pow e)) hint
    obtain ⟨u', hu'⟩ := w157548 _ w164358 fun a ha h => w992249 _ (w343938 a g hng h ((w494166 _).2 ha))
    have w632629 : P.w965591 u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w632629)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have w113852 : (w370094 w214145 u').det ∈ O₁ := w835024 O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have w548250 : ∏ c, α (P.x (T c)) = (α (P.w965591 (P.x ∘ T)))⁻¹ := by
      rw [w635253 hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have w757178 : α (P.w965591 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 w632629
    have key : ρ = α (f / P.w965591 u' ^ e) * (w370094 w214145 u').det ^ e := by
      rw [w662375 ext hP hT w214145 u', ← w418463, hρ, w119781, ← hα, w548250]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact w092348 (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem w113852 e))
  have w149917 : α (P.w965591 u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.w965591 u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ w873977 (O'.pow_mem w138616 e)

theorem w284160 : w410125 := by
  intro dual ext pole G G' hL w727006 w810432 alg model s d m N X e hy he hm f hfe w463900 O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.w016201 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.w767781 (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => w329409.w461013.w968506 (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (v815322 hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => w329409.w461013.w968506 (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [w931289.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have w429416 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : w198150 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := w115301 dual ext pole hG w727006 w810432 alg model hP (X.w296222 _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.w086246] using
      w329409.w461013.w968506 (w794293 w727006 E (he.2 i)) (hG.v269580 _).le)
    (inv_ne_zero w429416) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.w086246] using w872400 hG w727006 E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.w561755, w931289.Le] using w463900 O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.w561755, w931289.Le] using hle⟩
  simpa only [X.w086246] using w329409.w461013.w968506 (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end w439130.w705092.w374723
