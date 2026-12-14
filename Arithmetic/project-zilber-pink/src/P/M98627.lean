import P.M12698
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem w591917 {E q h h₁ A W n : ℝ} (w926895 : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (w492572 : 0 ≤ W) (n0 : 0 ≤ n)
    (w652317 : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : v019152) (wt : w930260) (gc : w475022) {M c2 : ℕ} (M0 : 0 < M) (w376869 : 8 ∣ M)
    (ih : ∀ a < g, w860403 a r M (fun _ _ _ => True) ∧ w818897 a M)
    (d2 : ∀ (X : ℝ) (T : w300491 (g + r)) (k : w870640) [NumberField k] y, 2 ≤ X →
      w703009 M T k y → w908730 X T → ∃ g₀ < g, ∃ (T₀ : w300491 (g₀ + r)) (w200115 : Sub r) (k₀ : w870640) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ w703009 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      w886607 w200115 ∧ ∀ (σ : ℂ ≃+* ℂ) T' w284486 𝔲 (Y : ℝ), w886607 𝔲 → σ (w642562.w882505 M) = w642562.w882505 M → F.v089376 (w982834 g r) (w228282.co M) σ T T' →
      F.v089376 (w982834 g₀ r) (w228282.co M) σ T₀ w284486 → w775760 (𝔲 ⊔ w200115) Y w284486 T₀ → w775760 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w886607 𝔲 → w703009 M T k y →
      w703009 M T' k y' → w908730 A T' →
      w654877 k (w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T'))) (ht y / A + A ^ c) ∨ w775760 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := w419407 c0 g
  obtain ⟨q, hq⟩ := w419407 (fun a => Fintype.card (w247873 a r M) ^ 2) g
  have pE := w682678.v011996.pow c2
  have w518100 := (((((w682678.const q).add w682678.v122109).pow 2).mul (pE.pow 4)).mul w682678.v011996).pow c1
  obtain ⟨c, hc⟩ := ((w682678.v122109.add ((pE.pow 3).mul w518100)).add (w682678.const M)).add ((w682678.v011996.add w518100).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' w726233 => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have w926895 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w800264 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ w926895)))
  have hn := fun h₁ n => w591917 (h₁ := h₁) (n := n) w926895 q0 (w552000 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans w800264) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc w800264 hn
  have w492572 : 0 ≤ A' ^ c1 := by positivity
  have w352017 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have w926680 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have w253539 := div_nonneg (w552000 y) (zero_le_two.trans A2)
  refine w322135 (w122535 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (w842738 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := w733121 le
  have := w086941 (IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))))
  obtain ⟨a, w412269, T₀, w200115, k₀, _, y₀, w797214, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({w642562.w882505 M} ∪ Set.range (w022064 (w228282.co M T'))))
    (fun i => ⟨w022064 (w228282.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ w726233
  obtain ⟨S, hS, w542968⟩ := w361913 w797214 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (w506856 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans w926895))
  have w002935 : ∀ {O σ}, w521768 O σ → O.valuation (M : ℂ) = 1 → (w022064 (w228282.co M T') = fun i => σ (w022064 (w228282.co M T) i)) →
      σ.symm (w642562.w882505 M) = w642562.w882505 M ∧ ∀ i, σ.symm (w022064 (w228282.co M T') i) = w022064 (w228282.co M T) i := fun i v e =>
    ⟨w003918 (w029812 i) M0 w376869 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine w322135 (w430143 wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, w521768 O σ ∧
      (w022064 (w228282.co M T') = fun i => σ (w022064 (w228282.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => w842738 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := w552000 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := w002935 i₂ v₂ e₂
    obtain ⟨w284486, -, -, w391106⟩ := gc a r M M0 (ih a w412269).2 σ₂.symm (w292822 M0 z₂) T₀ h₀.1
    have w382967 : ∀ i, w022064 (w228282.co M w284486) i = σ₂.symm (y₀ i) := fun i => by rw [w175206 w391106.2.2, w974397, h₀.2.2]
    obtain ⟨K, w413455, w988597, w635076, w217705⟩ := v414535 k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨w542968 σ fun a ha => hσ a (le ha), w542968 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := w437417 σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := w086941 K
    obtain ⟨B, hB⟩ := hc0 a w412269 A' w800264
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a w412269.le)
    rcases (hB (𝔲 ⊔ w200115) w284486 T₀ K (fun i => ⟨_, w217705 (.inr i)⟩) (fun i => ⟨_, w217705 (.inl i)⟩) (w463892 hu hu₁)
      ⟨w391106.2.1, w988597 hT.2.1, fun i => (w382967 i).symm⟩ ⟨h₀.1, w988597 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine w322135 (((wt k).2.2.2 K _ _ (S.card * S.card) w988597).2 (w635076.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [w382967, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact w506856 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a w412269.le)
    · refine absurd (w623061 (tr σ₂.symm T w284486 𝔲 _ hu z₂ ⟨hT'.1, hT.1, w958780 ?_⟩ w391106 (w623061 n up)) ?_) nb
      · rw [w974397]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, w542968 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := w326600 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(w002935 i v e).1.trans (w002935 i₁ v₁ e₁).1.symm, ((w002935 i v e).2 j).trans ((w002935 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem w074368 (h0 : v019152) : w642562.w190361 := by
  intro lw wt gc good d1 d2 w744003 w293067 g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine w583910 (w258983 (w258983 (lw g) (w258983 (d2 g) (w744003 g))) (w166279 _ g fun a ha => w258983 (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, w744003⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.w670872⟩) d2
  obtain ⟨w246440, w744003⟩ := w744003 r
  obtain ⟨cd, w293067⟩ := w293067 g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((w682678.const q).add w682678.v122109).mul w682678.v011996
  obtain ⟨c, hc⟩ := ((p1.pow w246440).add (p1.pow cd)).add (((p1.pow cd).add w682678.v011996).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w800264 : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, w744003⟩ := w744003 _ w800264
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have w352017 : 0 ≤ (((q : ℝ) + 1) * A) ^ w246440 := by positivity
  have w926680 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have w569026 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have w253539 := w552000 y
  rcases w293067 _ w800264 T' k y' hT' with w | w726233
  · have key : ∀ Q : ValuationSubring ℂ → Prop, w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧
        w704813 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ w246440) →
        w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      w842738 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => w322135 (w359202 wt h w fun O _ x =>
        (em (w704813 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (w506856 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans w800264)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := w744003 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => w322135 (key (fun _ => True) (w322135 h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => w623061 h (by linarith),
      r2.imp (key _) fun h => w996828 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (w017899 w726233 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => w322135 h (fun _ x => x.1) ?_) fun h => w623061 h (by linarith),
      .inr (w996828 (d1 _ 𝔲 hu T' hT'.1 w726233) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left w253539 (by linarith : 0 < A) (le_add_of_nonneg_left w926680)
    linarith
end w228282.w580425
