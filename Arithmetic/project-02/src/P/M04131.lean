module
public import P.M25134
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Module TopologicalSpace w439130.V.w052580 w667230

namespace w825287

private theorem v016495 {k : Type} [Field k] (V : w667230 k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {w644953 : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : w644953 ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • w644953 = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' w644953 h₀).1 hfin ω

private theorem w361956 (hPL : w110534) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : w877358 F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem w463406 (hPL : w110534) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : w877358 F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [w877358.bound]; rw [h]; simp]
  exact Real.log_one

private theorem w300860 (hPL : w110534) {F : Type} [Field F] [NumberField F]
    (w : w877358 F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem w617720 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem w311566 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end w825287

open w825287 in
theorem w588534 : w825287 := by
  intro hPL w445303 w143720 hCE hSB hHG w899486 w205450 w468990 w252779 w717890 w045178 w885552 w685455 k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, w644953, hK⟩ := hCE k (w937455 V)
  obtain ⟨D', w465694, w611273, w794531⟩ := w468990 k (w937455 V) D hD
  obtain ⟨A, w184933, w659152⟩ := w252779 k V
  obtain ⟨w988597, w194647⟩ := w445303 k (w937455 V) K
  obtain ⟨w627752, w970660⟩ := w445303 k (w937455 V) D'
  obtain ⟨w053395, w403622⟩ := w445303 k (w937455 V) A
  choose f hf using fun i => v016495 (w937455 V) (w205450 k _) hK.1 (ω i)
  have w114966 : ∀ i x, w078076 x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    w045178 k V D K D' A w644953 a (f i) hK w465694 w184933 (by rw [hf i]; exact hω i)
  have w763905 : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (w937455 V).v294081 F)
        (w : w877358 F), P.pt ∉ Z → Real.log (w.norm (P.v080867 (f i))) ≤
          w988597 F P w + w627752 F P w + a * w053395 F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, w512847, hb⟩ := hSB k (w937455 V) (Fin 3) ![K, D', A] ![w988597, w627752, w053395]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [w194647, w970660, w403622]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change w078076 x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact w114966 i x)
    refine ⟨Z, M, w512847, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * w988597 F P w + ((1 : ℤ) : ℝ) * w627752 F P w + ((a : ℤ) : ℝ) * w053395 F P w + _ = _
    push_cast
    ring
  choose w381933 w618418 w796781 hMs using w763905
  obtain ⟨w721042, w315701, w015004⟩ := w899486 k (w937455 V)
  obtain ⟨w678417, w336062, hu⟩ := w721042 ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.w979042 i) (V.w979042 0) hi)
  obtain ⟨w902339, w485425, hKs⟩ := w315701 K
  obtain ⟨w335606, w155338, hAs⟩ := w315701 A
  obtain ⟨w948463, w375998, w892869, hB⟩ := w885552 k V D D' w627752 hD w465694 w970660
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.w667821 b).1 ∧
      w784698 (V := w937455 V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.w531633 x
    ⟨b, hb, w184933 b x hb⟩
  have w683887 : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.w979042 0
    have := V.w979042 b
    have := A.w707000 x
    field_simp
  obtain ⟨w023956, w997774, w722121, w208075, hH⟩ := hHG k (w937455 V) A w053395 (V.M + 1)
    (fun i => V.coord i / V.coord 0) w403622
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, w683887 x b i]
      exact (w461946 x).mul_mem ((V.w483615 b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [w683887 x b b, div_self (V.w979042 b), one_mul]
      exact hu.v308409)
  obtain ⟨w440970, w520786, w546904⟩ := w015004 {i // f i ≠ 0} w381933 w796781
  obtain ⟨w098575, w259312, w714605⟩ := w685455 k (w937455 V) K A 1 (fun _ => D') ⟨w644953, hK⟩ w659152
    (fun _ => w611273) r ε hε
  obtain ⟨Z, w512847, w776354⟩ := w015004 (Fin 7) ![w098575, w440970, w678417, w902339, w335606, w948463, w023956]
    (by intro i; fin_cases i; exacts [w259312, w520786, w336062, w485425, w155338, w892869, w208075])
  obtain ⟨C₁, hC₁⟩ := w714605 w988597 w053395 (fun _ => w627752) w194647 w403622 (fun _ => w970660)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, w618418 i : ℕ+) : ℕ) + Real.log (w375998 : ℕ)) +
    (a + ε) * w722121, w512847, ?_⟩
  intro F _ _ _ hr P w144009 w883164 y z hy hz
  have hnot : ∀ i, P.pt ∉ ![w098575, w440970, w678417, w902339, w335606, w948463, w023956] i := fun i h => w144009 (w776354 i h)
  obtain ⟨P', w411561, hP'⟩ := w717890 k V F P
  have w161318 : P'.pt ∉ w098575 := w411561 ▸ hnot 0
  have w877698 : P'.pt ∉ w440970 := w411561 ▸ hnot 1
  have w577635 : P'.pt ∉ w678417 := w411561 ▸ hnot 2
  have hPK : P'.pt ∉ w902339 := w411561 ▸ hnot 3
  have w239323 : P'.pt ∉ w335606 := w411561 ▸ hnot 4
  have w982678 : P'.pt ∉ w948463 := w411561 ▸ hnot 5
  have w550723 : P'.pt ∉ w023956 := w411561 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.w979042 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.w979042 0)])
  obtain ⟨c', hc', w100591⟩ := hP' (Fin (N + 1)) _ w644953 f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have w333658 : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.v080867 (f i)) ≠ 0 := fun h => w333658 (by
    rw [w100591]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have w135205 : P'.v080867 0 = 0 := by simpa using P'.w118507 0
  have w372449 : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have w049608 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := w143720 k _ K w988597 w194647 F P' fun h => hPK (hKs h)
  have w599326 := w143720 k _ D' w627752 w970660 F P' (by rw [w794531, w411561]; exact w883164)
  have hsA := w143720 k _ A w053395 w403622 F P' fun h => w239323 (hAs h)
  have w244723 : ∀ (w : w877358 F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (w618418 j)) ≤ Real.log (w.bound (∏ i, w618418 i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ w618418 (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (w618418 j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, w618418 i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have w225198 : ∀ w : w877358 F, Real.log (⨆ i, w.norm (P'.v080867 (f i))) ≤
      w988597 F P' w + w627752 F P' w + a * w053395 F P' w + Real.log (w.bound (∏ i, w618418 i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.v080867 (f i)) = ⨆ j, w.norm (P'.v080867 (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have w731994 : P'.v080867 (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.v080867 (f j) = 0
      have hle : w.norm (P'.v080867 (f j)) ≤ w.norm (P'.v080867 (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.v080867 (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => w731994 (by rw [h, w135205])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => w877698 (w546904 ⟨i, hfi⟩ h)).trans
      (by linarith [w244723 w ⟨i, hfi⟩])
  have hsN := w463406 hPL (F := F) (∏ i, w618418 i)
  have e1 : Height.logHeight z = ∑ᶠ w : w877358 F, Real.log (⨆ i, w.norm (P'.v080867 (f i))) := by
    rw [w100591, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : w877358 F, Real.log (⨆ i, w.norm (P'.v080867 (f i))) ≤ ∑ᶠ w, w988597 F P' w +
      ∑ᶠ w, w627752 F P' w + a * ∑ᶠ w, w053395 F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, w618418 i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, w618418 i), ← w617720 (a : ℝ) hsK w599326 hsA hsN]
    exact finsum_le_finsum (w361956 hPL fun i => P'.v080867 (f i))
      (w311566 _ hsK w599326 hsA hsN) w225198
  obtain ⟨w371892, w573568⟩ := hB F P' c w982678 hc
  let T : Finset (w877358 F) :=
    Finset.univ.image Sum.inl ∪ w371892.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have w665134 : ∑ w ∈ T, w.w370835 = ∑ v ∈ w371892.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.w371612 D y =
      (∑ v ∈ w371892.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [w596018.w371612, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ w371892
  have w226176 : ∀ w, w627752 F P' w ≤ (T : Set (w877358 F)).indicator (w627752 F P') w +
      Real.log (w.bound w375998) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [w300860 hPL w w375998]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine w573568 w fun w418967 => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, w371892.mem_toFinset.2 w418967, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have w939158 : (Function.support ((T : Set (w877358 F)).indicator (w627752 F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have w313602 := w463406 hPL (F := F) w375998
  have w694113 : ∑ᶠ w, w627752 F P' w ≤ ∑ w ∈ T, w627752 F P' w + 2 * finrank ℚ F * Real.log (w375998 : ℕ) := by
    rw [← (hPL F).2.2.2.1 w375998, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib w939158 w313602]
    exact finsum_le_finsum w599326 ((w939158.union w313602).subset (Function.support_add _ _)) w226176
  have w033666 : (∑ᶠ w, w988597 F P' w) / finrank k F + (∑ w ∈ T, w627752 F P' w - ∑ w ∈ T, w.w370835) /
      finrank k F ≤ w810027 k F + ε * ((∑ᶠ w, w053395 F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' w161318 T fun _ => 0
  have w574061 : (∑ᶠ w, w053395 F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + w722121 := by
    have h := (abs_le.1 (hH F P' w550723).2).2
    unfold w793149.v319926 at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold w810027 at w033666
  rw [htc, e1, ← w665134]
  have key : (∑ᶠ w : w877358 F, Real.log (⨆ i, w.norm (P'.v080867 (f i)))) / finrank k F ≤
      (∑ᶠ w, w988597 F P' w) / finrank k F + (∑ w ∈ T, w627752 F P' w) / finrank k F +
        a * ((∑ᶠ w, w053395 F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, w618418 i : ℕ+) : ℕ) + Real.log (w375998 : ℕ)) := by
    rw [div_le_iff₀ w372449, add_mul, add_mul, add_mul, div_mul_cancel₀ _ w372449.ne',
      div_mul_cancel₀ _ w372449.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ w372449.ne']
    rw [w049608] at e2 w694113
    nlinarith
  have w727708 : (a + ε) * ((∑ᶠ w, w053395 F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * w722121 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left w574061 (by positivity)
  rw [sub_div] at w033666
  linarith

end w439130.v875870
