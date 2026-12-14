import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w379938

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem v044886 (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem w818293 (hs : v234420) (G H : Finset F)
    (w491845 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ w502884 G V := fun w hw =>
    hs Ω F F G w fun V hV => (w672283 V G w).2 ((Finset.le_sup hw).trans (w491845 V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (w672283 V G w).1 this

theorem w440858 (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro w573381
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (w573381 j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem w762241 (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (w573381 : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (w573381 j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem w547074 (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end w439130.w893729.v024315.w379938

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879 w379938
open scoped NNReal Classical Matrix

theorem w585617 : w906917 := by
  intro k w265582 w574403 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have w544947 := k.w453110 hB
  have hC := k.w482450
  obtain ⟨-, hd'⟩ := w574403 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ w410163 d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let w792351 : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let w478572 : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have w701893 : ∀ V : ValuationSubring F, w792351.sup V.valuation = v458770 d V ^ 3 := fun V => by
    have h1 := v044886 V d (d ×ˢ d) (fun i : w702225 Ω F ρ => i.g.2) (fun q : w702225 Ω F ρ × w702225 Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := v044886 V d d (fun i : w702225 Ω F ρ => i.g.2) (fun i : w702225 Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [w792351, Finset.sup_image, Function.comp_def]
    rw [h1, h2, v458770, pow_three]
  have w038803 : ∀ V : ValuationSubring F, w478572.sup V.valuation = w592866 d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := v044886 V (d ×ˢ (d ×ˢ d)) E.l (fun q : w702225 Ω F ρ × w702225 Ω F ρ × w702225 Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := v044886 V d (d ×ˢ d) (fun i : w702225 Ω F ρ => i.s) (fun q : w702225 Ω F ρ × w702225 Ω F ρ => q.1.s * q.2.s)
    have h2 := v044886 V d d (fun i : w702225 Ω F ρ => i.s) (fun i : w702225 Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [w478572, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, w592866, pow_three]
  have w491845 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w792351.sup V.valuation = w478572.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [w701893, w038803, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := w818293 w265582.w946033 w792351 w478572 fun V hV => (w491845 V hV).ge
  obtain ⟨A2, hA2⟩ := w818293 w265582.w946033 w478572 w792351 fun V hV => (w491845 V hV).le
  have a1 := w441816 w544947 {t}
  have a2 := w441816 w544947 (Finset.univ.image E.κ)
  have a3 := w441816 w544947 ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have w560602 := w441816 w544947 (d.image w702225.c)
  have w531508 := w441816 w544947 ((w410163 d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have w142267 := w441816 w544947 ((Finset.univ ×ˢ w410163 d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := w441816 w544947 (A1 ∪ A2)
  refine w633383 (w544947.both _ _ a1 (w544947.both _ _ a2 (w544947.both _ _ a3 (w544947.both _ _ w560602 (w544947.both _ _ w531508
    (w544947.both _ _ w142267 a7)))))) fun b ⟨h1, h2, h3, h4, h5, w911673, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have w943557 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have w162504 : ∀ e ∈ w410163 d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ w410163 d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ w410163 d, b.1 (f j e) ≤ 1 := fun j e he =>
    (w911673 _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ w410163 d))).1
  have hball : v142819 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [v142819, Set.mem_ofPred_eq, w440858 b.1 (w410163 d) f hf w162504 hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, w802658⟩ := hd.base.1
      simpa [(hc i hi).2 w802658] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have w313712 : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have w570746 : ∀ V, w165908 b.1 V → w592866 d V ≠ 0 ∧ v458770 d V ≠ 0 ∧
      v458770 d V ^ 3 * w731930 t E V = w592866 d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have w895881 : w731930 t E V = 1 := by
      rw [w731930, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ w592866 d V := Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ v458770 d V := Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [w895881, mul_one, ← w701893, ← w038803, e]
  have hmem : ∀ v, v ∈ v142819 b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v w573381 => w762241 b.1 ((hmem v).1 w573381), fun j => ⟨(hmem _).2 (w313712 j),
    fun a => w547074 b.1 (fun k => w943557 a k) (w313712 j)⟩, by simp, by simp⟩, fun v w573381 => ?_, ?_, w570746⟩
  · rw [map_mul]
    exact mul_le_one' (w547074 b.1 hκ ((hmem v).1 w573381)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [w553964], ?_⟩, fun q _ _ _ => by simp [w218967],
      fun q _ _ _ => by simp [w218967], fun q _ _ _ => by simp [w218967]⟩
    have hH : w165908 b.1 V := fun a ha => (hV _).2 ⟨y.w133803 hC.w041664 a, by
      rw [y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]; exact ha⟩
    simp only [map_one, one_mul]
    exact (w570746 V hH).2.2.ge

end w439130.w893729.v024315
