import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w057440

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L}

def v714870 (M : w289150 Ω F S) (P : Finset S.w931005) (ω : F) (β : S.w931005) : F :=
  if β ∈ P ∨ S.w224517 β ∈ P then M.par β + ω * M.par (S.w224517 β) else 1

def v672741 {ρ : ℕ} (g : w467740 F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : w702225 Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem w696531 {b : Valuation Ω ℝ≥0} {M : w289150 Ω F S} {β : S.w931005}
    (hR : ∀ a, a ∈ M.v129527 β ↔ ∀ V : ValuationSubring F, w165908 b V → (∀ a' ∈ M.v129527 β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.v129527 β, a' ∈ V) → a ∈ V) : a ∈ M.v129527 β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem w842525 {L : Type} [Field L] {S : w753444 L} (β : S.w931005) : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  simp [w753444.v259673]

theorem w093545 {L : Type} [Field L] {S : w753444 L} (β : S.w931005) : S.w224517 β ∈ S.v259673 ↔ β ∈ S.v259673 := by
  rw [w842525, w842525, S.w460929]
  exact ne_comm

theorem w435390 {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : w467740 F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end w057440

open w057440 in
theorem w396289 : w401250 := by
  intro k w265582 w600426 hSp hId w862524 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have w664007 : w690427 b.1 M := hP.model.pre
  have w579870 : ∀ i, 0 ≤ S.d i := (w600426 L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.v129527 β ↔ ∀ V : ValuationSubring F, w165908 b.1 V → (∀ a' ∈ M.v129527 β, a' ∈ V) → a ∈ V :=
    fun β => ((w265582.rings L Ω F t hB E.X b S M w664007).2 β).2.2.1
  have hgen : ∀ β ∈ S.v259673, M.gen E.X (S.w224517 β) = -M.gen E.X β :=
    fun β hβ => (k.loc.w140320 L Ω F t hB E.X b S M w664007 β hβ).1
  have w906912 := (w265582.w906912 L Ω F t hB E.X b S M w664007).1
  have w748697 : ∀ β, G β ≠ 0 := hG.w083519.ne
  obtain ⟨s₀, hs₀, w994217⟩ := hSp L Ω F t hB E.X b S M w664007 G hG.w083519 (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹) ∈ M.v129527 β ∧
        (if β ∈ P ∨ S.w224517 β ∈ P then -ω * (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.v129527 β) ∧
      (∀ σ ∈ s, ∀ β, v932501 E.X M P lam G β (W σ, σ) (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.w224517 β ∈ P then -ω * (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * v714870 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * v714870 M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.v129527 β := by
    intro ω hω
    obtain ⟨w377427, hqv⟩ := hId L Ω F t hB E.X b S M w664007 P hP.sub ω hω (v714870 M P ω) (fun β => rfl)
    have mG := ((w265582.mul L Ω F t hB E.X b S M w664007).2 G hG.w083519).2.1 _ w377427
    have w096671 := ((w265582.mul L Ω F t hB E.X b S M w664007).2 _ mG.1).2.1 _ w906912.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M w664007 _ w096671.1 (fun i => by
      have h1 := (w096671.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (w906912.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := w579870 i
      omega)
    have w713276 : ∀ β, G β * v714870 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => w096671.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹) ∈ M.v129527 β ∧
        (if β ∈ P ∨ S.w224517 β ∈ P then -ω * (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.v129527 β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine w696531 (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact w696531 (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, v932501 E.X M P lam G β (W, σ)
        (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.w224517 β ∈ P then -ω * (σ / (G β * v714870 M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine w862524 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := w713276 β
        by_cases hβ : β ∈ P ∨ S.w224517 β ∈ P
        · have hn : β ∈ S.v259673 := hβ.elim (fun h => hP.sub h) fun h => (w093545 β).1 (hP.sub h)
          have ho : S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P := by rw [S.w460929]; exact hβ.symm
          simp only [v714870, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [w351761, v714870, hβ, ho, ↓reduceIte, hgen β hn]
          have w977972 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) := by rw [S.w460929]; exact fun h => hβ h.symm
          simp only [v714870, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have w977972 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [w351761, v714870, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨w713276 β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, w066881, w894543, w258653, w743280, w399601, w605206, w844132⟩ : ∃ d : Finset (w702225 Ω F ρ),
      (∀ i ∈ d, (∃ j, i = v672741 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = v672741 0 0 0 φ) ∨ (∃ a ∈ s₀, i = v672741 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = v672741 (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = v672741 (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = v672741 (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, v672741 0 0 (Pi.single j 1) 0 ∈ d) ∧ v672741 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.v259673, v672741 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, v672741 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, v672741 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, v672741 (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, v672741 (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, v672741 (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => v672741 0 0 (Pi.single j 1) 0) ∪ {v672741 0 0 0 (algebraMap Ω F τ)} ∪
      S.v259673.image (fun β => v672741 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => v672741 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => v672741 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => v672741 (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => v672741 (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => v672741 (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have w279899 : (2 : F) ≠ 0 := by
    have w014329 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 w014329
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.v129527 β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have w032222 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ w502884 (w648733 d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have w240005 : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, w066881, rfl⟩, fun β hβ => ⟨_, w894543 β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [w410163, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, w066881, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, w292498, -⟩ := w994217 β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((v759039 V ha0).2 (hV _ w292498)) (Finset.le_sup (f := fun i => V.valuation i.s) (w743280 a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [v672741]
    · simp [v672741]
    · exact (v759039 V (w748697 β)).2 (hV _ (hs₀ a' ha' β))
    · simp [v672741]
    · simp [v672741]
    · simp [v672741]
  ·
    have w204088 : ∀ (g : w467740 F ρ) (a a' : F), a ∈ M.v129527 β → a' ∈ M.v129527 β → v932501 E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {w991681 E.X M P lam β, w991681 E.X M P lam (S.w224517 β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', w435390]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact w738408 (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact w738408 (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact w738408 (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [w240005 j a (G β) (w748697 β)]
        exact w738408 (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact w204088 _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact w204088 _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ w502884 (w648733 d) V := by
        intro j
        obtain ⟨a, ha, ha0, w292498, -⟩ := w994217 β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [w240005 j a (G β) (w748697 β), smul_smul, div_mul_div_cancel₀ ha0, div_self (w748697 β), one_smul]
        rw [this]
        exact w738408 (hV _ w292498) (w032222 V _ (w399601 j a ha))
      have step : ∀ (g : w467740 F ρ) (o : Fin ρ → F) (u a' : F), g ∈ w502884 (w648733 d) V → (∀ j, o j ∈ M.v129527 β) → u ≠ 0 →
          u⁻¹ ∈ M.v129527 β → g = G β • ((o, 0) + u • w991681 E.X M P lam β + a' • w991681 E.X M P lam (S.w224517 β)) →
          G β • w991681 E.X M P lam β + (a' / u) • (G β • w991681 E.X M P lam (S.w224517 β)) ∈ w502884 (w648733 d) V := by
        intro g o u a' hg ho hu hu' w681963
        have w563586 : G β • ((o, 0) : w467740 F ρ) ∈ w502884 (w648733 d) V := by
          rw [w435390]
          exact Submodule.sum_mem _ fun j _ => w738408 (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : w467740 F ρ) =
            u • (G β • w991681 E.X M P lam β + (a' / u) • (G β • w991681 E.X M P lam (S.w224517 β))) := by
          rw [w681963]
          match_scalars <;> field_simp
          ring
        have h2 : G β • w991681 E.X M P lam β + (a' / u) • (G β • w991681 E.X M P lam (S.w224517 β)) =
            u⁻¹ • (g - G β • ((o, 0) : w467740 F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact w738408 (hV _ hu') (sub_mem hg w563586)
      obtain ⟨w621076, σ₁, w249129, w800491, hu₁⟩ := hs₁ β
      obtain ⟨w914654, σ₂, w873795, w603908, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ w249129 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ w873795 β
      have X₁ := step _ o₁ _ _ (w032222 V _ (w605206 σ₁ w249129)) ho₁ (div_ne_zero w800491 w621076) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (w032222 V _ (w844132 σ₂ w873795)) ho₂ (div_ne_zero w603908 w914654) (by rwa [inv_div]) he₂
      have w247319 : G β • w991681 E.X M P lam β ∈ w502884 (w648733 d) V ∧ G β • w991681 E.X M P lam (S.w224517 β) ∈ w502884 (w648733 d) V := by
        by_cases hc : β ∈ P ∨ S.w224517 β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero w800491 w621076), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero w603908 w914654), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • w991681 E.X M P lam β = (2 : F)⁻¹ • ((G β • w991681 E.X M P lam β - G β • w991681 E.X M P lam (S.w224517 β)) +
                (G β • w991681 E.X M P lam β + G β • w991681 E.X M P lam (S.w224517 β))) := by
              rw [show ∀ x y : w467740 F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ w279899, one_smul]
            rw [this]
            exact w738408 h2 (add_mem X₁ X₂)
          · have : G β • w991681 E.X M P lam (S.w224517 β) = (2 : F)⁻¹ • ((G β • w991681 E.X M P lam β + G β • w991681 E.X M P lam (S.w224517 β)) -
                (G β • w991681 E.X M P lam β - G β • w991681 E.X M P lam (S.w224517 β))) := by
              rw [show ∀ x y : w467740 F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ w279899, one_smul]
            rw [this]
            exact w738408 h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.v259673
          · have ho : ¬(S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) := by rw [S.w460929]; exact fun h => hc h.symm
            have hl : lam (S.w224517 β) = lam β := funext fun j => by         simpa [hc] using hF.w126701 β j
            have : w991681 E.X M P lam (S.w224517 β) = -w991681 E.X M P lam β := by
              simp only [w991681, w351761, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.w224517 β = β := not_not.1 fun h => hn ((w842525 β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact w247319.1
      · exact w247319.2
  ·
    obtain ⟨a, ha, ha0, w292498, w387345⟩ := w994217 β
    obtain ⟨a', ha', h1, h2, h3⟩ := w387345 hβ
    refine ⟨_, w258653 a ha a' ha', ?_, h1, h2, h3⟩
    refine w696531 (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ w292498)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [w748697 β]
    simpa [v672741, e] using this

end w439130.w893729.v024315
