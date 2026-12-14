import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w337177

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem w018495 (V : ValuationSubring F) (s : Set (w467740 F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem w782370 {X : Frame Ω F} {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005} {τ : Ω}
    {lam : S.w931005 → Fin ρ → F} {G : S.w931005 → F} {d : Finset (w702225 Ω F ρ)} (hd : w997197 X M P τ lam G d)
    (β : S.w931005) (V : ValuationSubring F) (hV : ∀ a ∈ M.v129527 β, a ∈ V) :
    v458770 d V = max (V.valuation (G β * (w351761 M P β / M.gen X β)))
      (V.valuation (G β * (w351761 M P (S.w224517 β) / M.gen X (S.w224517 β)))) := by
  have w477261 := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {w991681 X M P lam β, w991681 X M P lam (S.w224517 β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (w351761 M P β / M.gen X β)))
          (V.valuation (G β * (w351761 M P (S.w224517 β) / M.gen X (S.w224517 β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [w991681]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [w991681]) (le_max_right _ _)
  have hsg : ∀ g ∈ w502884 (w648733 d) V, V.valuation g.2 ≤ v458770 d V := by
    refine w018495 V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image w702225.g from hg)
    exact Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) hi
  rw [w477261] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ w502884 (w648733 d) V := Submodule.subset_span (by simp [w648733]; exact ⟨i, hi, rfl⟩)
    rw [w477261] at this
    exact w018495 V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • w991681 X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [w991681] using this
    · have := hsg (G β • w991681 X M P lam (S.w224517 β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [w991681] using this

theorem w388368 (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end w337177

theorem w008862 : w053037 := by
  intro k w265582 hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := w265582.rings L Ω F t hB E.X b S M hpre
  have w512847 := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have w734129 := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.w140320 L Ω F t hB E.X b S M hpre
  have w313712 := w265582.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, w243701, -⟩, -⟩ := w265582.w906912 L Ω F t hB E.X b S M hpre
  have w485161 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have w938290 : ∀ y β, M.Over y β → y.v121985 (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (w313712 _ hK0).1 y β hy
    rw [w243701] at this
    simp only [Pi.inv_apply] at this
    linarith
  have w189315 : ∀ y β, M.Over y β → y.v121985 (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (w313712 _ hG.w083519).1 y β hy
    rw [hG.w574403] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have w272360 : ∀ β, ∀ a ∈ M.v129527 β, -a ∈ M.v129527 β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have w344743 : ∀ β, (-1 : F) ∈ M.v129527 β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have w503023 : ∀ β, ∀ a ∈ M.v129527 β, a ∈ w143334 M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.v725453 β := fun β hβ => ((w734129 β).2.2.2 (hP.sub hβ)).1.le
  have w925635 : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → β ∈ S.v259673 := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.w460929] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → w351761 M P β = M.par β ∧ w351761 M P (S.w224517 β) = M.par (S.w224517 β) := by
    intro β h
    have h' : S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P := by rw [S.w460929]; exact h.symm
    exact ⟨by simp [w351761, h], by simp only [w351761, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.w224517 β ∈ P) → w351761 M P β = 1 := fun β h => by simp [w351761, h]
  have w014106 : ∀ β (w₀ : Ω), M.par β * M.par (S.w224517 β) = algebraMap Ω F w₀ → M.v725453 β = w553964 (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (w734129 (S.w224517 β)).2.2.1
    have h2 : M.v (S.w224517 β).1 (M.par β) * M.v (S.w224517 β).1 (M.par (S.w224517 β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [w289150.v725453, h2]
  have w484628 : ∀ β, β ∈ P ∨ S.w224517 β ∈ P →
      (w143334 M β).valuation (M.par (S.w224517 β)) ≤ (w143334 M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (w925635 β h)
    have h1 := (w734129 β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [v759039 _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.w224517 β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.w224517 β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.w156057 β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have w965665 : ∀ β, β ∈ P ∨ S.w224517 β ∈ P →
      v458770 d (w143334 M β) = (w143334 M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [w337177.w782370 hd β _ (w503023 β), (hxx β h).1, (hxx β h).2, (hg1 β (w925635 β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (w484628 β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → w143334 M β ∈ (P ∪ P.image S.w224517).image (w143334 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.w224517 β, h, S.w460929 β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.v725453 β / 2, (P ∪ P.image S.w224517).image (w143334 M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V w463475
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.v129527 β₀, a ∈ V := fun a ha =>
      (w463475 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have w905690 := hd.size β₀ V hO
    have w895881 : w731930 t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := w337177.w782370 hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (w485161 β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ w553964 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.v725453 β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ v458770 d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [w905690, w895881]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (v458770 d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = v458770 d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have w220495 : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.w224517 β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (w925635 β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, w330382, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.w224517 β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.w224517 β₀, h, Or.inr (S.w460929 β₀).symm, by rw [S.w460929, mul_comm]; exact hw⟩
        have hl := w014106 β₁ w₀ hw1
        have hlg : w553964 (b.1 w₀) = 2 * w553964 (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [w553964, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc w553964 (b.1 c₀) = M.v725453 β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.v725453 β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, w330382⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have w595742 : M.par (S.w224517 β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have w815993 := (hg1 β₀ (w925635 β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, w815993]
        have hneg : V.valuation (G β₀ * (M.par (S.w224517 β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.w224517 β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have w432456 : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [v759039 _ hp]
          apply w337177.w388368
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← v759039 _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.w224517 β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (w432456 _ _ hp0 hw hle) _
            _ = _ := (w220495 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.w224517 β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (w432456 _ _ w595742 (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (w220495 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, w553964, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := w220495 (w351761 M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq w190203 hqV
    have := w512847 ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) w190203 fun β h => by
      have w815993 := (hg1 β (w925635 β h)).1
      refine ⟨mul_ne_zero (hG.w083519.ne β) (inv_ne_zero (w485161 β)), ?_, fun y hy => ?_, ?_⟩
      · rw [w815993, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (w485161 β))]
        exact w272360 β _ (hG.w083519.w224517 β)
      · rw [k.w482450.w633397 Ω F y _ _ (hG.w083519.ne β) (inv_ne_zero (w485161 β)), w189315 y β hy, w938290 y β hy]
        ring
      · rw [hqV _ (hmem β h), w965665 β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq w190203 hqV
    have := w512847 (n : ℤ) 0 q G hq w190203 fun β h => ⟨hG.w083519.ne β, hG.w083519.w224517 β, fun y hy => w189315 y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (w503023 β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq w190203 hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with w954161
    have w404670 : T ≠ 0 := by
      rw [w954161]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := w512847 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq w190203 fun β h => by
      have w815993 := (hg1 β (w925635 β h)).1
      have w348468 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 w404670
      refine ⟨mul_ne_zero w348468 (pow_ne_zero _ (inv_ne_zero (w485161 β))), ?_, fun y hy => ?_, ?_⟩
      · rw [w815993, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero w348468 (pow_ne_zero _ (inv_ne_zero (w485161 β))))]
        exact w344743 β
      · have hm := k.w482450.w633397 Ω F y
        have hi := inv_ne_zero (w485161 β)
        rw [pow_succ, pow_two, hm _ _ w348468 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.w482450.w041664 Ω F y T w404670, w938290 y β hy]
        ring
      · set V := w143334 M β
        have w933533 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [w954161]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, w933533, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (w485161 β)))]
        exact hC β V (w503023 β)
    simpa using this

end w439130.w893729.v024315
