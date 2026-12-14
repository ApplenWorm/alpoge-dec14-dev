import P.M19701
import P.M53484

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w190229

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem w319074 {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → w877358 Ω F → ℝ) (n : ℤ) (q : F) :
    w218967 X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, w218967 X (f β) n q := by
  unfold w218967
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem w252092 (X : Frame Ω F) (c : ℝ) (f : w877358 Ω F → ℝ) (n : ℤ) (q : F) :
    w218967 X (fun y => c * f y) n q = c * w218967 X f n q := by
  unfold w218967
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end w190229

theorem w583549 : w440152 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, w905690, -⟩ := hd.w570199
  have hpre := hP.model.pre
  have hR := o.w265582.rings L Ω F t hB E.X b S M hpre
  have hC := o.w016175 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have w734129 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.w140320 L Ω F t hB E.X b S M hpre
  have w313712 := o.w265582.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, w243701, -⟩, -⟩ := o.w265582.w906912 L Ω F t hB E.X b S M hpre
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
  have w711217 : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (w925635 β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have w279993 : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → w588642 M P β (w143334 M β) := by
    intro β h
    refine ⟨w503023 β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← v759039 _ (w711217 β h)]
    exact w484628 β h
  have w771454 : ∀ β (V : ValuationSubring F), (∀ a ∈ M.v129527 β, a ∈ V) → w592866 d V = V.valuation (G β) :=
    fun β V hV => (w905690 V).trans (hd₀.size β V hV)
  have w058584 : ∀ β β', β' ∈ ({β} : Finset S.w931005) ∨ S.w224517 β' ∈ ({β} : Finset S.w931005) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.w224517]
  have w487440 : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.w931005) ∨ S.w224517 β' ∈ ({β} : Finset S.w931005) → β' ∈ P ∨ S.w224517 β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.w931005) ⊆ S.v259673 := fun β hβ => by
    simpa using hP.sub hβ
  have w512847 := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.w931005 → w877358 Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.w931005) with M.Over y β', M.v725453 β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.v725453 β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have w895817 : ∀ (m : ℤ) (q : F) (a : S.w931005 → ℝ), (∀ β ∈ P, w218967 E.X (μ₁ β) m q ≤ a β) →
      w218967 E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.v725453 β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, w190229.w319074]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [w190229.w252092]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.w224517 β ∈ P → w143334 M β ∈ (P ∪ P.image S.w224517).image (w143334 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.w224517 β, h, S.w460929 β⟩)
  have w794563 : ∀ β ∈ P, (k β : ℝ) * M.v725453 β = N * w553964 (b.1 ω) := by
    intro β hβ
    have h := congrArg w553964 (hk.pow β hβ).2
    simp only [w553964, NNReal.coe_pow, Real.log_pow, w289150.v725453] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.v725453 β) = (N : ℝ) ^ 2 * (w553964 (b.1 ω) ^ 2 / M.v725453 β) := by
    intro β hβ
    by_cases hl : M.v725453 β = 0
    · have h0 : (N : ℝ) * w553964 (b.1 ω) = 0 := by rw [← w794563 β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.v725453 β) = ((k β : ℝ) * M.v725453 β) ^ 2 / M.v725453 β := by field_simp
        _ = _ := by rw [w794563 β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.v725453 β / 2, (P ∪ P.image S.w224517).image (w143334 M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V w463475
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.v129527 β₀, a ∈ V := fun a ha =>
      (w463475 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have w494166 : ∀ a ∈ M.v129527 (S.w224517 β₀), a ∈ V := fun a ha => hO a (M.w873980 β₀ ▸ ha)
    obtain ⟨β', w817446, w552858, w330382⟩ : ∃ β', (∀ a ∈ M.v129527 β', a ∈ V) ∧ w588642 M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (w351761 M P (S.w224517 β₀) / w351761 M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.w224517 β₀, w494166, ⟨w494166, ?_⟩, Or.inr (S.w460929 β₀).symm⟩
        rw [inv_div] at h
        rwa [S.w460929]
    have hsuv := w771454 β' V w817446
    have w217157 := hd.top β' V w552858
    have w895881 : w731930 t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V w817446).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (w485161 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ w553964 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.v725453 β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (w351761 M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, w217157, w895881, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (w351761 M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.w224517 β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (w925635 β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : w553964 (b.1 w₀) = 2 * w553964 (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [w553964, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have w043132 : w553964 (b.1 (c₁ ^ k β')) = k β' * w553964 (b.1 c₁) := by
          simp only [map_pow, w553964, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, w601030, hw1, w578897⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.w224517 β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, w330382, hw, rfl⟩
          · refine ⟨S.w224517 β', h, ?_, by rw [S.w460929, mul_comm]; exact hw, hk.w224517 β'⟩
            rcases w330382 with e | e
            · exact Or.inr (by rw [S.w460929]; exact e)
            · exact Or.inl e
        have hl := w014106 β₁ w₀ hw1
        calc w553964 (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.v725453 β₁ / 2 := by rw [w043132, hl, hlg, w578897]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.v725453  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, w601030⟩)
      · have hp0 := w711217 β' h
        have hle : V.valuation (M.par (S.w224517 β')) ≤ V.valuation (M.par β') := by
          have h2 := w552858.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (v759039 _ hp0).2 h2
        have w432456 : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [v759039 _ hp0]
          apply w337177.w388368
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.w224517 β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← v759039 _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' w432456 _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, w553964, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq w190203 hqV
    refine (w895817 ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.v725453 β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := w512847 β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) w190203
      fun β' h => by
        have h' := w487440 β hβ β' h
        have w815993 := (hg1 β' (w925635 β' h')).1
        refine ⟨mul_ne_zero (hG.w083519.ne β') (inv_ne_zero (w485161 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [w815993, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (w485161 β'))]
          exact w272360 β' _ (hG.w083519.w224517 β')
        · rw [o.k.w482450.w633397 Ω F y _ _ (hG.w083519.ne β') (inv_ne_zero (w485161 β')), w189315 y β' hy, w938290 y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (w279993 β' h'), (hxx β' h').1, w058584 β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq w190203 hqV
    refine (w895817 (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := w512847 β hβ (n : ℤ) 0 q G hq w190203 fun β' h =>
      have h' := w487440 β hβ β' h
      ⟨hG.w083519.ne β', hG.w083519.w224517 β', fun y hy => w189315 y β' hy, by
        rw [hqV _ (hmem β' h'), w771454 β' _ (w503023 β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq w190203 hqV
    refine (w895817 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with w954161
    have w404670 : T ≠ 0 := by
      rw [w954161]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := w512847 β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq w190203 fun β' h => by
      have h' := w487440 β hβ β' h
      have w815993 := (hg1 β' (w925635 β' h')).1
      have w348468 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 w404670
      refine ⟨mul_ne_zero w348468 (pow_ne_zero _ (inv_ne_zero (w485161 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [w815993, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero w348468 (pow_ne_zero _ (inv_ne_zero (w485161 β'))))]
        exact w344743 β'
      · have hm := o.k.w482450.w633397 Ω F y
        have hi := inv_ne_zero (w485161 β')
        rw [pow_succ, pow_two, hm _ _ w348468 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.w482450.w041664 Ω F y T w404670, w938290 y β' hy]
        ring
      · set V := w143334 M β'
        have w933533 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [w954161]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, w933533, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (w485161 β')))]
        exact hC β' V (w503023 β')
    simpa [μ₁] using this

end w439130.w893729.v024315.w386538
