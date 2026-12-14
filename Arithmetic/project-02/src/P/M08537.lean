import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace w206673

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem w168609 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526) (x : w877358 k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.v494659 0 (a i)) :
    x.v494659 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0⟩
  | insert j A hj ih =>
    have h1 : x.v494659 0 (algebraMap k F (c j) * a j) := by
      simpa using x.w058150 hC.w633397 (x.w133803 hC.w041664 (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h1 ih.1,
      ih.2, ← Algebra.smul_def, x.v210575 hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.w252861 k F x 0 _ _ h1 ih.1, rfl⟩

theorem w782589 [w030724 Ω F] (k : w032377) (hF : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (y : w877358 Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → w493449 Ω s l ≠ 0 ∧ w095070 Ω s (w493449 Ω s l) y = 0 := by
  have hC := k.w482450
  obtain ⟨f1, f2, ⟨i, hi, w207706⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.v494659 0 (s e / s i) := fun e => by
    have := y.w058150 hC.w633397 (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.w926864 hC.w633397 hi, w207706]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.v511997 hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := w168609 hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = w493449 Ω s l / s i := by
    simp only [w493449, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (w493449 Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : w493449 Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0)
  have h5 := (y.v385516 hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.w620740 hC.w633397 h4 hi, w207706] at h5
  exact ⟨h4, by rw [w095070, Finsupp.add_apply, v432712 hC.w907986 h4, f1, ← sub_eq_add_neg, h5]⟩

end w206673

theorem w966765 : w310076 := by
  intro k w265582 hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.w482450
  obtain ⟨X⟩ := k.w911203 (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, w512847⟩ := w265582.atlas L Ω F t ht X Φ
  choose z w617143 w020316 using w206673.w782589 k hF ht hs0
  obtain ⟨y₀⟩ := (hC.w807625 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => w020316 y l (hl _ (Finset.mem_erase.2 ⟨w617143 y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, w731638, w969539, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, w538570, w179563, -⟩ := w265582.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases w512847 b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (w493449 Ω s l) / w422934 (𝒜.M b) (w096292 (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (w969539 i).2, div_mul_cancel₀ _ (w179563 i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, w080042⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, w120277⟩ := w731638 β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at w120277
  have hV := (hM b).tow398337
  have hc : ∀ e, (𝒜.M b).v β.1 (w220534 Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.v179990 _
  obtain ⟨e1, e2⟩ := hV.w503447 (i := β.1) Finset.univ (fun e => w220534 Ω (l e) * (s e / s a))
    fun e _ => hV.w585049 (hc e) (w120277 e).2.1
  have e : ∑ e, w220534 Ω (l e) * (s e / s a) = w493449 Ω s l / s a := by simp only [w493449, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.w574632 β.1 _ _ (hc e) (w120277 e).2.1, hV.w369072] at e1
  have w694113 := (w206673.w168609 hC β.2 Finset.univ l _ fun e => ((k.v034729 ht X (hM b)).value β _ (w120277 e)).1).2
  have w033666 : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← w080042 _ (hs.2 a a), div_self ha0, w815563.ev, hV.w668737, β.2.v511997 hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have w574061 := (hV.w978195 e2).2 fun h => w033666 (by
    rw [← e1, h] at w694113
    simp only [dotProduct, fun e => (w080042 _ (hs.2 e a)).symm, w815563.ev, ← w694113]
    simpa using β.2.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at w574061
  rw [one_mul, ← (w969539 _).2, (w538570 β).2.2.1, w574061, ha]

end w439130.w893729.Inter
